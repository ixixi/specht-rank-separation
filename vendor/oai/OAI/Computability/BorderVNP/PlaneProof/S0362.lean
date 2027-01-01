module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0353
public import OAI.Computability.BorderVNP.PlaneProof.S0334
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0340
public import OAI.Computability.BorderVNP.PlaneProof.S0304
public import OAI.Computability.BorderVNP.PlaneProof.S0243
public import OAI.Computability.BorderVNP.PlaneProof.S0312
public import OAI.Computability.BorderVNP.PlaneProof.S0352
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0351
public import OAI.Computability.BorderVNP.PlaneProof.S0319

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedSewnRecordCompile

/-! # Compiling sparse sewing intervals and their public site-local operands

The first pass orders and coalesces genuine geometric fragments. Two batched
lookups on the resulting owner words read the measured work and complete old
extent. The final pass freezes the interval descriptors on the same bus.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Index a bit of a source site’s work or total-size word. -/
abbrev Amounts (s w : ℕ) := Fin s × Bool × Fin w
/-- Input pins for the merged fragment together with its source-site amount table. -/
abbrev Columns (s n w : ℕ) := Fragment.Pin n w ⊕ Amounts s w

variable {s n w : ℕ} (code : Fin s ↪ Fin (2^w))

private noncomputable def amount (b : Bool) : Frame (Columns s n w) (Fin n × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (Fin n)) code (fun v j => .input (.inr (v,b,j))) (fun i j => .input (.inl (i,.inr (0,j))))

private def readPin : Input n w → Columns s n w ⊕ ((Fin n × Fin w) ⊕ (Fin n × Fin w))
  | .inl z => .inl (.inl z)
  | .inr (i,b,j) => .inr (if b then .inr (i,j) else .inl (i,j))

/-- Look up both true old site prefixes once per active owner in the maximal sparse rectangle. -/
noncomputable def addressFrame : Frame (Columns s n w) (Input n w) :=
  (parallelFrame (amount code false) (amount code true)).withInput.select readPin

private theorem amount_size (b : Bool) : (amount (n:=n) code b).size ≤ lookupCost s n w w := by
  have h := queries_size (layout (Fin s) (Fin n)) (fun v => fixed (σ:=Columns s n w) (code v))
    (fun v j => .input (.inr (v,b,j))) (fun i j => .input (.inl (i,.inr (0,j))))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [amount,PackedLookup.lookup,lookupCost,Fintype.card_fin,Nat.mul_one] using h

/-- Only the two physical sparse key searches contribute new gates in the address frame. -/
theorem addressFrame_size : (addressFrame (n:=n) code).size ≤ 2*lookupCost s n w w := by
  simp only [addressFrame,Frame.select_size,Frame.withInput_size,parallelFrame_size,two_mul]
  exact Nat.add_le_add (amount_size ..) (amount_size ..)

/-- The merged interval frame is forwarded without changing its enable or data words. -/
theorem addressFrame_fragment (x : Columns s n w → Bool) (z : Fragment.Pin n w) :
    (addressFrame code).eval x (.inl z) = x (.inl z) := by simp [addressFrame,readPin]

/-- A real site lookup reads the actual selected old scalar, including leading zeroes. -/
theorem addressFrame_value (x : Columns s n w → Bool) (i : Fin n) (v : Fin s) (b : Bool)
    (owner : (Fragment.parse (x ∘ Sum.inl) i).site = (code v).val) :
    value (fun j => (addressFrame code).eval x (.inr (i,b,j))) = value (fun j => x (.inr (v,b,j))) := by
  let table (a : Fin s) (j : Fin w) : Expr (Columns s n w) := .input (.inr (a,b,j))
  let query (r : Fin n) (j : Fin w) : Expr (Columns s n w) := .input (.inl (r,.inr (0,j)))
  have address : wordValue x (query i) = (code v).val := owner
  have h := PackedLookup.lookup_value (layout (Fin s) (Fin n)) code table query x i v address
  change value (fun j => (amount code b).eval x (i,j)) = value (fun j => x (.inr (v,b,j))) at h
  cases b <;> simpa only [addressFrame,readPin,Frame.select_eval,Frame.withInput_eval_inr,Bool.false_eq_true,
    ite_false,ite_true,parallelFrame_eval_inl,parallelFrame_eval_inr] using h

variable {σ : Type*} [Fintype σ] (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

private noncomputable def together :=
  parallelFrame ((Fragment.maximal n w).subst raw) (Frame.initial col)

/-- The original state, its true geometry, maximal sparse sort, and two authenticated prefix reads. -/
noncomputable def sourceFrame := (addressFrame code).subst (together raw col)

/-- All public sewing words of the new immutable terminal site section. -/
noncomputable def tape := (frame n w).subst (sourceFrame code raw col)

/-- Gate count in terms of the physical fragment rectangle and real old site slots. -/
theorem tape_size : (tape code raw col).size ≤ raw.size + 3000*(n+1)*(w+Nat.clog 2 n+1)^3 +
    2*lookupCost s n w w + (2*n*(1+w)+9*n*w)*(16*w+22) := by
  simp only [tape,sourceFrame,together,Frame.subst_size,parallelFrame_size,Frame.initial_size,Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Fragment.maximal_size n w) _) (addressFrame_size code)) frame_size

/-- Real physical merged interval output inside the final encoder. -/
theorem source_fragment (x : σ → Bool) :
    (sourceFrame code raw col).eval x ∘ Sum.inl = (Fragment.maximal n w).eval (raw.eval x) := by
  funext z
  simp [sourceFrame,together,addressFrame_fragment]

/-- The work prefix and old extent are loaded from precisely the owner of the merged slot. -/
theorem source_base (x : σ → Bool) (i : Fin n) (v : Fin s) (b : Bool)
    (owner : (Fragment.parse ((Fragment.maximal n w).eval (raw.eval x)) i).site = (code v).val) :
    value (fun j => (sourceFrame code raw col).eval x (.inr (i,b,j))) = value (fun j => x (col (v,b,j))) := by
  let y := (together raw col).eval x
  have hy : y ∘ Sum.inl = (Fragment.maximal n w).eval (raw.eval x) := by
    funext z; simp [y,together]
  have h := addressFrame_value code y i v b (hy ▸ owner)
  simpa only [sourceFrame,Frame.subst_eval,y,together,parallelFrame_eval_inr,Frame.initial_eval] using h

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomNativeNames

/-! # Resolving bottom source names against the actual ordered use stream

A compact use row has source-major, copy-minor order. The resolver reads the
typed physical bundle, returning false for an absent tag. At every live row
it returns the original selected wire in the indicated copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports
open scoped Classical

/-- The recursive name condition is the row-major address equation for each
actual sidecar ordinal. -/
theorem namedAt_iff (bank : ℕ → Bool) (use : Port → Bool) (copies copy cursor : ℕ) (ps : List (Port × ℕ)) :
    NamedAt bank use copies copy cursor ps ↔ ∀ i : Fin ps.length,
      bank (cursor+i.val*copies+copy) = use (ps.get i).1 := by
  induction ps generalizing cursor with
  | nil => simp [NamedAt]
  | cons p ps ih =>
    rcases p with ⟨tag,rel⟩
    rw [NamedAt,ih]
    constructor
    · rintro ⟨head,tail⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using head
      · simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.succ_mul,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail j
    · intro h
      exact ⟨by simpa using h 0,fun i => by
        simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.succ_mul,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h i.succ⟩

/-- Read a live tag's original rank in the immutable order; absent tags use
the Boolean zero. -/
noncomputable def resolve (tags : List Port) (read : Fin tags.length → Bool) (p : Port) : Bool :=
  if h : p ∈ tags then read ⟨tags.idxOf p,List.idxOf_lt_length_iff.mpr h⟩ else false

/-- In a directory with distinct source names the lookup recovers the exact
rank, including for a false selected wire. -/
theorem resolve_get (tags : List Port) (read : Fin tags.length → Bool) (unique : tags.Nodup)
    (i : Fin tags.length) : resolve tags read (tags.get i) = read i := by
  rw [resolve,dite_eq_left (List.get_mem tags i)]
  exact congrArg read (Fin.ext (unique.idxOf_getElem i.val i.isLt))

/-- A lookup of a named source uses the real typed bundle's selected-wire bit. -/
noncomputable def bundleUse (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (i : Fin h.copies) : Port → Bool :=
  let tags := (sidecar h.orig original).map Prod.fst
  resolve tags (fun r => (physicalBundle h body original bank).uses
    (finProdFinEquiv (⟨r.val,by simpa [tags,physicalBundle] using r.isLt⟩,i)))

/-- Reading the resolved tag at row r is exactly the physical selected-wire
choice at that row and copy. -/
theorem bundleUse_row (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (i : Fin h.copies) (unique : ((sidecar h.orig original).map Prod.fst).Nodup)
    (r : Fin (sidecar h.orig original).length) :
    bundleUse h body original bank i ((sidecar h.orig original).get r).1 =
      (physicalBundle h body original bank).uses (finProdFinEquiv (⟨r.val,by simpa [physicalBundle] using r.isLt⟩,i)) := by
  let tags := (sidecar h.orig original).map Prod.fst
  let u : Fin tags.length := ⟨r.val,by simpa [tags,physicalBundle] using r.isLt⟩
  have he : tags.get u = ((sidecar h.orig original).get r).1 := by simp [tags,u,List.get_eq_getElem]
  unfold bundleUse
  rw [← he,resolve_get _ _ unique u]

/-- Passing the actual physical box and supplemental links binds all its names
to the bits read by the native scanner. -/
theorem namedAt_physicalBundle (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (boxes : List (List Factor)) (cursor : ℕ) (i : Fin h.copies)
    (unique : ((sidecar h.orig original).map Prod.fst).Nodup)
    (hs : h.stride = bottomStride h.orig h.cap) (hc : count original ≤ h.cap)
    (reportPass : ∀ row ∈ reportRows h.boxBase h.orig h.cap h.copies cursor original, row.Valid boxes bank)
    (boxPass : ∀ f ∈ stage h.orig original, (f.observe bank (h.boxBase+i.val*h.stride) i.val).isSome = true) :
    NamedAt bank (bundleUse h body original bank i) h.copies i.val cursor (sidecar h.orig original) := by
  rw [namedAt_iff]
  intro r
  rw [bundleUse_row h body original bank i unique r]
  exact (physicalBundle_use_forced h body original bank boxes cursor ⟨r.val,by simpa using r.isLt⟩ i hs hc reportPass boxPass).symm

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomCoreChoices

/-! # Canonical weighted use choices in a fixed physical cell prefix

A successful retained box makes its staged report equal the original unary
wire at every real copy. Its stored zero factors force the unused stage lanes.
Neither assertion uses a supplemental use guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse BottomGridBank DiagonalTallyCellReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0226 (mapM_present)

/-- The original unary wire selected in this source-major, copy-minor
occurrence. It is read from the fixed cell prefix before the count and use tail. -/
def Bundle.useChoice (b : Bundle) (pre : List Bool) (k : Fin b.useBits) : Bool :=
  let rc : Fin (count b.factors) × Fin b.header.copies := finProdFinEquiv.symm k
  lookup pre (b.header.boxBase+rc.2.val*b.header.stride+(selectedWires b.factors)[rc.1.val]'(by
    simpa only [selectedWires_length] using rc.1.isLt))

/-- Recover the address of the actual selected wire at its original copy. -/
theorem Bundle.useChoice_pair (b : Bundle) (pre : List Bool) (r : Fin (count b.factors)) (i : Fin b.header.copies) :
    b.useChoice pre (finProdFinEquiv (r,i)) = lookup pre
      (b.header.boxBase+i.val*b.header.stride+(selectedWires b.factors)[r.val]'(by simp)) := by
  simp only [useChoice,Equiv.symm_apply_apply]

/-- The unique use list computed from the old core, ordered by physical
bundle, original marked source and actual copy. -/
def useTape (pre : List Bool) (bs : List Bundle) := bs.flatMap fun b => List.ofFn (b.useChoice pre)

/-- The number of compact use bits is the exact sum of source-copy counts. -/
@[simp] theorem useTape_length (pre : List Bool) (bs : List Bundle) :
    (useTape pre bs).length = (bs.map Bundle.useBits).sum := by
  simp [useTape,List.length_flatMap]

/-- On the true native bundle, its physical choice list is exactly the canonical
list even when its source count or its multiplicity is zero. -/
theorem Bundle.useChoice_native (b : Bundle) (pre : List Bool) (body : List Factor) :
    List.ofFn (b.useChoice pre) =
      List.ofFn (physicalBundle b.header body b.factors (lookup pre)).uses := by
  have size : (positions b.header.orig b.factors).length = count b.factors := positions_length ..
  let castRow : Fin (count b.factors) → Fin (positions b.header.orig b.factors).length := Fin.cast size.symm
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn]
    exact congrArg (fun k => k*b.header.copies) size.symm
  · intro k hk₁ hk₂
    let z : Fin b.useBits := ⟨k,by simpa using hk₁⟩
    let rc : Fin (count b.factors) × Fin b.header.copies := finProdFinEquiv.symm z
    let w := finProdFinEquiv (castRow rc.1,rc.2)
    have hw : w.val = k := by
      change rc.2.val+b.header.copies*rc.1.val = k
      exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply z)
    rw [List.getElem_ofFn,List.getElem_ofFn]
    change b.useChoice pre z = _
    rw [← finProdFinEquiv.apply_symm_apply z,b.useChoice_pair]
    exact (physicalBundle_use b.header body b.factors (lookup pre) (castRow rc.1) rc.2).symm.trans
      (congrArg (physicalBundle b.header body b.factors (lookup pre)).uses (Fin.ext hw))

/-- The declared box geometry and the observations of its original stages
and zero suffix in the fixed physical bank. -/
structure Bundle.CorePass (b : Bundle) (pre : List Bool) : Prop where
  /-- Actual distance between two copies of the physical box. -/
  stride : b.header.stride = bottomStride b.header.orig b.header.cap
  /-- The number of real marked sources fits the reserved use area. -/
  capacity : count b.factors ≤ b.header.cap
  /-- All copies lie inside the pre-report bank. -/
  extent : b.header.boxBase+b.header.copies*b.header.stride ≤ pre.length
  /-- Every staged original factor passes at its physical copy. -/
  staged : ∀ i : Fin b.header.copies, ∀ f ∈ stage b.header.orig b.factors,
    (f.observe (lookup pre) (b.header.boxBase+i.val*b.header.stride) i.val).isSome = true
  /-- The actual private zero factors force the whole unused report suffix. -/
  zero : ∀ i : Fin b.header.copies, ∀ k < b.header.cap-count b.factors,
    lookup pre (b.header.boxBase+i.val*b.header.stride+(b.header.orig+count b.factors+k)) = false

/-- Every actual factor in a referenced box is observed in each genuine copy
when the pre-supplement directory passes. -/
theorem guarded_box_factors {D : Directory} (pre : List Bool) {os : List (Bool × Option ℕ)}
    (pass : D.guardedObservations (lookup pre) = some os) {id base copies stride : ℕ}
    (row : Record.box id base copies stride ∈ D.records) (i : Fin copies) :
    ∀ f ∈ D.boxes.getD id [], (f.observe (lookup pre) (base+i.val*stride) i.val).isSome = true := by
  have hp := (Directory.guarded_some.mp pass).2
  have present : (D.observations (lookup pre)).isSome = true := by rw [hp]; rfl
  have all := (mapM_present D.occurrences (fun o => o.factor.observe (lookup pre) o.offset o.copy)).mp present
  intro f hf
  apply all (⟨f,base+i.val*stride,i.val⟩ : Occurrence)
  apply List.mem_flatMap.mpr ⟨_,row,?_⟩
  exact List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨f,hf,rfl⟩⟩

/-- The observed stored factors, including its physical zero rows, discharge
the original-stage and padding premises using the actual referenced box. -/
theorem Bundle.corePass_of_guarded (b : Bundle) (pre : List Bool) {D : Directory} {os : List (Bool × Option ℕ)}
    (pass : D.guardedObservations (lookup pre) = some os) (id : ℕ)
    (row : Record.box id b.header.boxBase b.header.copies b.header.stride ∈ D.records)
    (staged : ∀ f ∈ stage b.header.orig b.factors, f ∈ D.boxes.getD id [])
    (zeros : ∀ f ∈ reportZeros b.header.orig (count b.factors) b.header.cap, f ∈ D.boxes.getD id [])
    (hs : b.header.stride = bottomStride b.header.orig b.header.cap) (hc : count b.factors ≤ b.header.cap)
    (he : b.header.boxBase+b.header.copies*b.header.stride ≤ pre.length) : b.CorePass pre := by
  have hp := guarded_box_factors pre pass row
  refine ⟨hs,hc,he,fun i f hf => hp i f (staged f hf),?_⟩
  intro i
  apply (reportZeros_pass ..).mp
  rw [List.all_eq_true]
  exact fun f hf => hp i f (zeros f hf)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomSupplementGeometry

/-! # Supplemental use-record endpoints in the actual retained cell slabs

A bottom bundle is retained at an injective final host. Its initial copy-major
work prefix fits inside that host's present work. Thus its report endpoints
stay in the canonical private-wire bank, and the combined expanded use widths
of an owned cell are charged once to distinct retained site slabs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Inherited CellAddresses
open scoped Classical

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (M : Network D P bits) (cell : M.Site → ℕ) (program : M.Site → Site)
variable {s : ℕ} (siteID : M.Site ↪ Fin s) (host : J ↪ M.Site)
variable (bundle : J → Bundle)

/-- A site's final physical slab contains the old box at its original offset zero. -/
def RetainedOperands : Prop :=
  ∀ j, (bundle j).header.boxBase =
      siteBase M cell (cell (host j)) siteID (fun v => (program v).size) ⟨host j,rfl⟩ ∧
    ∃ birth : Site, (bundle j).header.copies*(bundle j).header.stride = birth.work ∧
      Nonempty (birth.Retention (program (host j)))

variable (operands : RetainedOperands M cell program siteID host bundle)

include operands

omit [Fintype P] [Fintype J] in
/-- Each complete bottom box ends inside its final cell's genuine private-wire part,
after transport through an arbitrary sequence of actual retention layers. -/
theorem retained_box_end (j : J) :
    (bundle j).header.boxBase+(bundle j).header.copies*(bundle j).header.stride ≤
      guessedSize M cell (cell (host j)) + siteSize M cell (cell (host j)) (fun v => (program v).size) := by
  obtain ⟨base,birth,work,⟨retention⟩⟩ := operands j
  have old := retention.work_le
  have small : birth.work ≤ (program (host j)).size :=
    old.trans (Nat.le_add_right _ _)
  rw [base,work]
  exact (Nat.add_le_add_left small _).trans (siteBase_fits M cell _ siteID _ ⟨host j,rfl⟩)

omit [Fintype P] [Fintype J] in
/-- Every scalar address emitted for a staged report or the zero suffix fits the
private-wire bound, including the endpoint of an empty suffix. -/
theorem retained_report_scalar (j : J) (rank : ℕ) (hr : rank ≤ (bundle j).header.cap)
    (stride : (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap)
    (copies : 0 < (bundle j).header.copies) :
    (bundle j).header.boxBase+(bundle j).header.orig+rank ≤
      guessedSize M cell (cell (host j)) + siteSize M cell (cell (host j)) (fun v => (program v).size) := by
  have one := Nat.mul_le_mul_right (bundle j).header.stride copies
  rw [Nat.one_mul] at one
  have h : (bundle j).header.orig+rank ≤ (bundle j).header.stride := by
    rw [stride]
    exact Nat.add_le_add_left hr _
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (h.trans one) _).trans (retained_box_end M cell program siteID host bundle operands j)

/-- The exact owner sublist in its native stable order, indexed by its original name. -/
abbrev Owned (c : ℕ) := {j : J // cell (host j) = c}

/-- Inject an owned original into the real final cell's own site directory. -/
def ownerSite (c : ℕ) : Owned M cell host c ↪ {v : M.Site // cell v = c} where
  toFun j := ⟨host j.val,j.property⟩
  inj' _ _ h := Subtype.ext (host.injective (congrArg Subtype.val h))

omit operands in
private theorem embedding_sum {I U : Type} [Fintype I] [Fintype U] (e : I ↪ U) (f : U → ℕ) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← Finset.sum_map Finset.univ e f]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

omit [Fintype P] in
/-- Summing copy-major reservations over all owned origins charges each true retained
site once, and only once, to this cell's actual site-storage budget. -/
theorem owned_work_le (c : ℕ) :
    (∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.stride) ≤
      siteSize M cell c (fun v => (program v).size) := by
  let f := fun v : {v : M.Site // cell v = c} => (program v.val).size
  have one (j : Owned M cell host c) :
      (bundle j.val).header.copies*(bundle j.val).header.stride ≤ f (ownerSite M cell host c j) := by
    obtain ⟨birth,hb,⟨retention⟩⟩ := (operands j.val).2
    rw [hb]
    exact retention.work_le.trans (Nat.le_add_right _ _)
  refine (Finset.sum_le_sum (fun j _ => one j)).trans ?_
  have bound := embedding_sum (ownerSite M cell host c) f
  refine bound.trans_eq ?_
  unfold siteSize
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

omit [Fintype P] in
/-- Both the actual chosen use-bit stream and every zero suffix fit inside the
expanded initial reservations of the owned true sites. -/
theorem owned_report_le (c : ℕ)
    (cap : ∀ j, count (bundle j).factors ≤ (bundle j).header.cap)
    (stride : ∀ j, (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap) :
    (∑ j : Owned M cell host c, (bundle j.val).useBits) ≤
      ∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.cap ∧
    (∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.cap) ≤
      siteSize M cell c (fun v => (program v).size) := by
  constructor
  · apply Finset.sum_le_sum
    intro j _
    rw [Bundle.useBits,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (cap j.val)
  · refine (Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left (bundle j.val).header.copies
      ((Nat.le_add_left _ _).trans_eq (stride j.val).symm))).trans
      (owned_work_le M cell program siteID host bundle operands c)

omit [Fintype P] operands in
/-- The number of row-count headers is at most the number of retained fine sites
of the cell even when all their immutable private sidecars are empty. -/
theorem owned_card_le (c : ℕ) :
    Fintype.card (Owned M cell host c) ≤ Fintype.card {v : M.Site // cell v = c} :=
  Fintype.card_le_of_injective (ownerSite M cell host c) (ownerSite M cell host c).injective

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryEvaluation

/-! # The adaptive history prefix inside the assembled signed evaluator

Split the real evaluation table after its guarded geometry reader, before the private
placement and directory passes. Every successful chronological path runs a history prefix
followed by a continuation on exactly the memory and register bank left by that prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator GeometryAdvice
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0079 (seq_assoc)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- All actual remaining signed instructions after the adaptive pack geometry is available. -/
def afterGeometry (placement groups arguments occurrences : Code) : Code :=
  .block [placement,Packing.Directory.ISA.program,groups,route,arguments,callOwnedCells,occurrences,
    DiagonalTallyRAM.complete,leadEntry]

private theorem evaluation_split (placement groups arguments occurrences : Code) {s m es t mt} :
    Runs pub mac (evaluate (.seq reconstruct placement) groups arguments occurrences) s m es t mt ↔
      Runs pub mac (.seq pinGeometry (afterGeometry placement groups arguments occurrences)) s m es t mt := by
  let tail := Code.block [Packing.Directory.ISA.program,groups,route,arguments,callOwnedCells,occurrences,
    DiagonalTallyRAM.complete,leadEntry]
  change Runs _ _ (.seq preparePins (.seq (.seq reconstruct placement) tail)) _ _ _ _ _ ↔
    Runs _ _ (.seq (.seq preparePins reconstruct) (.seq placement tail)) _ _ _ _ _
  have rewire {z mz gs} : Runs pub mac (.seq (.seq reconstruct placement) tail) z mz gs t mt ↔
      Runs pub mac (.seq reconstruct (.seq placement tail)) z mz gs t mt := seq_assoc.symm
  rw [← seq_assoc]
  simp only [Runs.seq_iff (a := preparePins),rewire]

/-- After the canonical nonzero evaluation tag, a physical startup run is characterized by
its actual dispatch events followed by a run of the selected body with the copied header. -/
theorem evaluation_startup_iff (f : BroadcastFrame) (body : Code) {s m pre z mz head ready saved es t mt}
    (start : Runs pub mac unitStartup s m pre z mz) (copy : Runs pub mac readBroadcast z mz head ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0) :
    Runs pub mac (withStartup body) s m es t mt ↔
      ∃ gs, es = dispatchPrefix f saved pre head++gs ∧
        Runs pub mac body (Function.update ready 10 (saved f.dst)) saved gs t mt := by
  have select : selected f body saved = body := ite_eq_right mode
  have extend : ∃ E : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac s m, ∀ v, (E v).val = (dispatchPrefix f saved pre head++v.val.1,v.val.2) :=
    ⟨startupReturnEquiv f body start copy stable,startupReturnEquiv_val f body start copy stable⟩
  rw [select] at extend
  obtain ⟨E,eq⟩ := extend
  constructor
  · intro h
    obtain ⟨v,hv⟩ := E.surjective ⟨(es,t,mt),h⟩
    have joined := (eq v).symm.trans (congrArg Subtype.val hv)
    obtain ⟨events,state⟩ := Prod.mk.inj joined
    refine ⟨v.val.1,events.symm,?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp state; exact v.property
  · rintro ⟨gs,rfl,go⟩
    let v : Returns body pub mac (Function.update ready 10 (saved f.dst)) saved := ⟨(gs,t,mt),go⟩
    have run := (E v).property
    rw [eq v] at run; exact run

/-- Every true evaluator run in evaluation mode splits after the history reader. The
chronological trace is an exact concatenation; the remaining instructions receive the true
prefix's register bank and memory, including its physical row outputs. -/
theorem evaluation_geometry_iff (f : BroadcastFrame) (placement groups arguments occurrences : Code)
    {s m boot ready saved es t mt} (initial : Runs pub mac JointHeader.bootHeader s m boot ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0) :
    Runs pub mac (assemble ExtendedFrame.install (.seq reconstruct placement) groups arguments occurrences) s m es t mt ↔
      ∃ y : Returns (withStartup pinGeometry) pub mac s m, ∃ gs, es = y.val.1++gs ∧
        Runs pub mac (afterGeometry placement groups arguments occurrences) y.val.2.1 y.val.2.2 gs t mt := by
  obtain ⟨z,mz,pre,head,_,start,copy⟩ := Runs.seq_iff.mp initial
  rw [← withStartup_evaluate,evaluation_startup_iff f _ start copy stable mode]
  constructor
  · rintro ⟨bs,rfl,go⟩
    obtain ⟨a,ma,fs,gs,rfl,front,last⟩ := Runs.seq_iff.mp ((evaluation_split placement groups arguments occurrences).mp go)
    have prefixRun := (evaluation_startup_iff f pinGeometry start copy stable mode).mpr ⟨fs,rfl,front⟩
    exact ⟨⟨(_,a,ma),prefixRun⟩,gs,(List.append_assoc ..).symm,last⟩
  · rintro ⟨y,gs,rfl,last⟩
    obtain ⟨fs,joined,first⟩ := (evaluation_startup_iff f pinGeometry start copy stable mode).mp y.property
    exact ⟨fs++gs,by rw [joined,List.append_assoc],(evaluation_split placement groups arguments occurrences).mpr (first.seq last)⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryChosenTableGeometry

/-! # The chosen timed processor starts its explicitly supplied geometry table

The selected finite-ring reference packet carries the addresses of the history circuit.
The actual team literal installs its gate list, and the real boot prefix copies the trial
profile from the common exterior header. Every returning path of the pin and history
prefix is accounted for, including its private substituted bits, clock and emitted rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable {reserve o b gap : ℕ} (table : Table (Fin reserve ⊕ Fin 0) o b)
local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + gap
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (D : Packing.Directory.Layout) (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The real profile interpreter accepts exactly the checked words on any common-header exterior, before route verification. -/
theorem ChosenReader.profile_startupTableCommonWith (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve (table).size o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks (table).size reserve o b W))
      (Allocation.dest fresh reserve (table).size o b) (nativeTableWords table word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  intro T B p pub G exterior F f initial ok
  have hdrLen : 1+reserve ≤ L.header := by
    rw [← length]; simp only [JointHeader.padded,List.length_append,JointHeader.evaluation_length,
      List.length_ofFn,List.length_replicate]; omega
  have positive : 0 < L.header := by omega
  have ceiling : (arena).next < 2^W := by
    apply lt_of_le_of_lt _ endFits
    unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp; omega
  have fitsAll := reader.arena_fitsWith physical P S fit valuation entry totals extWords L u positive copies ceiling
  obtain ⟨tr,z,mz,run,tc,_,post,image⟩ := reader.arena_header_startupCommonWith physical P S fit valuation entry totals extWords
    L D boot st bootBits geometryBits strings hdr length wire common u pin mac bank regions positive copies ceiling
  have frame : (pub 0).val = (arena).frame := B.frameBase_word (S.publicWords u) fitsAll.1
  have original : B = (arena).operands u (adviceOffsetWith physical r 32 reg W n) p :=
    reader.siteOperands_arenaWith physical P S fit valuation entry totals extWords L u
  have clear := arena_pin_clear arena u (adviceOffsetWith physical r 32 reg W n) p
  rw [← original] at clear
  have cinput : PinClear B.layout 0 F.header.length := F.header_length ▸ clear.1
  have cframe : PinClear B.layout (pub 0).val 112 := frame ▸ clear.2.1
  have chdr : PinClear B.layout f.dst (hdr).length := length ▸ clear.2.2
  have before : f.dst+1+reserve ≤ (arena).next := by
    change (arena).broadcastBase+1+reserve ≤ (arena).next
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    change _ ≤ (arena).broadcastBase+L.header+(arena).count+(arena).count; omega
  have literal : (arena).literal = D.literal := by
    rw [← regions.literal]
    change entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a) = entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1)+a
    simp only [entryLiteral,Nat.add_assoc]
  have hw : 0 < W := by
    have one : 1 < 2^W := (by omega : 1 ≤ B.frameBase+112).trans_lt fitsAll.2.2.2.1.frameBound
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero] at one; omega
  have alloc : ProfileAllocation F f p pub D start a u.val boot (bootBits u) strings table
      fresh off ell (old u) := by
    refine ⟨image,rfl,?_,?_,before.trans (Nat.le_add_right _ _),width,?_,?_,?_,endFits⟩
    · rw [frame]; exact fitsAll.2.1
    · rw [frame]; exact Nat.le_add_right _ _
    · exact lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)
    · have bounded := regions.geomEnd.trans (Nat.sub_le ..)
      exact bounded.trans_eq literal.symm
    · exact GeometryAdviceRate.stripe_capacity _ fitsAll.2.1.procs
  have mode : (mz f.dst).val ≠ 0 := by
    have core : JointHeader.FlatAt mz f.dst
        (JointHeader.spelling (List.ofFn word++decl) (DiagonalTallyRAM.broadcast countBits claims)) := post.header.left
    have zero := core ⟨0,by simp [JointHeader.spelling]⟩
    have one : mz f.dst = DiagonalResidueRAM.word W 1 := by simpa [JointHeader.spelling] using zero
    rw [one,DiagonalResidueRAM.word_val _ _ (Nat.one_lt_two_pow hw.ne')]; decide
  have inside := profile_paths_table table F f B.advice p pub mac (Function.update z 10 (mz f.dst)) mz
    word decl countBits extra claims (ProfileOperands.from_boot post) D start a u.val boot (bootBits u) strings
    fresh off ell (old u) alloc cinput cframe chdr fitsAll.2.2.2.2.2.2 fitsAll.2.2.2.2.1
  exact ((inside.with_startup f run post.registers mode).mono
    (Nat.add_le_add_right (Nat.add_le_add_right tc _) _)).map_memory (fun _ _ mem =>
      ⟨tr,z,mz,run,post,fun i hi => mem i (hi.trans_le (Nat.le_add_right _ _))⟩)

/-- The complete startup, evaluation-mode dispatch, fresh substituted-index guess and guarded
history reader on the true joint signed site. The geometry is placed above the reserved
`gap` words, which accommodate the seven-word demand records. The statement starts with that site's genuine
RAM input image and accounts for every returning path of this evaluation prefix. -/
theorem ChosenReader.profile_startupTableWith (length : (hdr).length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve (table).size o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := JointHeader.exterior L hdr length payload
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks (table).size reserve o b W))
      (Allocation.dest fresh reserve (table).size o b) (nativeTableWords table word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  exact reader.profile_startupTableCommonWith physical P S fit valuation entry totals old L table
    D boot bootBits strings word decl countBits extra claims length (JointHeader.exterior L hdr length payload)
    (JointHeader.exterior_header L hdr length payload) u pin mac bank regions copies width endFits

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorNativeArena

/-! # Numeric room and source preservation for real compressed cell windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM FragmentBucket Diagonal.ExternalSew.Fragments

/-- The length-only fragment allocation makes every sorted descriptor, live
bit, report and output cursor fit. The compact cell extent can be bounded
using the binary gap encoding independently of the global number of cells. -/
theorem room_from_arena {w : ℕ} (a : FragmentArena.Layout) (c first tb outLen : ℕ)
    (ss : List Span) (tail : List Bool) (cell : c<a.cells) (rows : first+ss.length≤a.capacity)
    (sources : ∀ r ∈ ss, r.source+r.bits.length≤a.start) (reports : tb+tail.length≤a.start)
    (extent : outLen≤a.stride) (fits : a.limit≤2^w) :
    Room w (a.triples+3*first) tb (a.external+c*a.stride) outLen ss tail := by
  have prod := Nat.mul_le_mul_right a.stride (Nat.succ_le_of_lt cell)
  rw [Nat.succ_mul] at prod
  have scale := Nat.mul_le_mul_left 3 rows
  rw [Nat.mul_add] at scale
  have endTable : a.triples+3*first+3*ss.length≤a.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors]; omega
  have low : a.start≤a.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have endDst : a.external+c*a.stride+outLen<a.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
  have output := endDst.trans_le fits
  refine ⟨by omega,fun r hr => ?_,by omega,output,Or.inl (by omega),fun r hr => Or.inl ?_,Or.inl (by omega)⟩
  · have := sources r hr; omega
  · have := sources r hr; omega

/-- Every live and report bit preceding the bucket's three writable arrays
survives the full native count, prefix and scatter program. -/
theorem stored_from_initial {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    (reads : ∀ r ∈ spans qs data c.val, ∀ j : Fin r.bits.length, before.mem (r.source+j.val)=r.bits[j].toNat)
    (tb : ℕ) (tail : List Bool) (report : ∀ i : Fin tail.length, before.mem (tb+i.val)=tail[i].toNat)
    (bankEnd : ℕ) (banks : ∀ r ∈ spans qs data c.val, r.source+r.bits.length≤bankEnd) (reportEnd : tb+tail.length≤bankEnd)
    (separation : bankEnd≤l.pairs ∧ bankEnd≤l.triples ∧ bankEnd≤l.cursors) :
    Stored m (l.triples+3*start tag c.val) tb (spans qs data c.val) tail := by
  have keep (j : ℕ) (hj : j<bankEnd) : (m j).val=before.mem j :=
    result.other j (Or.inl (hj.trans_le separation.1)) (Or.inl (hj.trans_le separation.2.1))
      (Or.inl (hj.trans_le separation.2.2))
  apply stored_from_bucket q data c qs enumeration owner result _ tb tail
  · intro i hi
    rw [keep _ (by omega)]
    exact report ⟨i,hi⟩
  · intro r hr i hi
    have := banks r hr
    rw [keep _ (by omega)]
    exact reads r hr ⟨i,hi⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReports

/-! # Preparing scalar report tails at the owned cells of a finite field team

The geometry packet carries the bit-major subtotal address vectors. This
stage fills their chronological bit values in the supplied cell bank, publishes
the real tail lengths and clears the two supplemental-record counters. The
subsequent typed task builder and packet splice use these physical words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open RoutingISA DiagonalResidueRAM DiagonalTallyCellReports

namespace Reports

/-- The six-word owned-cell header table and its physical count come from
the control-row producer. Control words 27 and 22 hold the scalar alphabet
size and common count width. Words 14 and 7 point to the counters and tails. -/
def setup : Code := .block [
  readFrame 2 60 61 92, readControl 0 17, readFrame 1 60 61 90,
  .constant 60 6, .binary .mul 1 1 60, .binary .add 1 0 1,
  readControl 10 27, readControl 11 22, readControl 13 14, readControl 14 7]

/-- Read the owned global cell ordinal, physical supplied base and canonical
length. Advance the row cursor past the remaining three fields. -/
def beginCell : Code := .block [
  .constant 63 1, consume 0 7, consume 0 22, consume 0 4,
  .constant 60 3, .binary .add 0 0 60, .binary .add 22 22 4,
  .binary .mul 18 10 11]

/-- Publish the exact number of supplied scalar bits and both zero counters
for the supplement splice. There are no weighted-unary operands in this stage. -/
def publish : Code := .block [
  .binary .add 60 14 7, .store 60 18,
  .constant 61 2, .binary .mul 60 7 61, .binary .add 60 13 60,
  .constant 61 0, .store 60 61, .binary .add 60 60 63, .store 60 61]

/-- A fresh binary guess at every bit-major scalar position. -/
def cell : Code := .block [beginCell,publish,guessReports]

/-- The corresponding concrete address vectors in the geometry's report
metadata. Each list is the little-endian word for one scalar. -/
def fields (base scalars digits : ℕ) : List (List ℕ) :=
  List.ofFn fun v : Fin scalars => List.ofFn fun i : Fin digits => base + (finProdFinEquiv (i,v)).val

/-- The actual scalar address in a single geometry report word. -/
theorem fields_at (base scalars digits : ℕ) (v : Fin scalars) (i : Fin digits) :
    ((fields base scalars digits)[v.val]'(by simp [fields]))[i.val]'(by simp [fields]) =
      base + i.val*scalars + v.val := by
  simp [fields,Nat.mul_comm]
  omega

end Reports

/-- Parameter-free report preparation over the actual owned six-word rows.
The scalar count and digit width come from the public frame. -/
def prepareReports : Code := .seq Reports.setup (.whileLt 0 1 Reports.cell)

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end
