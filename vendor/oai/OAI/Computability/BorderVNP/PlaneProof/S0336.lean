module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0284
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0142
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0274
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0141
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0310

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedMergeField

/-! # Signed observation products of merged physical directories

The scalar of a guarded one-copy factor is zero when its table read rejects.
Multiplication of these scalars in record order handles both unsuccessful
private reads and successful selections of a zero field entry. The combined
directory checks one public count for each actual field position. Its signed
weight times the executed power scanner is the product of the site scalars
exactly on the matching counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.MergeField

open CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0325 (mapM_product)
open scoped Classical

variable {K : Type*} [Field K] (values : ℕ → K)

/-- The field value of all successful private reads after the local record checks. -/
noncomputable def guarded (D : Directory) (bank : ℕ → Bool) : K :=
  if ∀ r ∈ D.records, r.Valid D.boxes bank then (D.observations bank).elim 0 (fieldWeight values) else 0

private theorem observations_eq (D : Directory) (bank : ℕ → Bool) :
    (D.observations bank).elim 0 (fieldWeight values) =
      (D.occurrences.map (fun o => (o.factor.observe bank o.offset o.copy).elim 0 (fieldEntry values))).prod := by
  have h := mapM_product D.occurrences (fun o => o.factor.observe bank o.offset o.copy) (fieldEntry values)
  exact (congrArg ((D.observations bank).elim 0) (funext (fieldWeight_eq_prod values))).trans h

private theorem guarded_product {A : Type*} (sites : List A) (ok : A → Prop) [DecidablePred ok] (f : A → K) :
    (if ∀ i ∈ sites, ok i then (sites.map f).prod else 0) =
    (sites.map (fun i => if ok i then f i else 0)).prod := by
  induction sites with
  | nil => simp
  | cons i sites ih =>
    by_cases hi : ok i
    · simp only [List.forall_mem_cons,hi,true_and,List.map_cons,List.prod_cons,ite_true,←ih]
      split <;> simp
    · simp [hi]

/-- Physical concatenation multiplies all local values in the actual stable order,
including rejection and zero-weight choices. Every local row sees the common box table. -/
theorem guarded_merge {A : Type*} (sites : List A) (boxes : A → List (List Factor))
    (rows : A → List Record) (reports : List (List ℕ)) (bank : ℕ → Bool) :
    guarded values (Directory.mergeSites sites boxes rows reports) bank =
    (sites.map (fun i => guarded values ⟨sites.flatMap boxes,rows i,[]⟩ bank)).prod := by
  let merged := sites.flatMap boxes
  let localDir := fun i => (⟨merged,rows i,[]⟩ : Directory)
  let ok := fun i => ∀ r ∈ rows i, r.Valid merged bank
  let f := fun i => ((localDir i).observations bank).elim 0 (fieldWeight values)
  have valid : (∀ r ∈ (Directory.mergeSites sites boxes rows reports).records,
      r.Valid (Directory.mergeSites sites boxes rows reports).boxes bank) ↔ ∀ i ∈ sites, ok i := by
    simp only [Directory.mergeSites,List.forall_mem_flatMap,ok,merged]
  have product : ((Directory.mergeSites sites boxes rows reports).observations bank).elim 0 (fieldWeight values) =
      (sites.map f).prod := by
    rw [observations_eq values,Directory.mergeSites_occurrences]
    let score := fun o : Occurrence => (o.factor.observe bank o.offset o.copy).elim 0 (fieldEntry values)
    have split (is : List A) :
        ((is.flatMap (fun i => (localDir i).occurrences)).map score).prod = (is.map f).prod := by
      induction is with
      | nil => rfl
      | cons i is ih =>
        simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]
        exact congrArg (· * _) (observations_eq values (localDir i) bank).symm
    exact split sites
  unfold guarded
  rw [if_congr valid product rfl]
  let _ : DecidablePred ok := fun i => List.decidableBAll (Record.Valid merged bank) (rows i)
  exact guarded_product sites ok f

/-- Report words match the actual aggregate read. A rejected table read needs no report choice. -/
def Matches (D : Directory) (bank : ℕ → Bool) : Prop :=
  ∀ obs, D.observations bank = some obs → countsValid bank D.reportedCounts obs

variable [Fintype K]

/-- Actual checker output times the finite-field power scanner on the reported bit lists. -/
noncomputable def checked (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → K) : K :=
  let counts := fun i : Fin D.reportedCounts.length => D.reportedCounts[i].map bank
  (D.weight bank : K) * FieldStack.productPaths (FieldPowers.program v) FieldPowers.factor (fun _ => 1)
    (1+∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- The exact count gate between the executed scanner and the unrestricted signed factor product. -/
theorem checked_eq (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → K) :
    checked D bank v = if Matches D bank then guarded (FieldPowers.entry v) D bank else 0 := by
  unfold checked
  rw [FieldPowers.cell_weight]
  unfold Matches guarded
  cases he : D.observations bank with
  | none => simp
  | some obs =>
    by_cases hg : ∀ r ∈ D.records, r.Valid D.boxes bank
    · by_cases hc : countsValid bank D.reportedCounts obs
      · simp [hc,fieldWeight]
      · simp [hc]
    · simp [hg]

/-- The common counts filter a product of individual site field factors. -/
theorem checked_merge {A : Type*} (sites : List A) (boxes : A → List (List Factor))
    (rows : A → List Record) (reports : List (List ℕ)) (bank : ℕ → Bool) (v : Fin reports.length → K) :
    let D := Directory.mergeSites sites boxes rows reports
    checked D bank v = if Matches D bank then
      (sites.map (fun i => guarded (FieldPowers.entry v) ⟨sites.flatMap boxes,rows i,[]⟩ bank)).prod else 0 := by
  dsimp only
  exact (checked_eq (Directory.mergeSites sites boxes rows reports) bank v).trans
    (if_congr Iff.rfl (guarded_merge (FieldPowers.entry v) sites boxes rows reports bank) rfl)

end Packing.Inherited.MergeField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNativeDemandDestination

/-! # Both placement words at each original opaque descriptor or live field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- Each real prefix computes the same opaque or live destination as the signed
history, including a key with no occupied transmitted bits. -/
theorem placed_destination {s d k w word : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s ne np C d k w σ) (x : σ → Bool) (head origin : ℕ) (before after : ℕ → ℕ)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (width : ∀ p, bits (live p) = dir.block)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits word before) (z : dir.DestinationKey) :
    let t := destination N cell edgeID portID dir old live gap z
    dir.keyPlacement (ISA.placement after (bases origin ne C dir.entries).privatePairs)
      (ISA.placement after (bases origin ne C dir.entries).livePairs) z = (t.1.val,t.2) := by
  let run₀ := img.networkPlacement N cell aux siteID edgeID portID F net code fit dir old live width
    head origin gap before after run room
  cases z with
  | inl j => exact run₀.entry (.inl j)
  | inr j => exact run₀.entry (.inr j)

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNativeDemandPlacement

/-! # Reference bank of a sewn history's delivered words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (width : ∀ j, bits (live j) = dir.block)

local notation3 (prettyPrint := false) "pp" => privatePair N cell edges ports dir old live gap
local notation3 (prettyPrint := false) "lp" => livePair N cell edges ports dir old live gap
local notation3 (prettyPrint := false) "owner" => Sum.elim
  (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin C → Fin C)) (cell ∘ old)
local notation3 (prettyPrint := false) "index" => numbered (reserveID (C:=C) (suppliedID N cell edges ports))
local notation3 (prettyPrint := false) "size" => Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap))
  (fun _ : Fin dir.entries => dir.description)

/-- Place the original description and live inputs of the fixed network in
their typed native slots before any profile or writer execution. -/
noncomputable def referenceBank : Directory.BankPlacement dir pp lp _ owner index size where
  key := { toFun := Sum.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))
           inj' := by
             rintro (a|j) (b|k) h
             · exact congrArg Sum.inl (Sum.inr.inj h)
             · cases h
             · cases h
             · exact congrArg Sum.inr (live.injective ((suppliedPort N cell).injective (Sum.inl.inj (Sum.inl.inj h)))) }
  width_eq := by rintro (j|j); exacts [rfl,width j]
  entry := keyPair N cell edges ports dir old live gap

/-- The reference-bank keys are exactly the original metadata ordinal and
the actual supplied-port ordinal used by the native writer. -/
theorem referenceBank_key (j : dir.DestinationKey) :
    (referenceBank N cell edges ports dir old live gap width).key j =
      j.elim Sum.inr (fun z => Sum.inl (Sum.inl (suppliedPort N cell (live z)))) := rfl

/-- Every returned native private placement on this history has the same
physical word key as the reference bank, including at every live input. -/
theorem networkPlacement_key_reference {s d k b w : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ)
    (ids : N.Site ↪ Fin s) (F : Fields s ne np C d k b σ) (x : σ → Bool)
    (net : Represents N cell aux ids edges ports F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (head origin : ℕ) (before after : ℕ → ℕ)
    (pub : Image F (ids ∘ old) (ports ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits w before) (j : dir.DestinationKey) :
    (pub.networkPlacement N cell aux ids edges ports F net code fit dir old live width head origin gap
      before after run room).key j = (referenceBank N cell edges ports dir old live gap width).key j := by
  cases j <;> rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteBottomGridFactors

/-! # Finite scalar table positions on the concrete fine grid slab

Each retained fine site stores the genuine finite field row IDs and the
physical within-cell guessed or supplied lane of every input bit. Zero is
a valid scalar entry, and a zero-input site still stores its one table row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellSparse CellAddresses GridBoxes Inherited
open scoped BigOperators Classical

variable {D m n s : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ}
  (N : Network D P bits) (cell : N.Site → C) (v : C)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  {F : Type*} [Field F] [Fintype F]

/-- Actual field scalar at an allocated finite table ID. -/
noncomputable def scalarValue (F : Type*) [Field F] [Fintype F] : ℕ → F :=
  FieldPowers.entry (Fintype.equivFin F).symm

/-- Encoding and reading a finite field element also recovers the value zero. -/
theorem scalarValue_code (a : F) : scalarValue F (Fintype.equivFin F a).val = a := by
  simp [scalarValue,FieldPowers.entry]

/-- Physical fine lanes in the exact order used by the little-endian row directory. -/
noncomputable def scalarAddresses (z : {i : N.Site // cell i = v}) : List ℕ :=
  List.ofFn fun i : Fin (Fintype.card (FieldDirectory.Lane N z.val)) =>
    (lane N cell v edgeID portID z ((Fintype.equivFin _).symm i)).val

/-- One immutable gadget factor for a fine site, storing the true field row IDs. -/
noncomputable def scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v}) : Factor :=
  .gadget (scalarAddresses N cell v edgeID portID z) (FieldDirectory.rowIds N T z.val)

/-- The single-copy directory lists every retained fine site in physical site-name order. -/
noncomputable def scalarFactors (T : N.Tables F) : List Factor :=
  (siteList N cell v siteID).map (scalarFactor N cell v edgeID portID T)

omit [Field F] in
/-- Reading a sparse site selects exactly the row indexed by its current fine
lanes, at the supplied absolute offset and copy number. -/
theorem observe_scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v})
    (bank : ℕ → Bool) (off copy : ℕ) :
    (scalarFactor N cell v edgeID portID T z).observe bank off copy =
      some (false,some (Fintype.equivFin F (CellBox.localRow N T z.val
        (fun l => bank (off+(lane N cell v edgeID portID z l).val)))).val) := by
  let wires := (scalarAddresses N cell v edgeID portID z).map (off+·)
  let j := word bank wires
  have len : wires.length = Fintype.card (FieldDirectory.Lane N z.val) := by
    simp [wires,scalarAddresses]
  have hj : j < 2^Fintype.card (FieldDirectory.Lane N z.val) := len ▸ word_bound bank wires
  have digit (l : FieldDirectory.Lane N z.val) :
      j.testBit (Fintype.equivFin (FieldDirectory.Lane N z.val) l).val =
        bank (off+(lane N cell v edgeID portID z l).val) := by
    have h := word_digit bank wires (Fintype.equivFin (FieldDirectory.Lane N z.val) l).val
      (len.symm ▸ (Fintype.equivFin _ l).isLt)
    simpa [wires,scalarAddresses,j] using h
  unfold scalarFactor Factor.observe
  change (FieldDirectory.rowIds N T z.val)[j]?.map _ = _
  rw [List.getElem?_eq_getElem (by simpa [FieldDirectory.rowIds] using hj)]
  simp only [FieldDirectory.rowIds,List.getElem_ofFn,Option.map_some,FieldDirectory.row,
    CellBox.localRow,digit]

omit [Field F] in
/-- The complete immutable scalar portion can never reject due to a missing field entry. -/
theorem scalarFactors_present (T : N.Tables F) (bank : ℕ → Bool) (off copy : ℕ) :
    ∀ f ∈ scalarFactors N cell v siteID edgeID portID T, (f.observe bank off copy).isSome = true := by
  intro f hf
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hf
  simp [observe_scalarFactor]

/-- Reading the encoded scalar at a copy's real bank position gives its original
table value on the concatenated fine guessed and supplied bits. -/
theorem read_scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v}) (bank : ℕ → Bool) (off copy : ℕ)
    (g : Fin (guessedSize N cell v) → Bool) (x : Fin (suppliedSize N cell v) → Bool)
    (h : ∀ i : Fin (stride N cell v), bank (off+i.val) = copyBits N cell v g x i)
    (values : ℕ → F) (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    ((scalarFactor N cell v edgeID portID T z).observe bank off copy).elim 0
      (fieldEntry values) =
      T z.val (fun e k => (wire N cell v edgeID portID z e k).elim g x)
        (fun p k => x (port N cell v edgeID portID z p k)) := by
  rw [observe_scalarFactor]
  simp only [fieldEntry, Bool.false_eq_true, ite_false, Option.elim_some, one_mul, lookup, CellBox.localRow]
  congr 1 <;> funext e k <;> rw [h] <;>
    simp only [GridBoxes.lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]

omit [Fintype P] in
private theorem siteList_prod {Y : Type*} [CommMonoid Y] (f : {i : N.Site // cell i = v} → Y) :
    ((siteList N cell v siteID).map f).prod = ∏ i, f i := by
  let order := (Function.Embedding.subtype (fun i => cell i = v)).trans siteID
  let := LinearOrder.lift' order order.injective
  let e := (Fintype.orderIsoFinOfCardEq {i : N.Site // cell i = v} rfl).toEquiv
  change ((List.ofFn e).map f).prod = _
  rw [List.map_ofFn,List.prod_ofFn]
  exact e.prod_comp f

/-- Every fine site is visited once in the ordinary field product of an immutable copy. -/
theorem scalarFactors_product (T : N.Tables F) (bank : ℕ → Bool) (off copy : ℕ)
    (g : Fin (guessedSize N cell v) → Bool) (x : Fin (suppliedSize N cell v) → Bool)
    (h : ∀ i : Fin (stride N cell v), bank (off+i.val) = copyBits N cell v g x i)
    (values : ℕ → F) (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    ((scalarFactors N cell v siteID edgeID portID T).map (fun f =>
      (f.observe bank off copy).elim 0 (fieldEntry values))).prod =
      CellAddresses.factor N cell v edgeID portID T g x := by
  rw [scalarFactors,List.map_map,siteList_prod]
  exact Finset.prod_congr rfl fun z _ => read_scalarFactor N cell v edgeID portID T z bank off copy g x h values lookup

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalProfilePaidTags

/-! # The paid box reports the selected tagged entries, before evaluating their scalars -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals PaidBox Diagonal.CellEntries
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (extendWires extendPorts)
open scoped Classical

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    {Param Gadget : Type*} (e : PaidIdentity K D m) (src : Pack D P bits (Entry Param Gadget))
    (field : src.layout.Tables K) {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : src.layout.Edge → Bool) (first : Fin D × Bool)
    (q : ProfileCounts e (blocks src.layout bin perm m)) (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
    (a : A) (i : Fin e.count) (v : (e.net i).Site)

local notation3 "p₀" => (⟨src.layout,field⟩ : Pack D P bits K)
local notation3 "G₀" => (output e p₀ bin perm positive first q).layout
local notation3 "here₀" => PaidPhysical.site e p₀ bin perm positive first q a i v

/-- Every local assignment has exactly one successful staging word and reports exactly
the scalar positions occurring in its tagged product, including repeated positions. -/
theorem tag_read (edgeID : (G₀).Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (z : ∀ c : Incident G₀ here₀, Fin ((G₀).width c.val) → Bool)
    (x : ∀ u : Attached G₀ here₀, Fin (bits u.val) → Bool) :
    Nonempty ((physical e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos)).TagRead (inputWords G₀ edgeID portID here₀ z x) (fun _ => True)
      ((roundTags src bin perm e pos positive first q).table here₀ z x) num) := by
  let wires := extendWires G₀ here₀ z
  let ext := extendPorts G₀ here₀ x
  have hz : (fun c : Incident G₀ here₀ => wires c.val) = z := by
    funext c k
    simp only [wires,extendWires,dite_eq_left c.property]
  have hx : (fun u : Attached G₀ here₀ => ext u.val) = x := by
    funext u k
    simp only [ext,extendPorts,dite_eq_left u.property]
  let selected (j : Fin ((q a).val i)) := pos (selectedEntry e i v (q a).val
    (PaidPhysical.profileWires e p₀ bin perm positive first q a wires) j)
  let words := inputWords G₀ edgeID portID here₀ z x
  let canon := canonicalWork ((q a).val i) (incoming G₀ here₀) e i v
    (starts e p₀ bin perm positive first q a i v edgeID portID) words
  let seen := List.ofFn fun j => (false,some (num (selected j)))
  let tagged : (G₀).Tables (Entry Param Gadget) := (roundTags src bin perm e pos positive first q).table
  have ht := PaidPhysical.tagged_read e src field bin perm positive first q pos a i v wires ext
  change tagged here₀ (fun c : Incident G₀ here₀ => wires c.val) (fun u : Attached G₀ here₀ => ext u.val) = ∏ j, gadget (Param := Param) (selected j) at ht
  rw [hz,hx] at ht
  change Nonempty ((physical e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos)).TagRead words
    (fun _ => True) (tagged here₀ z x) num)
  rw [ht]
  have pass : (∏ j, gadget (Param := Param) (selected j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => WithZero.coe_ne_zero
  refine ⟨⟨canon,seen,trivial,?_,fun _ => PaidPhysical.observed_count (Param := Param) selected num⟩⟩
  intro g os _
  have h := physical_work_iff e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos) wires ext g os
  rw [hz,hx] at h
  exact h.trans ⟨fun h => ⟨pass,h⟩,And.right⟩

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFreePreparation

/-! # Recovering the one substituted index across all native team routes

The first team supplies the substitution choices. Every other team's
returned setup clamps its whole second field. The protected input range
survives geometry, directory compilation, data and pair writers, and
the native scheduler before being sent to its final grouped locations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM
open scoped Classical

variable {R r t pins link inner n w : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

/-- Every actual returning family of pin initializers has one common
substitution, read from the lead team's true private choices. -/
theorem returned_substitution (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (m : Fin (R+1) → Memory w)
    (s : Fin (R+1) → Bank w)
    (frame : ∀ u, Pins.Frame (PL u) (readings (pub u)) (readings (m u)))
    (frameFit : ∀ u, (pub u 0).val+24 < 2^w)
    (strideFit : ∀ u, (PL u).stride < 2^w) (countFit : ∀ u, (PL u).count < 2^w)
    (indexFit : pins ≤ r*(G.program.length+t)) (fits : ∀ u, LoopFits w (PL u))
    (separated : ∀ u, Separated (PL u)) (z : ∀ u, Pins.Return (pub u) (mac u) (s u) (m u)) :
    ∃ bits : Fin pins → Bool, (z 0).val.1.flatMap TeamRAM.Event.choices = List.ofFn bits ∧
      ∀ u, SubstitutionAt (PL u) (extendGuess bits) (z u).val.2.2 := by
  choose chosen choices image using fun u => substitution_of_return (PL u) (pub u) (mac u) (m u)
    (s u) (frame u) (frameFit u) (Nat.succ_pos _) (strideFit u) (countFit u) indexFit
    (fits u) (separated u) (z u) (z u).val.2.2 (fun _ _ => rfl)
  refine ⟨chosen 0,choices 0,?_⟩
  intro u
  by_cases hu : u = 0
  · subst u
    exact image 0
  · intro x hx
    have ha : ¬ (PL u).active x := fun ha => hu (Fin.ext ha.1)
    simpa only [ite_eq_right ha] using image u x hx

/-- Compiling the seven-word delivery directory protects the frozen index
strictly above the frame count and below the first emitted raw row. -/
theorem substitution_directory {P : Pins.Layout} {guess : ℕ → Bool} {m : Memory w}
    (h : SubstitutionAt P guess m) (frame base : ℕ) (rows : List Packing.Directory.Row)
    (low : frame+9 < P.ibase) (high : P.ibase+P.count ≤ base) :
    SubstitutionAt P guess (Packing.Directory.ISA.publish m frame base rows) := by
  intro x hx
  have start : P.ibase+x < base := by omega
  rw [Packing.Directory.ISA.publish,Function.update_of_ne (by omega : P.ibase+x ≠ frame+9)]
  rw [Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl start)]
  exact h x hx

/-- The physical geometry interpreter also leaves the entire frozen pin
array in place when its allocated scratch starts above the pin frame. -/
theorem substitution_geometry {P : Pins.Layout} {guess : ℕ → Bool} {m after : Memory w}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s final : Bank w}
    {fresh dest clock o : ℕ} {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)}
    (h : SubstitutionAt P guess m)
    (run : PackedHistoryCircuit.GeometryReturn pub mac s m fresh dest clock out trace final after)
    (upper : P.ibase+P.count ≤ fresh) : SubstitutionAt P guess after := by
  intro x hx
  rw [run.preserved _ (by omega)]
  exact h x hx

/-- Rewriting the private original-site placement changes only the slot
columns and per-cell counters. Frozen pins below both arrays survive. -/
theorem substitution_privatePlacement {P : Pins.Layout} {guess : ℕ → Bool} {m after : Memory w}
    (h : SubstitutionAt P guess m) (l : PrivatePlacement.Layout) {j : ℕ}
    (image : l.Image (readings m) j (readings after))
    (raw : P.ibase+P.count ≤ l.raw) (scratch : P.ibase+P.count ≤ l.scratch) :
    SubstitutionAt P guess after := by
  intro x hx
  apply Fin.ext
  have keep := image.outside (P.ibase+x) (fun k _ => by omega) (Or.inl (by omega))
  exact keep.trans (congrArg Fin.val (h x hx))

variable {G ib hb sb}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {V g entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w}
local notation "dir" => freeDirectory R r (G.program.length+t) link V g entries desc
local notation "Delivery" => ReturnedDelivery G inputPin ext wire dir pp lp owner origin stride H PL

/-- Actual shared-table emission and the scheduler image in the received
histories transport the frozen index to the memories used by the senders.
No byte equality at the receiving cell enters the numbered row formula. -/
theorem delivered_after_writers {I : Type*} (codec : PinCodec I pins) (delivery : Delivery)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    {bits : Fin pins → Bool} {i : I} (decoded : codec.decode bits = some i)
    (m : Fin (R+1) → Memory w) (sub : ∀ u, SubstitutionAt (PL u) (extendGuess bits) (m u))
    (emit : Fin (R+1) → DataWriter.Layout) (group : Fin (R+1) → Cube.SharedRows.Layout)
    (pub : Fin (R+1) → Arg → Word w)
    (shared : ∀ u, (group u).Emitted (readings (DataWriter.publish (emit u) (pub u) (m u))) (delivery.before u))
    (frame : ∀ u, (group u).frame = (pub u 0).val) (records : ∀ u, (group u).records = (emit u).output)
    (ordered : delivery.table.Ordered) (output : ∀ u, delivery.table.records = (emit u).output)
    (low : ∀ u, (pub u 0).val+13 < ib u) (high : ∀ u, ib u+(PL u).count ≤ (emit u).output)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedBank lp owner origin stride H a.1 a.2 = freeBits G (codec.encode i) z := by
  apply received_free_bank codec delivery hg room decoded _ z
  intro u
  exact (sub u).through_writers (emit u) (pub u) (shared u) (frame u) (records u)
    (delivery.image u) ordered (output u) (low u) (high u)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNativeDemandCableCast

/-! # Reindexing the private and live placement tables of native demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing

variable {D C ne ne' np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne = ne') (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ)

/-- The entire native table of original descriptor placements, including its default
outside the declared entries, is invariant under reindexing the cable rectangle. -/
theorem privatePair_cast_cables :
    privatePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      privatePair N cell edge port dir old live gap := by
  subst ne'
  rfl

/-- The team-major live placement table has the same addresses at every index. -/
theorem livePair_cast_cables :
    livePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      livePair N cell edge port dir old live gap := by
  subst ne'
  rfl

/-- The original ordered list of seven-word demand rows, including the widths
that index later claims, survives the cable rectangle cast. -/
theorem rows_cast_cables :
    rows N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      rows N cell edge port dir old live gap := by
  subst ne'
  rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end
