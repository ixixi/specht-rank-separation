module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0246
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0115

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionPlacedProtection

/-! # Preservation of the source arrays below the cell and pair banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0224 (data_dest)

/-- Every reached store of a populated data row lies inside its cell allocation. -/
theorem data_destination_bounds {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    (i : Fin (d.directory pp lp).length) (team : Word w) (mode : Role)
    (sel : (rows i).selected team = some (some mode)) (reg : Reg) (dest : reg ∈ mode.destinations) :
    origin ≤ ((rows i).bank team reg).val ∧
      ((rows i).bank team reg).val+(rows i).width.val ≤ origin+cells*stride := by
  obtain rfl := data_dest hw (cols.kind i) sel dest
  let r := (d.directory pp lp)[i.val]
  have positive : 0 < r.width := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt :
    r ∈ d.directory pp lp)).2
  let j : Fin r.width := ⟨r.width-1,by omega⟩
  have upper := placement.deliveredAt_lt bound origin stride room ⟨i,j⟩
  change origin+r.cell*stride+r.slot+j.val < origin+cells*stride at upper
  change origin ≤ (rows i).dstB.val ∧ (rows i).dstB.val+(rows i).width.val ≤ _
  rw [cols.destination,cols.width]
  change origin ≤ origin+r.cell*stride+r.slot ∧ origin+r.cell*stride+r.slot+r.width ≤ _
  dsimp only [j] at upper
  omega

/-- All native data and symbol-pair writes protect every processor or prepared pin
address below the first cell bank. The statement holds for any selected role on any
team, even when a later shared row is local to both endpoints. -/
theorem placed_protects_below_banks {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    {k : ℕ} (reached : k < g.dataCount+g.groups.choose 2) (team : Word w)
    {a : ℕ} (low : a < min origin g.banks) : (rows k).protectsCell team a := by
  intro mode sel reg dest
  by_cases hd : k < (d.directory pp lp).length
  · obtain ⟨lo,hi⟩ := data_destination_bounds placement bound origin stride room hw cols ⟨k,hd⟩ team mode sel reg dest
    exact ⟨hi.trans (by omega),Or.inl ((lt_min_iff.mp low).1.trans_le lo)⟩
  · obtain ⟨lo,hi⟩ := shared_destination_bounds shared capacity k (by omega) reached team mode reg dest
    exact ⟨hi,Or.inl ((lt_min_iff.mp low).2.trans_le lo)⟩

/-- Data-first specialization of the protected prefix. -/
theorem placed_protects_below {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    {k : ℕ} (reached : k < g.dataCount+g.groups.choose 2) (team : Word w)
    {a : ℕ} (low : a < origin) : (rows k).protectsCell team a :=
  placed_protects_below_banks placement bound origin stride room hw cols shared count (by omega) capacity
    reached team (lt_min_iff.mpr ⟨low,by omega⟩)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeNumbering

/-! # Transport of the actual selected unary slots and scalar lookup positions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing
open scoped BigOperators Classical

variable {Team Param Gadget Team' Param' Gadget' : Type*}

/-- Number a passing pair of counter vectors. Failed local assignments keep
their rejection tag, even if the passing pair of counters would be zero. -/
noncomputable def numberEntry (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') :
    Entry Param Gadget → Entry Param' Gadget' :=
  WithZero.recZeroCoe 0 fun z => passed (z.toAdd.1.mapDomain param) (z.toAdd.2.mapDomain scalar)

theorem counters_numberEntry (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') (z : Entry Param Gadget) :
    counters (numberEntry param scalar z) =
      ((counters z).1.mapDomain param,(counters z).2.mapDomain scalar) := by
  induction z using WithZero.recZeroCoe with
  | zero => simp [numberEntry,counters]; rfl
  | coe z => rfl

theorem numberEntry_gadget (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') (g : Gadget) :
    numberEntry param scalar (gadget g) = gadget (scalar g) := by
  change passed (Finsupp.mapDomain param 0) (Finsupp.mapDomain scalar (Finsupp.single g 1)) = _
  rw [Finsupp.mapDomain_zero,Finsupp.mapDomain_single]
  rfl

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

/-- Original batch, grammar-label and binary-place numbering for the true
power occurrence. Its binary place is the one used by the native reader. -/
def numberSlot (team : Team ≃ Team') (param : Param ≃ Param') :
    PowerSlot Team Param b ≃ PowerSlot Team' Param' b :=
  team.prodCongr (param.prodCongr (Equiv.refl (Fin b)))

/-- Apply the grammar and scalar numberings independently to each stored site entry. -/
noncomputable def numberTables (param : Param ≃ Param') (scalar : Gadget ≃ Gadget')
    (tags : N.Tables (Entry Param Gadget)) : N.Tables (Entry Param' Gadget') :=
  fun v e x => numberEntry param scalar (tags v e x)

namespace PowerWords

variable [Fintype Team] [Fintype Team'] [Fintype Param] [Fintype Param']
    {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags)
    (team : Team ≃ Team') (param : Param ≃ Param') (scalar : Gadget ≃ Gadget')

/-- Read exactly the same original bits and hosting sites after replacing
their external names by the finite integers used by the team RAM. -/
noncomputable def number : PowerWords Team' Param' Gadget' b N (numberTables param scalar tags) where
  site j := words.site ((numberSlot team param).symm j)
  selected v e x j := words.selected v e x ((numberSlot team param).symm j)
  located v e x j := words.located v e x _
  exact v e x := by
    change (counters (numberEntry param scalar (tags v e x))).1 = _
    rw [counters_numberEntry,words.exact,Finsupp.mapDomain_finsetSum]
    apply Fintype.sum_equiv (numberSlot team param)
    intro j
    rw [Equiv.symm_apply_apply]
    simp [slotPower,numberSlot]

theorem number_localUse (e : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N)
    (t : Team') (p : Param') (j : Fin b) :
    (words.number team param scalar).localUse e x t p j =
      words.localUse e x (team.symm t) (param.symm p) j := rfl

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end
