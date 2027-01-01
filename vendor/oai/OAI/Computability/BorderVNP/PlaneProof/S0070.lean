module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0062

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedVertexModel

/-! # Numbering exactly the packet vertices incident at one group

For one packet and one of its two grouping symbols, the selected cube bit
is fixed. Insert this bit into the little-endian rank of the remaining
coordinates. Division and remainder recover the local rank and all physical
vertex numbers in that group occur exactly once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Little-endian index of the binary cube vertex. -/
def number {a : ℕ} : Vertex a ≃ Fin (2^a) := finFunctionFinEquiv

/-- Bit read from a product-alphabet label's little-endian word. -/
theorem digit_number {a b : ℕ} (u : Label a b) (i : Fin a) :
    (finFunctionFinEquiv u).val / b^i.val % b = (u i).val :=
  congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply u) i)

/-- Insert one digit at the binary place `scale`, preserving the other digits. -/
def insertBit (scale bit k : ℕ) := scale*(2*(k/scale)+bit) + k%scale

/-- Delete the binary digit at the given place. -/
def removeBit (scale k : ℕ) := scale*(k/scale/2) + k%scale

/-- The upper or lower alphabet symbol at the chosen grouping coordinate. -/
def groupSymbol (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) : Fin d :=
  if high then (p.1.1 i).val.2 else (p.1.1 i).val.1

/-- Reversing a packet flips just the first coordinate's grouping bit. -/
def ownerBit (i : Fin (n+1)) (orientation high : Bool) : Bool :=
  if i = 0 then xor high orientation else high

private theorem vertex_iff (p : Packet n d blocks) (v : Vertex (n+1)) (i : Fin (n+1)) (high : Bool) :
    vertexLabel p v i = groupSymbol p i high ↔ finTwoEquiv (v i) = ownerBit i p.1.2 high := by
  have h := (p.1.1 i).property.ne
  by_cases hi : i = 0
  · subst i
    cases high <;> cases hor : p.1.2 <;> cases hv : finTwoEquiv (v 0) <;>
      simp [vertexLabel, cornerBits, groupSymbol, ownerBit, hor, hv, h, h.symm]
  · cases high <;> cases hor : p.1.2 <;> cases hv : finTwoEquiv (v i) <;>
      simp [vertexLabel, cornerBits, groupSymbol, ownerBit, hi, hv, h, h.symm]

private theorem bool_injective : Function.Injective Bool.toNat := by decide

private theorem bit_toNat (v : Fin 2) : (finTwoEquiv v).toNat = v.val := by fin_cases v <;> rfl

private theorem mixed_lt {scale high low top : ℕ} (hl : low < scale) (hh : high < top) :
    scale*high + low < scale*top := by
  calc
    _ < scale*high+scale := Nat.add_lt_add_left hl _
    _ = scale*(high+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

private theorem high_count (i : Fin (n+1)) : 2^i.val * 2^(n-i.val) = 2^n := by
  rw [← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ n)]

/-- Inserting one bit preserves the full-vertex index bound. -/
theorem insert_lt (i : Fin (n+1)) (bit : Bool) (k : Fin (2^n)) :
    insertBit (2^i.val) bit.toNat k.val < 2^(n+1) := by
  have hs : 0 < 2^i.val := pow_pos (by decide) _
  have hk : k.val / 2^i.val < 2^(n-i.val) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    simpa only [mul_comm (2^(n-i.val)), high_count i] using k.isLt)
  have hh : 2*(k.val/2^i.val)+bit.toNat < 2*(2^(n-i.val)) := by have := bit.toNat_le; omega
  calc
    _ < 2^i.val * (2 * (2^(n-i.val))) := mixed_lt (Nat.mod_lt _ hs) hh
    _ = _ := by rw [mul_left_comm, high_count, pow_succ']

private theorem remove_lt (i : Fin (n+1)) (v : Fin (2^(n+1))) : removeBit (2^i.val) v.val < 2^n := by
  have hs : 0 < 2^i.val := pow_pos (by decide) _
  have hh : v.val / 2^i.val < 2*(2^(n-i.val)) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    rw [mul_assoc, mul_comm (2^(n-i.val)), high_count, ← pow_succ']; exact v.isLt)
  exact (mixed_lt (Nat.mod_lt v.val hs) (show v.val / 2^i.val / 2 < 2^(n-i.val) by omega)).trans_eq
    (high_count i)

private theorem insert_digit {s : ℕ} (hs : 0 < s) (b : Bool) (k : ℕ) :
    insertBit s b.toNat k / s % 2 = b.toNat := by
  simp only [insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), add_zero, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by have := b.toNat_le; omega)

private theorem remove_insert {s : ℕ} (hs : 0 < s) (b : Bool) (k : ℕ) :
    removeBit s (insertBit s b.toNat k) = k := by
  simp only [removeBit, insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), add_zero,
    Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (show b.toNat < 2 by have := b.toNat_le; omega),
    Nat.mul_add_mod, Nat.mod_mod, Nat.div_add_mod]

private theorem insert_remove {s v : ℕ} (hs : 0 < s) {b : ℕ} (h : v/s % 2 = b) :
    insertBit s b (removeBit s v) = v := by
  simp only [← h, removeBit, insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs),
    add_zero, Nat.div_add_mod, Nat.mul_add_mod, Nat.mod_mod]

/-- The native integer loop index enumerates precisely the vertices of the
packet incident at one specified symbol of the grouping coordinate. -/
def owned (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) :
    Fin (2^n) ≃ {v : Vertex (n+1) // vertexLabel p v i = groupSymbol p i high} where
  toFun k :=
    let b := ownerBit i p.1.2 high
    let x : Fin (2^(n+1)) := ⟨insertBit (2^i.val) b.toNat k.val, insert_lt i b k⟩
    ⟨number.symm x, (vertex_iff p _ i high).mpr (by
      apply bool_injective
      rw [bit_toNat (number.symm x i), ← digit_number (b := 2) (number.symm x) i, show finFunctionFinEquiv (number.symm x) = x from number.apply_symm_apply x]
      exact insert_digit (pow_pos (by decide) _) _ _)⟩
  invFun v := ⟨removeBit (2^i.val) (number v.val).val, remove_lt i _⟩
  left_inv k := Fin.ext (by
    dsimp only
    rw [number.apply_symm_apply]
    exact remove_insert (pow_pos (by decide) _) _ _)
  right_inv v := by
    apply Subtype.ext
    apply number.injective
    simp only [number.apply_symm_apply]
    apply Fin.ext
    apply insert_remove (pow_pos (by decide) _)
    rw [show number v.val = finFunctionFinEquiv v.val from rfl, digit_number (b := 2) v.val i, ← bit_toNat (v.val i),
      (vertex_iff ..).mp v.property]

/-- The inserted index is the actual table ordinal of the owned vertex. -/
theorem number_owned (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) (k : Fin (2^n)) :
    (number ((owned p i high k).val)).val = insertBit (2^i.val) (ownerBit i p.1.2 high).toNat k.val :=
  congrArg Fin.val (number.apply_symm_apply _)

end Cube.Physical.VertexIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryBudget

/-! # Source traffic of the executable Section 7.3 delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Bits of the compact directory classified by their original candidate and source team.
Empty intersections have empty fibers, exactly as in the compacting writer. -/
abbrev SourceBits (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ) :=
  (i : Fin d.candidates) × Fin (if (d.row pp lp i).team = team then (d.row pp lp i).width else 0)

/-- Each private-tail bit may be sourced once in addition to its occurrence among the
ordinary literal pins. Additional-field bits occupy their own addresses. -/
abbrev SourceSlots (d : Layout) :=
  (Fin d.processors × Fin (d.literal/2)) ⊕ (Fin d.processors × Fin d.fields × Fin d.literal)

private def decode (d : Layout) (team : ℕ) : SourceSlots d → ℕ × ℕ
  | .inl (p,a) => d.recoverPrivate team p a
  | .inr (p,f,a) => d.recoverLive team p f a

private theorem liveReencode (d : Layout) (i : ℕ) (hi : 2*d.entries ≤ i) :
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let u := j/k
    let a := u/d.fields
    d.liveIndex (a/d.processors) (a%d.processors) (u%d.fields) (j%k) = i := by
  simp only [Layout.liveIndex,Nat.div_add_mod]
  rw [Nat.add_assoc,Nat.div_add_mod,Nat.add_sub_of_le hi]

private theorem reconstruct (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block)
    (b : SourceBits d pp lp team) : ∃ a : SourceSlots d, decode d team a = (b.1.val,b.2.val) := by
  obtain ⟨i,e⟩ := b
  let row := d.row pp lp i
  have he := e.isLt
  change e.val < (if row.team = team then row.width else 0) at he
  by_cases hteam : row.team = team
  · have hwidth : e.val < row.width := he.trans_eq (ite_eq_left hteam)
    by_cases priv : i.val < 2*d.entries
    · let j := i.val/2
      let k := i.val%2
      have er : row = d.privateRow pp j k := by simp only [row,Layout.row,priv,ite_true,j,k]
      have hr : row.processor < d.processors := by
        rw [er]
        exact Nat.mod_lt _ hp
      have hh := d.recover_privateRow pp j k e.val (er ▸ hwidth)
      rw [← er] at hh
      obtain ⟨ht,hback⟩ := hh
      let a : SourceSlots d := .inl (⟨row.processor,hr⟩,⟨row.offset+e-(d.literal-d.literal/2),ht⟩)
      refine ⟨a,?_⟩
      change d.recoverPrivate team row.processor _ = _
      exact ((congrArg (fun t => d.recoverPrivate t row.processor (row.offset+e-(d.literal-d.literal/2))) hteam.symm).trans hback).trans (Prod.ext (Nat.div_add_mod i.val 2) rfl)
    · let j := i.val-2*d.entries
      let k := d.literal/d.block+2
      let u := j/k
      let a := u/d.fields
      let t := a/d.processors
      let p := a%d.processors
      let f := u%d.fields
      let step := j%k
      have er : row = d.liveRow lp t p f step := by simp only [row,Layout.row,priv,ite_false,t,p,f,step,a,u,j,k]
      have hh := d.recover_liveRow lp t p f step e.val hb (er ▸ hwidth)
      rw [← er] at hh
      obtain ⟨ht,hback⟩ := hh
      have hr : row.processor < d.processors := er ▸ Nat.mod_lt _ hp
      have hfield : row.field < d.fields := er ▸ Nat.mod_lt _ hf
      let s : SourceSlots d := .inr (⟨row.processor,hr⟩,⟨row.field,hfield⟩,⟨row.offset+e,ht⟩)
      refine ⟨s,?_⟩
      change d.recoverLive team row.processor row.field (row.offset+e) = _
      exact ((congrArg (fun t => d.recoverLive t row.processor row.field (row.offset+e)) hteam.symm).trans hback).trans (Prod.ext (liveReencode d i.val (by omega)) rfl)
  · exact (Nat.not_lt_zero _ (he.trans_eq (ite_eq_right hteam))).elim

/-- Source bits carried by the actual compact directory inject into the distinct
processor-tail and literal/extra field positions within their source team. -/
theorem Layout.outgoing_bound (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block) :
    (∑ i : Fin d.candidates, if (d.row pp lp i).team = team then (d.row pp lp i).width else 0) ≤
      d.processors*(d.literal/2) + d.processors*(d.fields*d.literal) := by
  classical
  let addr (b : SourceBits d pp lp team) := Classical.choose (reconstruct d pp lp team hp hf hb b)
  have inv (b : SourceBits d pp lp team) : decode d team (addr b) = (b.1.val,b.2.val) :=
    Classical.choose_spec (reconstruct d pp lp team hp hf hb b)
  have hinj : Function.Injective addr := by
    rintro ⟨i,e⟩ ⟨j,f⟩ eq
    have h := (inv ⟨i,e⟩).symm.trans ((congrArg (decode d team) eq).trans (inv ⟨j,f⟩))
    have hij : i = j := Fin.ext (congrArg Prod.fst h)
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd h))
  simpa only [SourceBits,SourceSlots,Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_prod] using Fintype.card_le_of_injective addr hinj

/-- The same outgoing bound holds when summed directly over the populated rows read
by the router. This gives at most twice the team's literal width for one source field
and at most three times that width when the additional pinned field is present. -/
theorem Layout.populated_outgoing (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block) :
    ((d.directory pp lp).map fun r => if r.team = team then r.width else 0).sum ≤
      (d.fields+1)*(d.processors*d.literal) := by
  let cost (r : Row) := if r.team = team then r.width else 0
  have del (xs : List Row) :
      ((xs.filter fun r => 0 < r.width).map cost).sum = (xs.map cost).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : 0 < x.width
      · simp [h,ih]
      · have h0 : x.width = 0 := by omega
        simp [ih,cost,h0]
  have eq : ((d.directory pp lp).map cost).sum =
      ∑ i : Fin d.candidates, cost (d.row pp lp i) := by
    rw [directory,del,List.map_map,Finset.sum_fin_eq_sum_range]
    rw [← List.sum_toFinset (cost ∘ d.row pp lp) List.nodup_range, List.toFinset_range]
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  change ((d.directory pp lp).map cost).sum ≤ _
  rw [eq]
  calc
    _ ≤ _ := d.outgoing_bound pp lp team hp hf hb
    _ ≤ d.processors*d.literal+d.processors*(d.fields*d.literal) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_self ..)) _
    _ = _ := by ring

end Packing.Directory

end BorderVNP
end Computability
end OAI

end
