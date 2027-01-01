module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.VPVNP.GrammarSize
public import OAI.Computability.BorderVNP.PlaneProof.S0361
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0363
public import OAI.Computability.BorderVNP.PlaneProof.S0305
public import OAI.Computability.BorderVNP.PlaneProof.S0306
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0098

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedGridSelectedNames

/-! # Selected wires and named choices on the physical grid

Each unary descriptor contributes its source name and its actual fine-wire
address at the same ordinal. Reading the stored fine assignment at this
address recovers the source's value in the chosen hidden grid assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse

private def selectedEntries (fs : List Factor) : List (ℕ × Port) :=
  fs.filterMap fun f => match f with | .unary k tag => some (k,tag) | _ => none

private theorem selectedEntries_wires (fs : List Factor) : (selectedEntries fs).map Prod.fst = selectedWires fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedEntries,selectedWires] at * <;> assumption

private theorem selectedEntries_tags (next : ℕ) (fs : List Factor) :
    (selectedEntries fs).map Prod.snd = (sidecar next fs).map Prod.fst := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedEntries,sidecar] at * <;> apply ih

/-- The selected wire at a native ordinal belongs to the very same original
unary factor as the source tag at that ordinal. -/
theorem selected_entry (next : ℕ) (fs : List Factor) (r : Fin (sidecar next fs).length) :
    Factor.unary ((selectedWires fs)[r.val]'(by simpa using r.isLt)) ((sidecar next fs).get r).1 ∈ fs := by
  have ht := selectedEntries_tags next fs
  have hw := selectedEntries_wires fs
  have len := congrArg List.length ht
  simp only [List.length_map] at len
  let i : Fin (selectedEntries fs).length := ⟨r.val,by rw [len]; exact r.isLt⟩
  have hval (k : ℕ) {T : Type} (a b : List T) (he : a = b) (h : k < a.length) :
      a[k] = b[k]'(he ▸ h) := by subst b; rfl
  have hk := hval r.val _ _ hw (by simpa only [List.length_map] using i.isLt)
  have hn := hval r.val _ _ ht (by simpa only [List.length_map] using i.isLt)
  simp only [List.getElem_map] at hk hn
  obtain ⟨f,hf,hfe⟩ := List.mem_filterMap.mp (List.get_mem (selectedEntries fs) i)
  cases f with
  | truth | sign | gadget => cases hfe
  | unary w tag =>
    have he : (w,tag) = (selectedEntries fs).get i := Option.some.inj hfe
    have hew := (congrArg Prod.fst he).trans hk
    have het := (congrArg Prod.snd he).trans hn
    simpa only [← hew,List.get_eq_getElem,← het] using hf

end Packing.BottomReports

namespace Packing.GridBoxes

open Crossing CellSparse BottomReports Diagonal.CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable (rules : ∀ v, Rule N v)
variable {C Q : Type} [Fintype C] [DecidableEq C] (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (hidden : ∀ c, N.InsideAssignment cell c) {src dst : Q → C} {H : ℕ}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable {s m n : ℕ} (siteID : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)

private theorem read_selected (c : C) (u : {v : N.Site // cell v = c}) (l : CellBox.Lane N u.val) (tag : Port)
    (isUnary : rules u.val = .unary l tag) (a x) (bank : ℕ → Bool) (off copy : ℕ)
    (aligned : ∀ k, bank (off+k.val) = physicalBits cell position hidden pack edges ports c a x k) :
    bank (off+(lane N cell c edges ports u l).val) =
      cellRead cell position hidden pack (sourceBit rules) c u a x := by
  let probe (w : N.Site) : Rule N w :=
    if h : u.val = w then h ▸ (Rule.truth (N := N) (v := u.val) (fun read => read l)) else .truth (fun _ => false)
  have hu : probe u.val = .truth (fun read => read l) := by simp [probe]
  calc
    _ = accepts N cell c edges ports u bank off copy (probe u.val) := by rw [hu]; rfl
    _ = cellRead cell position hidden pack (guard probe (fun p => bank (p.atBit copy 0))) c u a x :=
      accepts_cellRead cell position hidden pack edges ports probe c u a x bank off copy aligned
    _ = _ := by
      unfold cellRead fineFactor guard sourceBit
      rw [hu,isUnary]
      rfl

variable (c : C)
local notation "original" => factors N cell c siteID edges ports (fun v => rules (Subtype.val v))
variable (unique : ∀ u v p, ruleTag (rules u) = some p → ruleTag (rules v) = some p → u = v)
include unique

/-- At each stored row, a typed bundle's exact use bit is the named source bit
of the chosen hidden and supplied grid assignment. -/
theorem physicalBundle_trueReport (h : BundleHeader) (body : List Factor) (bank : ℕ → Bool)
    (i : Fin h.copies) (r : Fin (sidecar h.orig original).length) (a x)
    (aligned : ∀ k, bank (h.boxBase+i.val*h.stride+k.val) = physicalBits cell position hidden pack edges ports c a x k) :
    (physicalBundle h body original bank).uses
      (finProdFinEquiv (⟨r.val,by simpa [physicalBundle] using r.isLt⟩,i)) =
      trueReports rules cell position hidden pack c a x ((sidecar h.orig original).get r).1 := by
  let tag := ((sidecar h.orig original).get r).1
  let w := (selectedWires original)[r.val]'(by simpa using r.isLt)
  obtain ⟨u,_,hu⟩ := List.mem_map.mp (selected_entry h.orig original r)
  change ruleFactor N cell c edges ports u (Fintype.equivFin _) (rules u.val) = .unary w tag at hu
  cases hr : rules u.val with
  | truth f => simp only [hr,ruleFactor,reduceCtorEq] at hu
  | unary l t =>
    simp only [hr,ruleFactor,Factor.unary.injEq] at hu
    have htag : ruleTag (rules u.val) = some tag := by rw [hr]; exact congrArg some hu.2
    let pos : Fin (positions h.orig original).length := ⟨r.val,by simpa using r.isLt⟩
    apply (physicalBundle_use h body original bank pos i).trans
    rw [trueReports_at rules cell position hidden pack unique c u a x tag htag]
    change bank (h.boxBase+i.val*h.stride+w) = _
    rw [← hu.1]
    exact read_selected rules cell position hidden pack edges ports c u l t hr a x bank _ i.val aligned

/-- The native name resolver and the grid report function agree on all tags.
An absent name gives false in both representations. -/
theorem bundleUse_trueReports (h : BundleHeader) (body : List Factor) (bank : ℕ → Bool) (i : Fin h.copies)
    (distinct : ((sidecar h.orig original).map Prod.fst).Nodup) (a x)
    (aligned : ∀ k, bank (h.boxBase+i.val*h.stride+k.val) = physicalBits cell position hidden pack edges ports c a x k) :
    bundleUse h body original bank i = trueReports rules cell position hidden pack c a x := by
  funext tag
  by_cases hm : tag ∈ (sidecar h.orig original).map Prod.fst
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp hp
    exact (bundleUse_row h body original bank i distinct r).trans
      (physicalBundle_trueReport rules cell position hidden pack siteID edges ports c unique h body bank i r a x aligned)
  · have absent : ¬ ∃ u : {v : N.Site // cell v = c},ruleTag (rules u.val) = some tag := by
      rintro ⟨u,hu⟩
      apply hm
      rw [sidecar_tags]
      exact List.mem_filterMap.mpr ⟨ruleFactor N cell c edges ports u (Fintype.equivFin _) (rules u.val),
        List.mem_map.mpr ⟨u,mem_siteList ..,rfl⟩,(factorTag_rule ..).trans hu⟩
    rw [bundleUse,resolve,dite_eq_right hm,trueReports,dite_eq_right absent]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomSupplementRows

/-! # Charging the actual supplemental list to distinct retained birth boxes

Every marked source in the final cell's stable list was an immutable one-copy
factor in an original birth site. Its equality costs one sparse row, regardless
of multiplicity. A second contribution of one row per original description
pins its unused suffix. Both fit in the actual public record load of the cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Shortening CellSparse Inherited
open scoped Classical

private theorem factor_pos (f : Factor) : 0 < (Packet.factor f).length := by
  cases f <;> simp [Packet.factor]

private theorem payload_length (fs : List Factor) : fs.length ≤ (fs.flatMap Packet.factor).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have hh := factor_pos f
    omega

/-- Retention changes neither the ordering nor the bytes of any immutable private
one-copy table. -/
theorem retention_boxes {a s : Site} (p : a.Retention s) : s.boxes = a.boxes := by
  induction p with
  | refl => rfl
  | layer prev cuts read cover ih => exact ih
  | forced prev read ih => exact ih

/-- One body containing the staged factors pays for all of its weighted source
rows and its private suffix record. -/
theorem source_count_le_static {s : Site} (body original : List Factor)
    (one : s.boxes = [body]) (stored : original.length ≤ body.length) :
    count original+1 ≤ s.staticNodes := by
  have hc := BottomGridBank.count_le_length original
  have hp := payload_length body
  have hh : body.length+1 ≤ (Packet.fieldList (Packet.fieldList Packet.factor) s.boxes).length := by
    rw [one]
    simp [Packet.fieldList] at *
    omega
  unfold Site.staticNodes
  omega

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (program : N.Site → Site)
variable (host : J ↪ N.Site) (bundle : J → Bundle) (c : ℕ)

omit [Fintype J] in
/-- The actual supplemental row count of any stable owner sublist is bounded by the
installed local history budget. Every participating fine host occurs once. -/
theorem supplemental_rows_le (origins : List J) (nd : origins.Nodup) (owned : ∀ j ∈ origins, cell (host j) = c)
    (source : ∀ j ∈ origins, ∃ (birth : Site) (body : List Factor), Nonempty (birth.Retention (program (host j))) ∧
      birth.boxes = [body] ∧ (bundle j).factors.length ≤ body.length) :
    ((origins.map bundle).map (fun b => count b.factors)).sum + (origins.map bundle).length ≤
      localRecords N false (fun v => (program v).staticNodes) (fun v => (program v).expandedLoad)
        (fun v => cell v = c) := by
  let f := fun j => count (bundle j).factors+1
  have countRows : ((origins.map bundle).map (fun b => count b.factors)).sum + (origins.map bundle).length =
      (origins.map f).sum := by
    have eq (xs : List J) : ((xs.map bundle).map (fun b => count b.factors)).sum + (xs.map bundle).length =
        (xs.map f).sum := by
      induction xs with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons] at *
        dsimp only [f] at *
        omega
    exact eq origins
  rw [countRows,← List.sum_toFinset f nd]
  let weight := fun v => if cell v = c then boxCost false (program v).staticNodes (program v).expandedLoad else 0
  have each (j) (hj : j ∈ origins.toFinset) : f j ≤ weight (host j) := by
    have hm := List.mem_toFinset.mp hj
    obtain ⟨birth,body,⟨r⟩,hb,hs⟩ := source j hm
    have h := source_count_le_static body (bundle j).factors ((retention_boxes r).trans hb) hs
    simp only [weight,owned j hm,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero]
    exact h.trans (Nat.le_add_right _ _)
  have sub := Finset.sum_le_sum each
  rw [← Finset.sum_map origins.toFinset host weight] at sub
  have full := sub.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  apply full.trans
  unfold localRecords
  have first : (∑ v, weight v) = testedWidth (fun v => boxCost false (program v).staticNodes (program v).expandedLoad)
      (fun v => cell v = c) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : cell v = c <;> simp [weight,h]
  rw [first]
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

omit [Fintype P] in
/-- The sparse use bits of the actual sorted cell list, with no density
requirement on that sublist, fit inside its local expanded site storage. -/
theorem supplemental_uses_le {s : ℕ} (siteID : N.Site ↪ Fin s)
    (operands : RetainedOperands N cell program siteID host bundle)
    (cap : ∀ j, count (bundle j).factors ≤ (bundle j).header.cap)
    (stride : ∀ j, (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap)
    (origins : List J) (nd : origins.Nodup) (owned : ∀ j ∈ origins, cell (host j) = c) :
    ((origins.map bundle).map Bundle.useBits).sum ≤ CellAddresses.siteSize N cell c (fun v => (program v).size) := by
  let f := fun j => (bundle j).useBits
  have h := owned_report_le N cell program siteID host bundle operands c cap stride
  simp only [List.map_map]
  change (origins.map f).sum ≤ _
  rw [← List.sum_toFinset f nd]
  let p := fun j => cell (host j) = c
  have member : ∀ j ∈ origins.toFinset, p j := fun j h => owned j (List.mem_toFinset.mp h)
  rw [← Finset.sum_subtype_of_mem f member]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (h.1.trans h.2)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridSeedWordsFit

/-! # Exact integer decoding of the prewired seed's padded body and sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

/-- The finite parameter number actually written to a canonical seed sidecar. -/
noncomputable def seedLabelCode (n g : ℕ) : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ :=
  (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding

/-- The canonical enumeration takes values strictly inside its public parameter count. -/
theorem seedLabelCode_lt (n g : ℕ) (p : GrammarLabel (Fin n × Bool) (Fin g) n) :
    seedLabelCode n g p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) :=
  (Fintype.equivFin _ p).isLt

/-- The actual state count of the parse circuit fits the parameter header estimate
under the processor hypothesis used to construct the prewired witness. -/
theorem seed_states_le (n s r : ℕ) (hr : (n+s+2)^24 ≤ r) :
    Fintype.card (ParseTable.State (Fin n × Bool) s) ≤ r := by
  simp only [ParseTable.State,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
  apply le_trans (b := (n+s+2)^2) (by nlinarith)
  exact (Nat.pow_le_pow_right (by omega : 0 < n+s+2) (by decide : 2 ≤ 24)).trans hr

/-- Grammar labels and exponent places fit in the common fixed binary header.
The parameter numbering can be any enumeration of the actual finite labels. -/
theorem label_header_room {n g r factor : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) :
    Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) ≤ 2^(factor*logWidth r n) := by
  let B := 2*n*r
  have hnB : n ≤ B := by dsimp [B]; nlinarith
  have hrB : r ≤ B := by dsimp [B]; nlinarith
  have hB : 2 ≤ B := by dsimp [B]; nlinarith
  have ht : g*(n*2) ≤ B := by dsimp [B]; nlinarith [Nat.mul_le_mul_right (2*n) hg]
  have hq : n^2*g^3 ≤ B^5 := by
    calc
      _ ≤ B^2*B^3 := Nat.mul_le_mul (Nat.pow_le_pow_left hnB _) (Nat.pow_le_pow_left (hg.trans hrB) _)
      _ = _ := by ring
  have hcount : Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) ≤ g*(n*2)+n^2*g^3 := by
    simpa using card_grammarLabel_le (Fin n × Bool) (Fin g) n
  have hB5 : B ≤ B^5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 1 ≤ 5)
  have hpower : B ≤ 2^(logWidth r n) := by
    rw [Shortening.PublicCapacity.public_logWidth]
    exact Nat.le_pow_clog (by decide) _
  calc
    _ ≤ B+B^5 := hcount.trans (Nat.add_le_add ht hq)
    _ ≤ B*B^5 := by nlinarith [Nat.mul_le_mul_right (B^5) hB]
    _ = B^6 := by ring
    _ ≤ (2^(logWidth r n))^6 := Nat.pow_le_pow_left hpower _
    _ = 2^(6*logWidth r n) := by rw [Nat.mul_comm 6,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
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
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation "body₀" => bodyBudget K₀
local notation "ps₀" => W.seedPositions position code siteID edgeID portID c
local notation "orig₀" => 3*seedSiteCapacity n r q depth + incoming (W.seedGrouped position) c

private theorem n_header {factor : ℕ} (hr : 1 ≤ r) (hf : 8 ≤ factor) : n < 2^(factor*logWidth r n) := by
  apply (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).trans_le
  apply Nat.pow_le_pow_right (by decide)
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (logWidth r n) (show 1 ≤ factor by omega)

/-- The true source tape's count, parameter, bit place and staged relative address
all fit before encoding in the fixed header words. -/
theorem seedPositions_fit {factor : ℕ} (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (room : K₀ ≤ n)
    (bounded : ∀ p, code p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n)) :
    TallySidecar.Fits (factor*logWidth r n) ps₀ := by
  have hn : 1 ≤ n := by have := d.isLt; omega
  have capS : seedSiteCapacity n r q depth ≤ K₀ := by unfold seedBoxCapacity; omega
  have hnH := n_header (n := n) hr hf
  have len := W.seedPositions_length position code siteID edgeID portID c
  have capRoom := W.seedBorn_room position c
  intro k hk
  rcases List.mem_cons.mp hk with he | hk
  · exact he ▸ (len.trans (capS.trans room)).trans_lt hnH
  obtain ⟨p,hp,hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  let j := W.sidecarEquiv position code siteID edgeID portID c orig₀ i
  have h := W.sidecarEquiv_fields position code siteID edgeID portID c orig₀ i
  change _ = code j.val.1 ∧ _ = j.val.2.val ∧ _ = orig₀+i.val at h
  rcases List.mem_cons.mp hk with h₁ | hk
  · exact h₁ ▸ h.1.symm ▸ (bounded j.val.1).trans_le (label_header_room hn hr hg hf)
  rcases List.mem_cons.mp hk with h₂ | hk
  · rw [h₂,h.2.1]
    have hArg : r*(2*d.val+1)+1 ≤ 2*n*r := by
      have hd : 2*d.val+2 ≤ 2*n := by have := d.isLt; omega
      nlinarith [Nat.mul_le_mul_left r hd]
    have hL : Nat.clog 2 (r*(2*d.val+1)+1) ≤ logWidth r n := by
      rw [Shortening.PublicCapacity.public_logWidth]
      exact Nat.clog_mono_right _ hArg
    apply (j.val.2.isLt.trans_le hL).trans_le (Nat.lt_two_pow_self.le.trans _)
    exact Nat.pow_le_pow_right (by decide) (by simpa using Nat.mul_le_mul_right (logWidth r n) (show 1 ≤ factor by omega))
  have he : k = _ := List.mem_singleton.mp hk
  rw [he,h.2.2]
  have hi := i.isLt.trans_le len
  unfold bottomStride at capRoom
  exact (show orig₀+i.val ≤ K₀ by omega).trans_lt (room.trans_lt hnH)

/-- Any received seed tape satisfying the paper's public common-size bounds
supplies the actual opaque body length and every named metadata integer exactly. -/
theorem seedTape_decoded {w factor : ℕ} (mem : BurstRAM.Memory w) (slot : ℕ)
    (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (room : K₀ ≤ n)
    (lengthRoom : seedDescriptionWidth n r q depth (factor*logWidth r n) body₀ ≤ n)
    (bounded : ∀ p, code p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (received : ∀ j : Fin (seedDescriptionWidth n r q depth (factor*logWidth r n) body₀), (mem (slot+j.val)).val =
      (W.seedTape position code siteID edgeID portID channelID groupID c (factor*logWidth r n) j).toNat) :
    let H := factor*logWidth r n
    let fs := W.seedStored position code siteID edgeID portID channelID groupID c
    (RoutingISA.CellPacket.Chunk.box slot H (Packet.Source.boxBody fs)).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H+body₀) (TallySidecar.words H ps₀) ∧
      (TallySidecar.words H ps₀).map TapeWord.value = TallySidecar.fields ps₀ := by
  intro H fs
  have sent := W.seedTape_delivered position code siteID edgeID portID channelID groupID c mem H slot received
  have hb := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have hs := sidecar_room H body₀ _ (W.seedPositions_length position code siteID edgeID portID c)
  have hlen : H + (Packet.Source.boxBody fs).length ≤ seedDescriptionWidth n r q depth H body₀ :=
    (Nat.add_le_add_left hb H).trans (Nat.le_add_right _ _)
  exact ⟨Packet.Source.box_stored _ slot H fs sent.1 hlen ((Nat.le_add_left _ _).trans hlen |>.trans_lt (lengthRoom.trans_lt (n_header hr hf))),
    sent.2,TallySidecar.words_values H _ (W.seedPositions_fit position code siteID edgeID portID c hr hg hf room bounded)⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCellsNative

/-! # The bounded field path sum of a prepared cell evaluator

The continuation starts in its real post-broadcast memory. Its clock excludes
the wide startup, broadcast, and the two selector instructions. The finite
dictionary counts every returning path of the code, including zero field weights.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0233 (Fork Fork.bit Fork.event forkSpelling)

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

/-- The field path sum on an arbitrary incoming RAM image, at its actual three
resource limits. Every field return is read from the fetched private opcode. -/
noncomputable def boundedWeight (c : Code) (s : Bank w) (mem : Memory w) (ticks burst clock : ℕ) : F :=
  letI := Fintype.ofFinite (Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) s mem ticks burst clock)
  ∑ z : Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) s mem ticks burst clock, weight pub lib ret fuel c s z.val.val.1

/-- An exact finite history dictionary reindexes the true bounded path sum when
every one of its histories fits all three charged cutoffs. -/
theorem boundedWeight_eq_history_sum {c : Code} {s : Bank w} {mem : Memory w} {ticks burst clock : ℕ}
    (paths : Finset (List (TeamRAM.Event w))) (falls : c.withoutAccept = true)
    (accept : ∀ bs es, TeamRAM.execute (c.program.fetch pub (TeamSiteEvents.macros lib fuel)) ⟨0,s⟩ mem bs = some es ↔
      es ∈ paths ∧ es.map TeamRAM.Event.choices = bs)
    (limits : ∀ es ∈ paths, Within ticks burst clock es) :
    boundedWeight pub lib ret fuel c s mem ticks burst clock = ∑ es ∈ paths, weight pub lib ret fuel c s es := by
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib fuel
  let Z := Evaluator.BoundedReturns c pub mac s mem ticks burst clock
  let := Fintype.ofFinite Z
  let events (z : Z) : ↥paths := ⟨z.val.val.1,((accept _ _).mp z.val.property.execute).1⟩
  have bij : Function.Bijective events := by
    constructor
    · intro x y e
      have eq := congrArg Subtype.val e
      obtain ⟨es,t,mt⟩ := x.val.property.eq_of_shared_events y.val.property (congrArg (· ++ []) eq)
      exact Subtype.ext (Subtype.ext (Prod.ext es (Prod.ext t mt)))
    · intro es
      obtain ⟨⟨t,mt,run⟩,_⟩ := (Code.execute_iff_runs falls).mp ((accept _ _).mpr ⟨es.property,rfl⟩)
      exact ⟨⟨⟨(es.val,t,mt),run⟩,limits _ es.property⟩,rfl⟩
  let E := Equiv.ofBijective events bij
  exact (E.sum_comp fun es => weight pub lib ret fuel c s es.val).trans (Finset.sum_coe_sort ..)

private theorem weight_one {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es z mz)
    (det : c.deterministic = true) (unsigned : c.unsigned = true) : weight pub lib ret fuel c s es = 1 :=
  pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
    (ordinary_of_deterministic run det) (fun e he => (run.unsigned_events unsigned e he).2)

private theorem weight_right {yes no : Code} {x y : Reg} {s mem es z mz}
    (h : s x ≠ s y) (run : Runs pub (TeamSiteEvents.macros lib fuel) no s mem es z mz) :
    weight pub lib ret fuel (.ifEq x y yes no) s (tick w::es) = weight pub lib ret fuel no s es := by
  let c := Code.ifEq x y yes no
  obtain ⟨xs,hx⟩ := spelling run
  have cond : Fork.bit s (Fork.eq x y) = false := by simp [Fork.bit,h]
  have branch := forkSpelling (Fork.eq x y) yes no (s := s) (by simpa only [cond, Bool.false_eq_true,ite_false] using hx)
  have marked := branch.linked c (label c) 0 c.slots (selfContains c)
  have body := hx.linked no (label no) 0 no.slots (selfContains no)
  have first (a : Code) : label a 0 = 0 := by ext; simp [label]
  rw [first] at marked body
  simp only [Fork.event] at marked
  have full : Runs pub (TeamSiteEvents.macros lib fuel) c s mem (tick w::es) z mz := Runs.ifEq (by simpa only [h,ite_false] using run)
  change FieldProcessor.pathProduct c.program _ _ _ _ _ _ = FieldProcessor.pathProduct no.program _ _ _ _ _ _
  rw [trace_value lib ret fuel (DiagonalResidueRAM.at_last full),trace_value lib ret fuel (DiagonalResidueRAM.at_last run),marked,body]
  simp [value,tick,TeamRAM.Sign.value]

private theorem selector_weight (f : BroadcastFrame) {c s mem es z mz} (stable : f.Stable (readings s))
    (positive : (mem f.dst).val ≠ 0)
    (body : Runs pub (TeamSiteEvents.macros lib fuel) c (Function.update s 10 (mem f.dst)) mem es z mz) :
    weight pub lib ret fuel (Evaluator.select c) s (Evaluator.dispatchEvents f mem es) =
      weight pub lib ret fuel c (Function.update s 10 (mem f.dst)) es := by
  let b := Function.update s 10 (mem f.dst)
  have guard : b 10 ≠ b 0 := by
    intro e
    have h := congrArg Fin.val e
    simp only [b,Function.update_self,Function.update_of_ne (by decide : (0 : Reg) ≠ 10)] at h
    exact positive (h.trans stable.1)
  have load := Runs.load pub (TeamSiteEvents.macros lib fuel) 10 9 s mem
  rw [show (s 9).val = f.dst from stable.2.2.2.2.2.2.2.2.2.1] at load
  have branch : Runs pub (TeamSiteEvents.macros lib fuel) (.ifEq 10 0 Evaluator.unit c) b mem (tick w::es) z mz :=
    Runs.ifEq (by simpa only [guard,ite_false] using body)
  exact (weight_seq pub lib ret fuel load branch).trans (by
    rw [weight_one pub lib ret fuel load rfl rfl,one_mul,weight_right pub lib ret fuel guard body])

/-- Bijection between the true field-weighted wide-boot paths and the bounded
body returns on the positive branch. It preserves the chronological tape after
the fixed prefix, and reads every field return at its relocated opcode. -/
theorem positive_weightedBodyEquiv (c : Code) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb} (startup : Runs pub (TeamSiteEvents.macros lib fuel) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros lib fuel) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) (falls : c.withoutAccept = true)
    (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup c) pub (TeamSiteEvents.macros lib fuel) s fields
    ∃ E : Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) (Function.update b 10 (mb f.dst)) mb
        (ticks-(pre.length+hs.length+2)) burst clock ≃ NativePath M ticks burst clock,
      ∀ x, (E x).val = Evaluator.dispatchPrefix f mb pre hs ++ x.val.val.1 ∧
        weight pub lib ret fuel (dispatchTable wideStartup c) s (E x).val =
          weight pub lib ret fuel c (Function.update b 10 (mb f.dst)) x.val.val.1 := by
  intro M
  obtain ⟨E,events⟩ := charged_positiveBodyEquiv fields f startup header stable positive falls ticks burst clock fit
  refine ⟨E,fun x => ⟨events x,?_⟩⟩
  have body := x.val.property
  have branch : Runs pub (TeamSiteEvents.macros lib fuel) (Evaluator.select c) b mb
      (Evaluator.dispatchEvents f mb x.val.val.1) x.val.val.2.1 x.val.val.2.2 :=
    (Evaluator.select_iff f c b mb stable).mpr ⟨_,rfl,by simpa only [positive,ite_false] using body⟩
  have path := events x
  rw [path]
  have rearrange : Evaluator.dispatchPrefix f mb pre hs ++ x.val.val.1 = pre ++ (hs ++ Evaluator.dispatchEvents f mb x.val.val.1) := by
    simp [Evaluator.dispatchPrefix,Evaluator.dispatchEvents,List.append_assoc]
  rw [rearrange,dispatchTable,weight_seq pub lib ret fuel startup (header.seq branch),weight_seq pub lib ret fuel header branch,
    weight_one pub lib ret fuel startup (by decide) (by decide),weight_one pub lib ret fuel header (by decide) (by decide),one_mul,one_mul]
  exact selector_weight pub lib ret fuel f stable positive body

/-- On the positive tag, the actual wide-boot table and its bounded continuation
have identical field sums. The remaining clock subtracts precisely the two
real prefix lengths and two dispatch instructions. -/
theorem positive_native_sum (c : Code) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb} (startup : Runs pub (TeamSiteEvents.macros lib fuel) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros lib fuel) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) (falls : c.withoutAccept = true)
    (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup c) pub (TeamSiteEvents.macros lib fuel) s fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    (∑ p : NativePath M ticks burst clock, weight pub lib ret fuel (dispatchTable wideStartup c) s p.val) =
      boundedWeight pub lib ret fuel c (Function.update b 10 (mb f.dst)) mb (ticks-(pre.length+hs.length+2)) burst clock := by
  intro M
  let := Fintype.ofFinite (NativePath M ticks burst clock)
  let := Fintype.ofFinite (Evaluator.BoundedReturns c pub (TeamSiteEvents.macros lib fuel) (Function.update b 10 (mb f.dst))
    mb (ticks-(pre.length+hs.length+2)) burst clock)
  obtain ⟨E,events⟩ := positive_weightedBodyEquiv pub lib ret fuel c fields f s startup header stable positive falls ticks burst clock fit
  unfold boundedWeight
  rw [← E.sum_comp (fun z => weight pub lib ret fuel (dispatchTable wideStartup c) s z.val)]
  apply Finset.sum_congr rfl
  intro x _
  exact (events x).2

namespace Cells

variable [Fintype F] (X : Inputs F)

/-- A prepared field-cell image evaluates its actual sparse validators and reports
in the bounded-return model on that memory. No initialized-header assumption is
needed for this continuation. -/
theorem bounded_prepared (s : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (h : Prepared X pub mem n) (time : X.validatorCost pub mem + X.scalarCost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (library F) (terminals F) (CompactMachine.nativeClock n) code s mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod := by
  obtain ⟨paths,accept,limits,val⟩ := prepared_value X pub s mem n h
  apply Eq.trans (boundedWeight_eq_history_sum pub _ _ _ paths (by decide) accept _) val
  intro es he
  have q := limits es he
  exact ⟨q.cost.trans time,fun e hh => (q.length e hh).trans words,fun e hh => (q.choices e hh).trans choices⟩

/-- The full bounded field sum of wide startup, positive-tag dispatch and the
prepared cell evaluator. Both scalar and signed opcodes execute in the physical
program after loading the broadcast word. -/
theorem wide_prepared (n : ℕ) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (s : Bank w) {pre post after hs b mb}
    (startup : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) wideStartup s
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0)
    (ticks burst clock : ℕ) (h : Prepared X pub mb n)
    (time : pre.length+hs.length+2 + (X.validatorCost pub mb+X.scalarCost) ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup code) pub
      (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) s fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    let d := CellDispatch.Frame.ofMemory pub mb
    (∑ p : NativePath M ticks burst clock,
      weight pub (library F) (terminals F) (CompactMachine.nativeClock n) (dispatchTable wideStartup code) s p.val) =
      ((((d.ownedRows mb 0 d.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod :=
  (positive_native_sum pub _ _ _ code fields f s startup header stable positive (by decide) _ _ _ (by omega)).trans
    (bounded_prepared pub X _ mb n _ _ _ h (by omega) words choices)

end Cells
end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalOwnedCellProduct

/-! # The true raw field weight as the product over the owned private cells

Once the checked shared and local packet payloads are fixed, each host cell
uses only its own flat private vector. Its incoming lanes read its own end
of each delivered crossing, together with its actual supplied public ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Packing Packing.Inherited Packing.CellAddresses BorderVNP.Cube
open Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D m teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin m)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)

private abbrev Route := Routed (b := L.bitWidth) (s := L.supply) owners

/-- The independently routed bits, which have the same values for every
choice of private inside wires and sparse work tapes. -/
def cubeInputs (q : Route L owners) :
    CubeTerm (Packet L.dimension L.alphabet L.blocks) (SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth))
      L.dimension L.bitWidth L.copies L.alternatives L.supply D :=
  let u := q.1
  let z := (payloadEquiv (D := D) (b := L.bitWidth) (s := L.supply) u).symm
    (lookup q.2)
  (z.1,z.2.1,⟨u,z.2.2⟩)

/-- Source and destination end values read by the true incidence serializer. -/
def routedEnds (q : Route L owners) (side : Bool) (bit : LiveBit N L.cell) : Bool :=
  let z := cubeInputs L owners q
  readEnd z.1 z.2.1 side (L.slot bit)

/-- A true raw assignment identifies its original sparse work words and
originally shared local wires without reconstructing any other cell. -/
theorem routed_read (q : Route L owners) (raw : S.FlatWork L) :
    S.routedRawEquiv L siteID owners (q,raw) =
      (S.workOfFlat L siteID raw,
        (Placement.insideOfRaw N L.cell S.edgeID S.site raw,cubeInputs L owners q)) := rfl

/-- The factor of one physical host cell at its flat vector and delivered ends. -/
noncomputable def rawCell (x : Ports bits) (q : Route L owners) (c : L.Cell)
    (g : Fin (externalBase N L.cell c S.workWidth) → Bool) : F :=
  let inner := privateWires N L.cell S.workWidth c g
  let incoming := Placement.endSupply N L.cell c S.edgeID S.portID x (routedEnds L owners q)
  let works := siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c g)
  ∏ v : {v : N.Site // L.cell v = c},
    ((S.site v.val).observe (Inherited.bits (works v)
      ((Placement.canonical N L.cell c S.edgeID S.portID v inner incoming) ∘ Fin.cast (S.incoming v.val)))).elim 0
        (fieldWeight S.values)

/-- Unused slot ends are checked exactly in the locations opened by the
selected packet layout. -/
def pinsPass (q : Route L owners) : Prop :=
  let z := cubeInputs L owners q
  ∀ a ∉ Set.range L.slot, readEnd z.1 z.2.1 false a = false ∧ readEnd z.1 z.2.1 true a = false

/-- At a fixed public packet and private routing choice, the full sparse
host factorizes into independent physical owned-cell operands and the cube scalars. -/
theorem pathValue_eq_cells (x : Ports bits) (q : Route L owners) (raw : S.FlatWork L) :
    let a := S.routedRawEquiv L siteID owners (q,raw)
    S.pathValue L x a.2 a.1 =
      (if pinsPass L owners q then ∏ c, S.rawCell L siteID owners x q c (raw c) else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (cubeInputs L owners q) := by
  intro a
  dsimp only [a]
  rw [S.routed_read L siteID owners q raw]
  unfold pathValue hostValue
  congr 1
  dsimp only
  unfold pinsPass
  split_ifs with ok
  · rw [← Fintype.prod_fiberwise L.cell (fun v => S.siteValue L x
      (Placement.insideOfRaw N L.cell S.edgeID S.site raw,cubeInputs L owners q) v (S.workOfFlat L siteID raw v))]
    apply Finset.prod_congr rfl
    intro c _
    unfold rawCell
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro v _
    have word := Placement.canonical_ends N L.cell c S.edgeID S.portID S.site x (routedEnds L owners q) raw v
    have work := S.workOfFlat_cell L siteID raw c v
    unfold siteValue input
    rw [work]
    exact congrArg (fun f => ((S.site v.val).observe (Inherited.bits
      (siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c (raw c)) v)
      (f ∘ Fin.cast (S.incoming v.val)))).elim 0 (fieldWeight S.values)) word.symm
  · rfl

/-- The cells' native private computations can sum independently once
their received payloads have been fixed. -/
theorem sum_flat_cells (x : Ports bits) (q : Route L owners) :
    (∑ raw : S.FlatWork L, let a := S.routedRawEquiv L siteID owners (q,raw)
      S.pathValue L x a.2 a.1) =
      (if pinsPass L owners q then ∏ c, ∑ g, S.rawCell L siteID owners x q c g else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (cubeInputs L owners q) := by
  simp_rw [S.pathValue_eq_cells L siteID owners x q]
  rw [← Finset.sum_mul]
  by_cases ok : pinsPass L owners q
  · simp only [ite_eq_left ok]
    rw [Fintype.prod_sum]
  · simp only [ite_eq_right ok,Finset.sum_const_zero]

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCellTraceSite

/-! # Actual typed scalar reports on local packed site banks

Append the bit-major scalar report after the site's guessed and supplied
words. Locality preserves its complete guard/observation result, including
the physical padded slabs and grouped ties in a born bottom box. Summing the
real typed checker tails against the native scalar product recovers the
original packed field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.PackedSite

open Crossing CellSparse FieldDirectory Packing.Inherited VPVNP RAMSerialization
open scoped Classical BigOperators
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_left bits_right)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0284 (lookupPrefix lookupSuffix reportBits_eq)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0237 (bitDigits)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0091 (prod_counted)

variable (s : Site) {F : Type*} [Fintype F]

/-- Exact bit-major report metadata on top of the original physical inherited site. -/
def directory (scalars digits : ℕ) : Directory :=
  {s.directory with reportedCounts := FiniteEvaluator.Reports.fields s.size scalars digits}

/-- Supplied old lanes followed by the actual scalar report bits. -/
def external {digits : ℕ} (x : Fin s.incoming → Bool) (c : Fin (Fintype.card F) → Fin digits → Bool) :=
  List.ofFn x ++ Copied.reportBits c

/-- The original packed site sees the same actual bank on all of its allocated addresses. -/
theorem observation {digits : ℕ} (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) :
    s.observe (lookup (List.ofFn g ++ external s x c)) = s.observe (bits g x) := by
  apply locality
  intro i hi
  by_cases left : i < s.work
  · exact (lookupPrefix g _ ⟨i,left⟩).trans (bits_left g x ⟨i,left⟩).symm
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt left)
    have hj : j < s.incoming := by change s.work+j < s.work+s.incoming at hi; omega
    rw [lookupSuffix]
    exact (lookupPrefix x _ ⟨j,hj⟩).trans (bits_right g x ⟨j,hj⟩).symm

/-- Each genuine report row reads its advertised scalar digit after the original entire bank. -/
theorem report_read {digits : ℕ} (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) (v : Fin (Fintype.card F)) (i : Fin digits) :
    lookup (List.ofFn g ++ external s x c) (s.size+(finProdFinEquiv (i,v)).val) = c v i := by
  rw [Site.size,Nat.add_assoc,lookupSuffix,external,lookupSuffix,reportBits_eq]
  simp only [lookup,List.head?_drop,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,v)).isLt,
    Fin.eta,Option.getD_some]
  exact congrArg (fun p : Fin digits × Fin (Fintype.card F) => c p.2 p.1) (finProdFinEquiv.symm_apply_apply (i,v))

private theorem word_digits (b : ℕ → Bool) (xs : List ℕ) : word b xs = FieldPowers.digits (xs.map b) := by
  induction xs with
  | nil => rfl
  | cons i is ih => cases e : b i <;> simp [word,FieldPowers.digits,e,ih]

/-- The fixed field alphabet contains every selected ID, and each little-endian
report word gives its true number of occurrences in this local observation. -/
def ValidReport {digits : ℕ} (obs : List (Bool × Option ℕ)) (c : Fin (Fintype.card F) → Fin digits → Bool) : Prop :=
  (∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F) ∧
    ∀ j : Fin (Fintype.card F), (obs.filterMap Prod.snd).count j.val = FieldPowers.digits (List.ofFn (c j))

private theorem counts {digits : ℕ} (obs : List (Bool × Option ℕ)) (g : Fin s.work → Bool)
    (x : Fin s.incoming → Bool) (c : Fin (Fintype.card F) → Fin digits → Bool) :
    countsValid (lookup (List.ofFn g ++ external s x c)) (directory s (Fintype.card F) digits).reportedCounts obs ↔
      ValidReport obs c := by
  let rows := FiniteEvaluator.Reports.fields s.size (Fintype.card F) digits
  have hlen : rows.length=Fintype.card F := by simp [rows,FiniteEvaluator.Reports.fields]
  have hd (j : Fin rows.length) :
      word (lookup (List.ofFn g ++ external s x c)) rows[j] = FieldPowers.digits (List.ofFn (c (Fin.cast hlen j))) := by
    have row : rows[j] = List.ofFn fun i : Fin digits => s.size+(finProdFinEquiv (i,Fin.cast hlen j)).val := by
      change (List.ofFn fun v : Fin (Fintype.card F) => List.ofFn fun i : Fin digits =>
        s.size+(finProdFinEquiv (i,v)).val)[j.val] = _
      rw [List.getElem_ofFn]
      rfl
    rw [row,word_digits,List.map_ofFn]
    congr 2
    funext i
    exact report_read s g x c (Fin.cast hlen j) i
  change countsValid _ rows obs ↔ _
  unfold countsValid ValidReport
  constructor
  · rintro ⟨range,mul⟩
    refine ⟨by simpa only [hlen] using range,fun j => ?_⟩
    exact (mul (Fin.cast hlen.symm j)).trans (hd (Fin.cast hlen.symm j))
  · rintro ⟨range,mul⟩
    refine ⟨by simpa only [hlen] using range,fun j => ?_⟩
    exact (mul (Fin.cast hlen j)).trans (hd j).symm

private theorem raw (scalars digits : ℕ) (b : ℕ → Bool) :
    (directory s scalars digits).weight b = (s.observe b).elim 0 (fun obs =>
      if countsValid b (directory s scalars digits).reportedCounts obs then
        if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0) := by
  have eq : (directory s scalars digits).observations b=s.directory.observations b := rfl
  unfold Directory.weight Site.observe
  rw [eq]
  by_cases pass : ∀ r ∈ s.rows, r.Valid s.boxes b
  · have hp : ∀ r ∈ (directory s scalars digits).records, r.Valid (directory s scalars digits).boxes b := pass
    cases o : s.directory.observations b <;> simp only [ite_eq_left pass,and_iff_right hp,Option.elim_none,Option.elim_some]
  · have hp : ¬(∀ r ∈ (directory s scalars digits).records, r.Valid (directory s scalars digits).boxes b) := pass
    cases o : s.directory.observations b <;> simp [pass,hp]

/-- The physical sparse directory returns its original site's sign precisely
on the correct scalar count report. A rejected packed site returns zero. -/
theorem entry {digits : ℕ} (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) :
    (directory s (Fintype.card F) digits).weight (lookup (List.ofFn g ++ external s x c)) =
      (s.observe (bits g x)).elim 0 (fun obs => if ValidReport obs c then
        if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0) := by
  rw [raw,observation s locality]
  cases h : s.observe (bits g x) <;> simp only [Option.elim_none,Option.elim_some,counts]

/-- There is one binary field report even when some original factors have
no scalar ID, or an ID representing the zero element. -/
theorem uniqueReport {digits : ℕ} (obs : List (Bool × Option ℕ))
    (range : ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : (obs.filterMap Prod.snd).length < 2^digits) :
    ∃! c : Fin (Fintype.card F) → Fin digits → Bool, ValidReport obs c := by
  let n (j : Fin (Fintype.card F)) : Fin (2^digits) :=
    ⟨(obs.filterMap Prod.snd).count j.val,(List.count_le_length ..).trans_lt fit⟩
  refine ⟨fun j => wordBits digits (n j),⟨range,fun j => by simp [bitDigits,n]⟩,?_⟩
  intro c hc
  funext j
  apply (wordBits digits).symm.injective
  apply Fin.ext
  simpa only [bitDigits,n,Equiv.symm_apply_apply] using (hc.2 j).symm

/-- On a fixed packed bank, summing the true residual checker paths and the
bit-major scalar scanner over report choices recovers the packed field output. -/
theorem residual_field {digits : ℕ} [Field F] (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (range : ∀ obs, s.observe (bits g x)=some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ obs, s.observe (bits g x)=some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ c : Fin (Fintype.card F) → Fin digits → Bool,
      ((∑ p ∈ Compact.assignmentTails (directory s (Fintype.card F) digits) [] (List.ofFn g) (external s x c),
        TeamTape.haltWeight true p.2 : ℤ) : F) *
        ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (c v))) =
      (s.observe (bits g x)).elim 0 (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) := by
  simp only [Compact.assignmentTails_sum,entry s locality]
  cases ho : s.observe (bits g x) with
  | none => simp
  | some obs =>
    simp only [Option.elim_some]
    obtain ⟨c,hc,uc⟩ := uniqueReport (F := F) obs (range obs ho) (fit obs ho)
    rw [Finset.sum_eq_single c]
    · rw [ite_eq_left hc,fieldWeight,prod_counted (Fintype.equivFin F).symm _ (range obs ho)]
      simp only [← hc.2]
      split <;> simp
    · intro b _ hb
      simp [ite_eq_right (fun h => hb (uc b h))]
    · simp

/-- The sum over all original private assignments equals the true inherited
site table on this supplied word. -/
theorem site_field {digits : ℕ} [Field F] (locality : s.Local) (x : Fin s.incoming → Bool)
    (range : ∀ (g : Fin s.work → Bool) obs, s.observe (bits g x)=some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ (g : Fin s.work → Bool) obs, s.observe (bits g x)=some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ g : Fin s.work → Bool, ∑ c : Fin (Fintype.card F) → Fin digits → Bool,
      ((∑ p ∈ Compact.assignmentTails (directory s (Fintype.card F) digits) [] (List.ofFn g) (external s x c),
        TeamTape.haltWeight true p.2 : ℤ) : F) *
        ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (c v))) =
      s.value (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) x :=
  Finset.sum_congr rfl fun g _ => residual_field s locality g x (range g) (fit g)

end FiniteDiagonal.CellTrace.PackedSite

end BorderVNP
end Computability
end OAI

end
