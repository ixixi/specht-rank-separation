module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0294
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0204
public import OAI.Computability.BorderVNP.PlaneProof.S0295
public import OAI.Computability.BorderVNP.PlaneProof.S0033

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalTileRuns

/-! # A bounded list of physical source intervals for one retained team tile

Each directed cable end is a positive affine range. The literal and pin lanes
form one free range, and the tail beyond the processor array is a zero range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical
variable {R r w link g : ℕ}

/-- Which source is used throughout one run in the original site word. -/
inductive Kind (R r w link g : ℕ)
  | zero
  | free
  | cable (side : Bool) (piece : Cables R r w link g)

/-- The genuine fine physical slot read at within-run offset `i`. Free slots use the old tile lane unchanged. -/
def Reads (u : Fin (R+1)) (tile : ℕ) (kind : Kind R r w link g) (i : ℕ) (k : Fin g) : Prop :=
  match kind with
  | .zero => lookup (r := r) (w := w) (link := link) u tile k = none
  | .free => ∃ f : FreePort R r w, lookup (link := link) u tile k = some (.inl f)
  | .cable side piece => ∃ j : Fin (cableWidth piece), j.val = i ∧
      lookup u tile k = some (.inr (side,⟨piece,j⟩))

/-- One affine or zero-clamped interval on a particular tile of the old input. -/
structure Run (R r w link g : ℕ) (u : Fin (R+1)) (tile : ℕ) where
  /-- First lane in the original grouped tile. -/
  first : ℕ
  /-- Number of consecutive original input lanes. -/
  width : ℕ
  /-- Physical source of this consecutive range. -/
  kind : Kind R r w link g
  /-- The exclusive end of the interval fits the original tile. -/
  fit : first+width ≤ g
  /-- Exact fine slot at every lane of the interval. -/
  read : ∀ i < width, ∀ k : Fin g, k.val = first+i → Reads u tile kind i k

local notation "stride" => 2*w+R*link
variable (u : Fin (R+1)) (tile : ℕ)

private theorem cable_block (hg : 0 < g) (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c))
    (hc : fieldBlock w stride link g c s = (u,tile)) :
    fieldTeam c.1.1 s = u ∧ tile*g ≤ cableStart s c+j.val ∧ cableStart s c+j.val < tile*g+g := by
  rw [fieldBlock_bit w stride link g c s j] at hc
  obtain ⟨ht,hb⟩ := Prod.mk.inj hc
  obtain ⟨hl,hr⟩ := (Nat.div_eq_iff hg).mp hb
  have he := pieceOffset_eq_start_add _ _ hg c j
  rw [he] at hl hr
  dsimp only [cableStart]
  exact ⟨ht,by omega,by omega⟩

private noncomputable def cableRun (hg : 0 < g) (s : Bool) (c : Cables R r w link g)
    (hc : fieldBlock w stride link g c s = (u,tile)) : Run R r w link g u tile := by
  have pos : 0 < cableWidth c := pieceWidth_pos _ _ c
  let last : Fin (cableWidth c) := ⟨cableWidth c-1,by omega⟩
  have team := (cable_block u tile hg s c ⟨0,pos⟩ hc).1
  have first := (cable_block u tile hg s c ⟨0,pos⟩ hc).2.1
  have endFit := (cable_block u tile hg s c last hc).2.2
  simp only [Nat.add_zero] at first
  change cableStart s c+(cableWidth c-1) < tile*g+g at endFit
  refine ⟨cableStart s c-tile*g,cableWidth c,.cable s c,by omega,?_⟩
  intro i hi k hk
  refine ⟨⟨i,hi⟩,rfl,(lookup_some ..).mpr ⟨(cable_team s c _).trans team,?_⟩⟩
  rw [cable_ordinal hg]
  dsimp only
  omega

private noncomputable def freeSet : Finset (Fin g) :=
  Finset.univ.filter (fun j => ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f))

private theorem free_mem (j : Fin g) :
    j ∈ freeSet (r := r) (w := w) (link := link) u tile ↔
      ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f) := by simp [freeSet]

private noncomputable def freeRun (small : g ≤ link) : Run R r w link g u tile := by
  let S := freeSet (r := r) (w := w) (link := link) (g := g) u tile
  by_cases pos : S.Nonempty
  · let lo := S.min' pos
    let hi := S.max' pos
    have sorted : lo.val ≤ hi.val := S.min'_le_max' pos
    have bound := hi.isLt
    refine ⟨lo.val,hi.val+1-lo.val,.free,by omega,?_⟩
    intro i fit k eqn
    obtain ⟨a,ha⟩ := (free_mem u tile lo).mp (S.min'_mem pos)
    obtain ⟨b,hb⟩ := (free_mem u tile hi).mp (S.max'_mem pos)
    exact free_between small u tile (show lo.val ≤ k.val by omega) (show k.val ≤ hi.val by omega) a b ha hb
  · exact ⟨0,0,.free,by omega,fun i hi => (Nat.not_lt_zero i hi).elim⟩

private theorem freeRun_covers (small : g ≤ link) (k : Fin g) (f : FreePort R r w)
    (h : lookup (link := link) u tile k = some (.inl f)) :
    let q := freeRun (r := r) (w := w) u tile small
    ∃ i < q.width, k.val = q.first+i := by
  let S := freeSet (r := r) (w := w) (link := link) (g := g) u tile
  have hm : k ∈ S := (free_mem u tile _).mpr ⟨f,h⟩
  have pos : S.Nonempty := ⟨k,hm⟩
  have lo : (S.min' pos).val ≤ k.val := S.min'_le k hm
  have hi : k.val ≤ (S.max' pos).val := S.le_max' k hm
  dsimp only [S] at pos lo hi
  simp only [freeRun,dite_eq_left pos]
  exact ⟨k.val-(S.min' pos).val,by dsimp only [S]; omega,by dsimp only [S]; omega⟩

private def zeroRun : Run R r w link g u tile := by
  let a := min g (r*stride-tile*g)
  have fit : a ≤ g := min_le_left ..
  refine ⟨a,g-a,.zero,by omega,?_⟩
  intro i hi k hk
  apply (lookup_none ..).mpr
  dsimp only [a] at *
  omega

private def ends := Finset.univ.filter fun x : Bool × Cables R r w link g => fieldBlock w stride link g x.2 x.1 = (u,tile)

/-- At most six intervals cover the whole initial tile, including a partially occupied last block. -/
noncomputable def runs (hg : 0 < g) (small : g ≤ link) : List (Run R r w link g u tile) :=
  let S := ends (r := r) (w := w) (link := link) (g := g) u tile
  zeroRun u tile :: freeRun u tile small :: S.attach.toList.map fun x =>
    cableRun u tile hg x.val.1 x.val.2 (by simpa only [S,ends,Finset.mem_filter,Finset.mem_univ,true_and] using x.property)

/-- At most four of the tile's six physical intervals are cable ends. -/
theorem runs_length (hg : 0 < g) (small : g ≤ link) :
    (runs (r := r) (w := w) u tile hg small).length ≤ 6 := by
  have bound := physical_ends_per_block (r := r) w stride link g (by omega) hg small u tile
  simp only [runs,List.length_cons,List.length_map,Finset.length_toList,Finset.card_attach]
  exact Nat.add_le_add_right (Nat.add_le_add_right bound 1) 1

/-- Every old tile lane belongs to a listed interval whose recorded source is its actual sewn input. -/
theorem runs_cover (hg : 0 < g) (small : g ≤ link) (k : Fin g) :
    ∃ q ∈ runs (r := r) (w := w) u tile hg small, ∃ i < q.width, k.val = q.first+i := by
  cases H : lookup (r := r) (w := w) (link := link) u tile k with
  | none =>
    have hn := (lookup_none ..).mp H
    refine ⟨zeroRun u tile,by simp [runs],k.val-(zeroRun (r := r) (w := w) (link := link) (g := g) u tile).first,?_,?_⟩
    all_goals dsimp only [zeroRun]; have := k.isLt; omega
  | some x =>
    rcases x with f | ⟨s,c,j⟩
    · exact ⟨freeRun u tile small,by simp [runs],freeRun_covers u tile small k f H⟩
    have hc := lookup_fieldBlock u tile k s c j H
    have member : (s,c) ∈ ends (r := r) (w := w) (link := link) (g := g) u tile := by simp [ends,hc]
    let x : ↥(ends (r := r) (w := w) (link := link) (g := g) u tile) := ⟨(s,c),member⟩
    refine ⟨cableRun u tile hg s c hc,?_,j.val,j.isLt,?_⟩
    · apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨x,by simp,rfl⟩
    · obtain ⟨_,hj⟩ := (lookup_some ..).mp H
      rw [cable_ordinal hg] at hj
      have first := (cable_block u tile hg s c ⟨0,pieceWidth_pos _ _ c⟩ hc).2.1
      change k.val = (cableStart s c-tile*g)+j.val
      simp only [Nat.add_zero] at first
      omega

/-- Each source kind occurs once, including the individual directed cable ends. -/
theorem runs_nodup_kind (hg : 0 < g) (small : g ≤ link) :
    ((runs (r := r) (w := w) u tile hg small).map Run.kind).Nodup := by
  let S := ends (r := r) (w := w) (link := link) (g := g) u tile
  let mark (x : ↥S) := Kind.cable (R := R) (r := r) (w := w) (link := link) (g := g) x.val.1 x.val.2
  have free : (freeRun (r := r) (w := w) u tile small).kind = .free := by
    by_cases h : (freeSet (r := r) (w := w) (link := link) (g := g) u tile).Nonempty <;> simp [freeRun,h]
  have eq : (runs (r := r) (w := w) u tile hg small).map Run.kind = .zero :: .free :: S.attach.toList.map mark := by
    simp only [runs,List.map_cons,List.map_map,free]
    rfl
  rw [eq,List.nodup_cons,List.nodup_cons]
  have inject : Function.Injective mark := by
    intro a b he
    obtain ⟨hs,hc⟩ := Kind.cable.inj he
    exact Subtype.ext (Prod.ext hs hc)
  refine ⟨?_,?_,S.attach.nodup_toList.map inject⟩ <;> simp [mark]


end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentProjection

/-! # Site projections of the sorted exterior sewing stream

The chronological merge never crosses an owner boundary. For a stream sorted
by site, retaining one site's merged intervals gives exactly the local merge
of its input intervals, including the case of an absent owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

/-- The intervals belonging to one owner, in their original order. -/
def siteRuns (v : ℕ) (L : List Parsed) : List Interval :=
  L.filterMap (fun x => if x.site = v then some x.run else none)

private theorem siteRuns_cons (v : ℕ) (a : Parsed) (L : List Parsed) :
    siteRuns v (a::L) = if a.site = v then a.run :: siteRuns v L else siteRuns v L := by
  by_cases h : a.site = v <;> simp [siteRuns,h]

private theorem siteRuns_empty (v : ℕ) (L : List Parsed) (absent : ∀ a ∈ L, a.site ≠ v) :
    siteRuns v L = [] := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [siteRuns_cons,ite_eq_right (absent a List.mem_cons_self)]
    exact ih fun b hb => absent b (List.mem_cons_of_mem a hb)

private theorem prepend_sites (a : Parsed) (L : List Parsed) :
    List.Sublist ((prepend a L).map Parsed.site) (a.site :: L.map Parsed.site) := by
  cases L with
  | nil => simp [prepend]
  | cons b L =>
    by_cases h : a.compatible b
    · simp only [prepend,ite_eq_left h,List.map_cons,Parsed.join]
      exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))
    · simp [prepend,h]

private theorem coalesce_sites (L : List Parsed) :
    List.Sublist ((coalesce L).map Parsed.site) (L.map Parsed.site) := by
  induction L with
  | nil => exact List.Sublist.refl _
  | cons a L ih => exact (prepend_sites a (coalesce L)).trans (ih.cons_cons a.site)

private theorem project_prepend (v : ℕ) (a : Parsed) (L : List Parsed)
    (sorted : (a::L).Pairwise (fun x y => x.site ≤ y.site)) :
    siteRuns v (prepend a L) =
      if a.site = v then prependRun a.run (siteRuns v L) else siteRuns v L := by
  cases L with
  | nil =>
    by_cases ha : a.site = v <;> simp [siteRuns,prepend,prependRun,ha]
  | cons b L =>
    by_cases ha : a.site = v
    · by_cases hb : b.site = v
      · by_cases h : a.run.oldStart+a.run.width = b.run.oldStart ∧ a.run.source.map (·+a.run.width) = b.run.source
        · have hc : a.compatible b := ⟨ha.trans hb.symm,h⟩
          simp [prepend,hc,siteRuns_cons,Parsed.join,ha,hb,prependRun,h]
        · have hc : ¬ a.compatible b := fun hab => h hab.2
          simp [prepend,hc,siteRuns_cons,ha,hb,prependRun,h]
      · have ab : a.site ≠ b.site := fun eq => hb (eq.symm.trans ha)
        have hc : ¬ a.compatible b := fun h => ab h.1
        have lt : v < b.site := lt_of_le_of_ne (ha ▸ (List.pairwise_cons.mp sorted).1 b List.mem_cons_self) (Ne.symm hb)
        have absent : siteRuns v (b::L) = [] := by
          apply siteRuns_empty
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact (lt.trans_le ((List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 x hx)).ne'
        rw [prepend,ite_eq_right hc,siteRuns_cons,ite_eq_left ha,absent,ite_eq_left ha,prependRun]
    · by_cases hc : a.compatible b
      · have hb : b.site ≠ v := fun eq => ha (hc.1.trans eq)
        simp [prepend,hc,siteRuns_cons,Parsed.join,ha,hb]
      · simp [prepend,hc,siteRuns_cons,ha]

/-- Projecting the coalesced owner-sorted stream gives the independently
coalesced interval list of each owner. -/
theorem project_coalesce (v : ℕ) (L : List Parsed)
    (sorted : L.Pairwise (fun a b => a.site ≤ b.site)) :
    siteRuns v (coalesce L) = localRuns (siteRuns v L) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hs : (a :: coalesce L).Pairwise (fun x y => x.site ≤ y.site) := by
      apply (List.pairwise_map (R := (· ≤ ·))).mp
      exact (List.pairwise_map.mpr sorted).sublist ((coalesce_sites L).cons_cons a.site)
    change siteRuns v (prepend a (coalesce L)) = _
    rw [project_prepend v a _ hs,ih (List.pairwise_cons.mp sorted).2,siteRuns_cons]
    by_cases ha : a.site = v <;> simp [ha,localRuns]

/-- Restricting the physical sparse merge to one site returns the exact canonical
zero and equality rows for its actual partial lane map, in increasing endpoint order. -/
theorem coalesce_intervals {old next : ℕ} (v : ℕ) (L : List Parsed) (read : Fin old → Option (Fin next))
    (sorted : L.Pairwise (fun a b => a.site ≤ b.site)) (tiles : Partition old 0 (siteRuns v L))
    (positive : ∀ p ∈ siteRuns v L, 0 < p.width) (good : ∀ p ∈ siteRuns v L, Good read p) :
    siteRuns v (coalesce L) = intervals read :=
  (project_coalesce v L sorted).trans (localRuns_eq read _ tiles positive good)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentPairTest

/-! # Compatibility test for two physical exterior fragments

The adder may wrap on an inactive slot. Its result is tested as an address
only when the left slot is live and, for source addresses, actually sourced.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.PairGate

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord_eval)

variable {w : ℕ}

private theorem loaded_bit (x : Raw w → Bool) (i : Mid w) :
    (loaded w).eval x i = (loadBit i).eval x := by
  rw [loaded, Frame.step_eval]
  exact congrArg ((loadBit i).eval) (funext (Frame.initial_eval id x))

private theorem flag_value (x : Raw w → Bool) (b t : Bool) :
    (flag b t).eval ((loaded w).eval x) = x (b,.inl t) :=
  loaded_bit x (.inl (b,.inl t))

private theorem raw_value (x : Raw w → Bool) (b : Bool) (k : Fin 4) :
    wordValue ((loaded w).eval x) (rawWord b k) = word (fun j => x (b,j)) k := by
  apply congrArg value
  exact funext fun j => loaded_bit x (.inl (b,.inr (k,j)))

/-- A representable staged sum decodes to the full sum of its two original fields. -/
theorem sum_value (x : Raw w → Bool) (k : Fin 3)
    (h : word (fun j => x (false,j)) k.succ + word (fun j => x (decide (k=1),j)) 2 < 2^w) :
    wordValue ((loaded w).eval x) (sumWord k) =
      word (fun j => x (false,j)) k.succ + word (fun j => x (decide (k=1),j)) 2 := by
  calc
    _ = wordValue x (addWord (inputWord false k.succ) (inputWord (decide (k=1)) 2)) := by
      apply congrArg value
      exact funext fun j => loaded_bit x (.inr (k,j))
    _ = _ := addWord_value x _ _ h

private theorem sameSource_iff (x : Raw w → Bool)
    (fit : (parseRow (fun j => x (false,j))).Fits w) :
    sameSource.eval ((loaded w).eval x) = true ↔
      (parseRow (fun j => x (false,j))).run.source.map
        (· + (parseRow (fun j => x (false,j))).run.width) =
      (parseRow (fun j => x (true,j))).run.source := by
  simp only [sameSource, StatementCircuit.Expr.eval, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', flag_value, eqWord_eval, raw_value, parseRow]
  by_cases hl : x (false,.inl true) = true
  · by_cases hr : x (true,.inl true) = true
    · have hs := fit.2 (word (fun j => x (false,j)) 3) (by simp [parseRow,hl])
      simp [hl,hr,sum_value x 2 hs]
    · simp [hl,hr]
  · by_cases hr : x (true,.inl true) = true <;> simp [hl,hr,Bool.eq_false_iff]

/-- The physical Boolean test recognizes exactly two live compatible fragments. -/
theorem merge_iff (x : Raw w → Bool)
    (fits : ∀ b : Bool, ∀ a ∈ read (fun j => x (b,j)), a.Fits w) :
    merge.eval ((loaded w).eval x) = true ↔
      x (false,.inl false) = true ∧ x (true,.inl false) = true ∧
      (parseRow (fun j => x (false,j))).compatible (parseRow (fun j => x (true,j))) := by
  simp only [merge, StatementCircuit.Expr.eval, Bool.and_eq_true, flag_value, eqWord_eval,
    raw_value]
  by_cases hl : x (false,.inl false) = true
  · have hf := fits false (parseRow (fun j => x (false,j))) (by simp [read,hl])
    rw [sum_value x 0 hf.1, sameSource_iff x hf]
    rfl
  · simp [hl]

end Packing.SewnField.Fragment.PairGate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentPairSize

/-! # Size of a two-fragment coalescing frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord_size)

namespace PairGate

private theorem load_size {w : ℕ} (p : Mid w) :
    (loadBit p).size ≤ 16*w+22 := by
  rcases p with p | ⟨k,j⟩
  · change 1 ≤ _; omega
  · exact sumWord_size_le false (inputWord false k.succ) (inputWord (decide (k = 1)) 2) 1
      (fun _ => le_rfl) (fun _ => le_rfl) j

private theorem merge_size (w : ℕ) : (merge (w := w)).size ≤ 90*w+25 := by
  have site := eqWord_size (rawWord (w := w) false 0) (rawWord true 0) (fun _ => le_rfl) (fun _ => le_rfl)
  have old := eqWord_size (sumWord (w := w) 0) (rawWord true 1) (fun _ => le_rfl) (fun _ => le_rfl)
  have source := eqWord_size (sumWord (w := w) 2) (rawWord true 3) (fun _ => le_rfl) (fun _ => le_rfl)
  simp only [merge,sameSource,flag,StatementCircuit.Expr.size]
  omega

private theorem output_size {w : ℕ} (p : Raw w) : (outputBit p).size ≤ 180*w+56 := by
  have hm := merge_size w
  rcases p with ⟨b,t | ⟨k,j⟩⟩
  · cases b <;> cases t <;> simp only [outputBit,flag,StatementCircuit.Expr.size] <;> omega
  · cases b
    · by_cases hk : k = 2 <;> simp [outputBit,hk,mux,rawWord,sumWord,StatementCircuit.Expr.size]
      omega
    · change 1 ≤ _; omega

end PairGate

/-- Gate count of both batches, including all the address adders and every output bit. -/
theorem pair_size_quadratic (w : ℕ) : (pair w).size ≤ 2000*(w+1)^2 := by
  open PairGate in
  have h := Frame.step_size_le (Frame.initial (id : Raw w → _)) loadBit _ load_size
  open PairGate in
  have hout := Frame.step_size_le (loaded w) outputBit _ output_size
  simp only [PairGate.Mid,PairGate.Raw,Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Frame.initial_size,zero_add] at h hout
  change (PairGate.loaded w).size ≤ _ at h
  change (pair w).size ≤ _ at hout
  exact hout.trans ((Nat.add_le_add_right h _).trans (by nlinarith))

/-- The per-pair bound used for the sparse multi-row folding network. -/
theorem pair_size (w : ℕ) : (pair w).size ≤ 20000*(w+1)^3 := by
  exact (pair_size_quadratic w).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (Nat.succ_pos w) (by decide)))

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentScanImage

/-! # Exact chronological image of the sparse physical coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0294 (input advance_bit)

variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))

private theorem list_mem (x : Pin n w → Bool) (i : Fin n) {a : Parsed}
    (ha : a ∈ read (fun j => x (i,j))) : a ∈ list x := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,ha⟩

private theorem no_rows (x : Pin (n+1) w → Bool) (hc : Compact x) (h : active x 0 = false) : list x = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro i _
  have dead : active x i = false := by
    by_contra! live
    exact Bool.noConfusion (h.symm.trans (hc 0 i (Fin.zero_le _) (Bool.eq_true_of_not_eq_false live)))
  simp only [dead,Bool.false_eq_true,ite_false]

private theorem tail_compact (x : Pin (n+1) w → Bool) (hc : Compact x) : Compact (tail x) :=
  fun i j h => hc i.succ j.succ (Fin.succ_le_succ_iff.mpr h)

private theorem absorb_front (a b : Option Parsed) : (absorb a b).1.isSome = a.isSome := by
  cases a <;> cases b <;> simp [absorb,apply_ite Prod.fst,apply_ite Option.isSome]

private theorem absorb_list (a b : Option Parsed) (rest : List Parsed) (empty : b=none → rest=[]) :
    (absorb a b).1.toList ++ ((absorb a b).2.toList ++ rest) =
      a.elim (b.toList ++ rest) (fun r => prepend r (b.toList ++ rest)) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rw [empty rfl]; rfl
    | some b => by_cases h : a.compatible b <;> simp [absorb,prepend,h]

private theorem read_flag (x : Column w → Bool) : (read x).isSome = x (.inl false) := by
  cases h : x (.inl false) <;> simp [read,h]

private theorem identity_eval (x : Pin n w → Bool) : (Frame.initial (id : Pin n w → _)).eval x = x :=
  funext (Frame.initial_eval _ _)

/-- Every enabled output is one maximal run, in the old-lane order of the sorted
positive source, and the first source position is retained whenever it is live. -/
theorem scan_state (hp : PairSpec p) (n : ℕ) (x : Pin n w → Bool) (hc : Compact x)
    (fit : ∀ a ∈ list x, a.Fits w) :
    list ((scan p n).eval x) = coalesce (list x) ∧
      ∀ i : Fin n, i.val = 0 → active ((scan p n).eval x) i = active x i := by
  induction n with
  | zero => exact ⟨rfl,fun i => i.elim0⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [scan,identity_eval]
      refine ⟨?_,fun _ _ => rfl⟩
      rw [list_cons]
      change _ ++ [] = coalesce (_ ++ [])
      cases read (fun j => x (0,j)) <;> rfl
    | succ n =>
      let xx := tail x
      let y := (scan p (n+1)).eval xx
      let z := (scan p (n+2)).eval x
      let u := input x y
      let a := read (fun j => x (0,j))
      let b := read (fun j => y (0,j))
      have priorImage := ih xx (tail_compact x hc) (fun r hr => fit r (list_cons x ▸ List.mem_append_right _ hr))
      have raw : (∀ k : Bool, ∀ t ∈ read (fun j => u (k,j)), t.Fits w) := by
        rintro (_|_) t h
        · exact fit t (list_mem x 0 h)
        · exact coalesce_fits (fun r hr => fit r (list_cons x ▸ List.mem_append_right _ hr)) t
            (priorImage.1 ▸ list_mem y 0 h)
      have update := hp u raw
      have same := advance_bit p (scan p (n+1)) x
      have left : (fun j => z (0,j)) = (fun j => p.eval u (false,j)) :=
        funext (same 0)
      have right : (fun j => z ((0 : Fin (n+1)).succ,j)) = (fun j => p.eval u (true,j)) :=
        funext (same (0 : Fin (n+1)).succ)
      have later : tail (tail z) = tail y := by
        funext q
        exact same q.1.succ.succ q.2
      have pairEq : (read (fun j => z (0,j)),read (fun j => (tail z) (0,j))) = absorb a b := by
        change (read (fun j => z (0,j)),read (fun j => z ((0 : Fin (n+1)).succ,j))) = _
        rw [left,right]
        exact update
      have lh : read (fun j => z (0,j)) = (absorb a b).1 := congrArg Prod.fst pairEq
      have rh : read (fun j => (tail z) (0,j)) = (absorb a b).2 := congrArg Prod.snd pairEq
      have head : active z 0 = active x 0 := by
        simpa only [a,read_flag,active] using (congrArg Option.isSome (congrArg Prod.fst pairEq)).trans (absorb_front a b)
      have vacant (h : b=none) : list (tail y) = [] := by
        have first : active xx 0 = false := by
          have val := congrArg Option.isSome h
          rw [←priorImage.2 0 rfl]
          exact (read_flag (fun j => y (0,j))).symm.trans val
        have noneLeft := no_rows xx (tail_compact x hc) first
        have nil : list y = [] := priorImage.1.trans ((congrArg coalesce noneLeft).trans rfl)
        rw [list_cons] at nil
        exact (List.append_eq_nil_iff.mp nil).2
      refine ⟨?_,?_⟩
      · change list z = _
        rw [list_cons z,list_cons (tail z),later,lh,rh,
          absorb_list a b (list (tail y)) vacant]
        rw [show b.toList ++ list (tail y) = list y from (list_cons y).symm,show list y = coalesce (list xx) from priorImage.1,list_cons x]
        cases aeq : read (fun j => x (0,j)) <;> simp [a,aeq,xx,coalesce]
      · intro i hi
        have eqn : i = 0 := Fin.ext hi
        exact eqn ▸ head

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTileColumnReads

/-! # Both physical endpoints of a sewn cable in the virtual singleton-site address scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews ParseBatchSort VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0292 (virtual_rep)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0150 (capacity)

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) {x : σ → Bool}
variable (h : EndpointData N F siteID edgeID portID x) (fit : ∀ v, incoming N v < 2^w)

include h fit in
/-- The source column of the endpoint-only frame gives the exact site-local wire start. -/
theorem source_from_endpoints (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (Layer.edgeEnd (edgeID e) true),j)) =
      wireStart N edgeID portID (N.src e) ⟨e,Or.inl rfl⟩ := by
  change value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) = _
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) e).trans (wire_relabel N siteID edgeID portID _ _)

include h fit in
/-- The destination column also reads the shared input on a self-loop. -/
theorem dest_from_endpoints (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (Layer.edgeEnd (edgeID e) false),j)) =
      wireStart N edgeID portID (N.dst e) ⟨e,Or.inr rfl⟩ := by
  change value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) = _
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) e).trans (wire_relabel N siteID edgeID portID _ _)

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnWireFragments

/-! # Public gates for the retained wire intervals of exterior sewing

Every old cable has two potential sparse rows. A live, positive-width cable
contributes at each incident site, with a single source row for a self-loop.
The two singleton scans supply its local start before and after sewing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing PackedHistogram CellAddressCircuit CellAddressViews Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord eqWord_eval eqWord_size)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (zero_value)
open scoped Classical

/-- Stable raw slot of an old row and its endpoint selector. The true selector denotes the source. -/
def ordinal {m : ℕ} : (Fin m × Bool) ≃ Fin (2*m) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm m 2))

variable {s m n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (before : Fields s m n C w k w σ) (after : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)

private abbrev Pins (τ : Type) (s m n M N w : ℕ) :=
  τ ⊕ ((View s m n s × Fin w) ⊕ (View s M N s × Fin w))

private noncomputable def starts : Frame τ (Pins τ s m n M N w) :=
  (parallelFrame ((Views.frame before).subst (Frame.initial old)) (Views.frame after)).withInput

private def ptr (i : Fin m) (src : Bool) (j : Fin w) : Expr (Pins τ s m n M N w) :=
  .input (.inl (old (before.ptr (Layer.edgeEnd i src) j)))

private def width (i : Fin m) (j : Fin w) : Expr (Pins τ s m n M N w) :=
  .input (.inl (old (before.edgeWidth i j)))

private def live (i : Fin m) (src : Bool) : Expr (Pins τ s m n M N w) :=
  let nonzero := .not (eqWord (width before old i) (fun _ => .const false))
  let keep := if src then .const true else .not (eqWord (ptr before old i true) (ptr before old i false))
  .and (.input (.inl (old (present i)))) (.and nonzero keep)

private def select (i : Fin m) (src : Bool) : Fragment.Column w → Expr (Pins τ s m n M N w)
  | .inl false => live before old present i src
  | .inl true => .const true
  | .inr (field,j) =>
    match field.val with
    | 0 => ptr before old i src j
    | 1 => .input (.inr (.inl (.inl (Layer.edgeEnd i src),j)))
    | 2 => width before old i j
    | _ => .input (.inr (.inr (.inl (Layer.edgeEnd (retained i) src),j)))

/-- Executable four-word rows on the actual old and sewn cable tables. -/
noncomputable def frame : Frame τ (Fragment.Pin (2*m) w) :=
  (starts before after old).step fun z => select before old present retained (ordinal.symm z.1).1 (ordinal.symm z.1).2 z.2

private theorem raw {x : τ → Bool} (z : τ) : (starts before after old).eval x (.inl z) = x z :=
  Frame.withInput_eval_inl ..

/-- The flags test actual occupancy, positive width and distinct endpoint pointers. -/
theorem frame_active (x : τ → Bool) (i : Fin m) (src : Bool) :
    Fragment.active ((frame before after old present retained).eval x) (ordinal (i,src)) = true ↔
    x (old (present i)) = true ∧ 0 < value (x ∘ old ∘ before.edgeWidth i) ∧
    (src=true ∨ value (x ∘ old ∘ before.ptr (Layer.edgeEnd i true)) ≠ value (x ∘ old ∘ before.ptr (Layer.edgeEnd i false))) := by
  let z := (starts before after old).eval x
  have ptrEq : (eqWord (ptr (M := M) (N := N) before old i true) (ptr before old i false)).eval z = true ↔
      value (x ∘ old ∘ before.ptr (Layer.edgeEnd i true)) = value (x ∘ old ∘ before.ptr (Layer.edgeEnd i false)) := by
    rw [eqWord_eval]
    simp only [wordValue,ptr,StatementCircuit.Expr.eval,z,raw,Function.comp_def]
  have zeroEq : (eqWord (width (M := M) (N := N) before old i) (fun _ => .const false)).eval z = true ↔
      value (x ∘ old ∘ before.edgeWidth i) = 0 := by
    rw [eqWord_eval]
    simp only [wordValue,width,StatementCircuit.Expr.eval,z,raw,Function.comp_def,zero_value]
  cases src <;> simp [Fragment.active,frame,select,live,StatementCircuit.Expr.eval,raw,z,←Bool.not_eq_true,ptrEq,zeroEq,Nat.pos_iff_ne_zero]

/-- The four decoded scalar fields use the raw owner pointer, the old and new
singleton incidence starts, and the live old word width. -/
theorem frame_parse (x : τ → Bool) (i : Fin m) (src : Bool) :
    Fragment.parse ((frame before after old present retained).eval x) (ordinal (i,src)) =
      ⟨value (x ∘ old ∘ before.ptr (Layer.edgeEnd i src)),
        ⟨value (fun j => (Views.frame before).eval (x ∘ old) (.inl (Layer.edgeEnd i src),j)),
         value (x ∘ old ∘ before.edgeWidth i),
         some (value (fun j => (Views.frame after).eval x (.inl (Layer.edgeEnd (retained i) src),j)))⟩⟩ := by
  have projection : (Frame.initial old).eval x = x ∘ old := funext (Frame.initial_eval old x)
  simp [Fragment.parse,Fragment.parseRow,Fragment.word,frame,select,ptr,width,starts,StatementCircuit.Expr.eval,projection,Function.comp_def]

/-- The only additional gates after the two scans are the word comparisons and sparse output pins. -/
theorem frame_size :
    (frame before after old present retained).size ≤ (Views.frame before).size+(Views.frame after).size+
      (2*m)*(2+4*w)*(60*w+20) := by
  have cmp {u v : Fin w → Expr (Pins τ s m n M N w)} (hu : ∀ j, (u j).size ≤ 1) (hv : ∀ j, (v j).size ≤ 1) :=
    eqWord_size u v hu hv
  have bound (i : Fin m) (b : Bool) : (live (M := M) (N := N) before old present i b).size ≤ 60*w+20 := by
    have p := cmp (u := ptr before old i true) (v := ptr before old i false) (fun _ => le_rfl) (fun _ => le_rfl)
    have z := cmp (u := width before old i) (v := fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    cases b <;> simp only [live,Bool.false_eq_true,ite_false,ite_true,StatementCircuit.Expr.size] <;> omega
  have all (z : Fragment.Pin (2*m) w) :
      (select before old present retained (ordinal.symm z.1).1 (ordinal.symm z.1).2 z.2 :
        Expr (Pins τ s m n M N w)).size ≤ 60*w+20 := by
    rcases z with ⟨i,b|⟨f,j⟩⟩
    · cases b
      · exact bound _ _
      · simp [select,StatementCircuit.Expr.size]
    · fin_cases f <;> simp [select,ptr,width,StatementCircuit.Expr.size]
  have h := Frame.step_size_le (starts before after old) _ (60*w+20) all
  simpa only [frame,starts,Frame.withInput_size,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add,
    Fragment.Pin,Fragment.Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Nat.mul_assoc] using h

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomBankLanes

/-! # Physical reading criteria for the forced part of a padded private slab -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

/-- The actual equalities on a copy's five address intervals. All the bit
addresses are relative to the start of that copy. -/
def Slab.Checks (s : Slab) (read : ℕ → Bool) (u : Fin s.supplied → Bool)
    (x : Fin s.incoming → Bool) (use : Fin s.used → Bool) : Prop :=
  (∀ k : Fin s.supplied, read (s.guessed+k.val) = u k) ∧
  (∀ k < s.capFine-(s.guessed+s.supplied), read (s.guessed+s.supplied+k) = false) ∧
  (∀ k : Fin s.incoming, read (s.capFine+k.val) = x k) ∧
  (∀ k : Fin s.used, read (s.orig+k.val) = use k) ∧
  ∀ k < s.capReport-s.used, read (s.orig+s.used+k) = false

/-- Physical prefix, input and padding checks are equivalent to the typed lane
condition of the complete work-bank bijection, including empty ranges. -/
theorem Slab.checks_iff (s : Slab) (read : ℕ → Bool) (u x use) :
    s.Checks read u x use ↔ s.Lanes u x use (fun k => read k.val) := by
  have hf := s.fineFits
  have hr := s.reportFits
  have he : s.stride = s.orig+s.capReport := rfl
  have ho : s.orig = s.capFine+s.incoming := rfl
  constructor
  · rintro ⟨hu,hz,hx,hm,hp⟩
    refine ⟨fun k j hk => (congrArg read hk).trans (hu j),?_,fun k j hk => (congrArg read hk).trans (hx j),fun k j hk => (congrArg read hk).trans (hm j),?_⟩
    · intro k h1 h2
      have hz' := hz (k.val-(s.guessed+s.supplied)) (by omega)
      simpa only [Nat.add_sub_of_le h1] using hz'
    · intro k h1
      have hk := k.isLt
      have hp' := hp (k.val-(s.orig+s.used)) (by omega)
      simpa only [Nat.add_sub_of_le h1] using hp'
  · rintro ⟨hu,hz,hx,hm,hp⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro j
      exact hu ⟨s.guessed+j.val,by have := j.isLt; omega⟩ j rfl
    · intro k hk
      exact hz ⟨s.guessed+s.supplied+k,by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    · intro j
      exact hx ⟨s.capFine+j.val,by have := j.isLt; omega⟩ j rfl
    · intro j
      exact hm ⟨s.orig+j.val,by have := j.isLt; omega⟩ j rfl
    · intro k hk
      exact hp ⟨s.orig+s.used+k,by omega⟩ (by dsimp only; omega)

/-- The genuine initial wire guesses biject with work assignments passing all
physical address constraints. Each represented copy still has independent wires. -/
noncomputable def Slab.checkedGuessEquiv (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool)
    (x : Fin b → Fin s.incoming → Bool) (use : Fin b → Fin s.used → Bool) :
    (Fin b → Fin s.guessed → Bool) ≃
      {bank : Fin (b*s.stride) → Bool // ∀ c : Fin b, s.Checks
        (fun j => if h : j < s.stride then bank (finProdFinEquiv (c,⟨j,h⟩)) else false) (u c) (x c) (use c)} :=
  (s.bundleGuessEquiv b u x use).trans (Equiv.subtypeEquivRight (fun bank => by
    apply forall_congr'
    intro c
    rw [s.checks_iff]
    simp only [Fin.is_lt,dite_true,Fin.eta]))

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomReportInventory

/-! # Counting the true weighted source inventory after routing and cell partition

Each original weighted vertex gives one private sidecar position. Subdivision
inserts only ordinary checks, and every fine vertex belongs to one cell. Thus
summing the per-cell private sidecar counts recovers the exact source count,
independently of the private route choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- A one-copy source contributes one entry exactly when its original unary factor
carries a named weight. -/
theorem count_eq_sum (fs : List Factor) :
    count fs = (fs.map (fun f => (factorTag f).isSome.toNat)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [count,factorTag,ih,Nat.add_comm]

variable {D : ℕ} {P C : Type} [Fintype P] [Fintype C] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → C)
variable {ne np ns : ℕ} (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
variable (rules : ∀ w : N.Site, Rule N w)

omit [Fintype C] in
/-- The one-copy sidecar count in a particular cell counts exactly the original
fine sites whose rule carries a unary source label. -/
theorem grid_count (c : C) :
    count (factors N cell c sites edges ports (fun w => rules w.val)) =
      ∑ w : {u : N.Site // cell u = c}, (ruleTag (rules w.val)).isSome.toNat := by
  let V := {u : N.Site // cell u = c}
  have order : ∃ e : Fin (Fintype.card V) ≃ V, siteList N cell c sites = List.ofFn e := by
    unfold siteList
    exact ⟨_,rfl⟩
  obtain ⟨e,he⟩ := order
  rw [count_eq_sum]
  simp only [factors,he,List.map_ofFn,List.sum_ofFn,Function.comp_def,factorTag_rule]
  exact e.sum_comp (fun w : V => (ruleTag (rules w.val)).isSome.toNat)

/-- The real lists across the whole grid contain exactly the number of original
weighted sites; the upper bound is an equality even when many share a cell. -/
theorem total_grid_count {J : Type} [Fintype J] (weight : J ↪ N.Site)
    (named : ∀ w, (ruleTag (rules w)).isSome = true ↔ w ∈ Set.range weight) :
    (∑ c, count (factors N cell c sites edges ports (fun w => rules w.val))) = Fintype.card J := by
  simp_rw [grid_count]
  rw [Fintype.sum_fiberwise cell (fun w => (ruleTag (rules w)).isSome.toNat)]
  have hc : ∀ w, (ruleTag (rules w)).isSome.toNat = if w ∈ Set.range weight then 1 else 0 := by
    intro w
    cases h : (ruleTag (rules w)).isSome
    · have hn : w ∉ Set.range weight := fun hw => by simpa [h] using (named w).mpr hw
      simp [hn]
    · simp [(named w).mp h]
  simp_rw [hc]
  rw [← Finset.card_filter]
  let e := Equiv.ofInjective weight weight.injective
  exact (Fintype.card_subtype _).symm.trans (Fintype.card_congr e.symm)

open ParseBatch VPVNP.BooleanTranscript

/-- Rewiring and subdivision create no additional named source positions, for
arbitrary one-copy topology, table choices and report labels. -/
theorem routed_verifier_names {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
    {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W) (value : J → Bool → R)
    (tag : J → Port) (routes : (BooleanLayout.layout c weighted).network.WireRoutes)
    (w : ((BooleanLayout.layout c weighted).network.subdivide routes).Site) :
    (ruleTag (routedRule (BooleanLayout.layout c weighted).network routes (verifierRule c weighted value tag) w)).isSome =
      true ↔ w ∈ Set.range ((BooleanLayout.weightSite c weighted).trans Function.Embedding.inl) := by
  rw [routed_tag]
  cases w with
  | inr w =>
    change false = true ↔ ∃ j, Sum.inl (BooleanLayout.weightSite c weighted j) = Sum.inr w
    simp
  | inl w =>
    change (ruleTag (verifierRule c weighted value tag w)).isSome = true ↔
      ∃ j, (Sum.inl (BooleanLayout.weightSite c weighted j) : (BooleanLayout.layout c weighted).network.Site ⊕ _) =
        Sum.inl w
    by_cases h : ∃ j, BooleanLayout.weightSite c weighted j = w <;> simp [verifierRule,h,ruleTag]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingOccupiedOffsets

/-! # Receiving offsets from the physical private-placement return

The private table stores the checked original cell owner and its prefix of earlier
descriptions. The live table stores the exact offset in the cell's supplied bank. The
same public bound therefore controls every meaningful operand of the native directory
pass, including when multiple old sites move to one cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0293 (prefix_le)

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1200000 in
/-- All native occupied slot words satisfy the actual cell-bank capacity. No bound
is imposed on values of unrelated RAM words outside these two arrays. -/
theorem Image.occupied_offsets (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k w σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (original : Fin J → N.Site) (live : Fin A → P)
    (head origin desc gap extent : ℕ) (before after : ℕ → ℕ)
    (h : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J after)
    (cap : ∀ c, suppliedSize N cell c+gap+J*desc ≤ extent) :
    let b := bases origin m C J
    (∀ j < J, (Directory.ISA.placement after b.privatePairs j).2 ≤ extent) ∧
      ∀ a < A, (Directory.ISA.placement after b.livePairs a).2 ≤ extent := by
  intro b
  let q := privateLayout head origin m C J desc gap
  have facts := h.placed N cell aux siteID edgeID portID F net code fit original live origin before
  constructor
  · intro j hj
    let i : Fin J := ⟨j,hj⟩
    let c := cell (original i)
    have owner : q.owner before j = c.val := by
      simpa only [q,privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 j]
        using congrArg Prod.fst (facts.1 i)
    have counts := facts.2.1 c
    have sup : q.supplied = b.supplied := by dsimp [b,q,privateLayout,bases,PrivatePlacement.Layout.supplied]; omega
    have val := run.slots j hj
    change after (q.raw+2*j+1) = before (q.supplied+q.owner before j)+gap+
      PrivatePlacement.prefixCounts (q.owner before) desc j (q.owner before j) at val
    rw [owner,sup,counts] at val
    have earlier := (prefix_le (q.owner before) desc j c.val).trans (Nat.mul_le_mul_right desc hj.le)
    change after (q.raw+j*2+1) ≤ extent
    rw [Nat.mul_comm j 2,val]
    exact (Nat.add_le_add_left earlier _).trans (cap c)
  · intro a ha
    let i : Fin A := ⟨a,ha⟩
    let p := live i
    let c := cell (N.attach p)
    have beforeSlot := congrArg Prod.snd (facts.2.2.2 i)
    have same := run.outside (b.livePairs+a*2+1)
      (fun j hj => by dsimp [b,privateLayout,bases]; omega)
      (Or.inr (by dsimp [b,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
    have bound := CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
      (Sum.inr ⟨p,rfl⟩)
    let port : Supplied N cell c := .inr ⟨p,rfl⟩
    let pos := CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) port
    have bound' : pos + suppliedWidth N cell c port ≤ suppliedSize N cell c := by
      unfold suppliedSize
      convert! bound using 1
      congr 2
      exact Subsingleton.elim _ _
    change after (b.livePairs+a*2+1) ≤ extent
    change before (b.livePairs+a*2+1) = pos at beforeSlot
    rw [same,beforeSlot]
    exact (Nat.le_add_right ..).trans (bound'.trans (by have := cap c; omega))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceHeader

/-! # Common first bit on every accepted full tuple of finite team processors

The startup may be the multi-bit loader. Soundness of the actual broadcast
comparison forces agreement at the two ends of each shared physical link.
Every accepting team therefore reads the same zero-or-one selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

/-- The chronological startup, shared-header read and branch selection of one team. -/
def dispatchTable (boot eval : Code) : Code := .seq boot (.seq readBroadcast (select eval))

/-- A returning boot on the genuine header with the unchanged exterior words and
the installed scalar frame used by the following broadcast scan. -/
structure BootSnapshot {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (boot : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) where
  /-- True chronological startup events. -/
  events : List (TeamRAM.Event w)
  /-- Post-startup register bank. -/
  registers : Bank w
  /-- Post-startup shared memory. -/
  mem : Memory w
  /-- Normal execution from the physical processor input. -/
  run : Runs pub mac boot bank (processorMemory (G.processorFields u pin ext ibase hbase starbase) w)
    events registers mem
  /-- Every original processor input word has its true value. -/
  input : (G.processorFields u pin ext ibase hbase starbase).ContainsInput mem
  /-- The scalar frame points at this team's physical broadcast and destination. -/
  frame : (G.transferFrame u header dst).At (readings pub) (readings mem)
  /-- All addresses and the nonempty reference prefix fit the physical word width. -/
  fit : (G.transferFrame u header dst).Fits w (pub 0).val

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {boot eval : Code}

/-- A bounded path of the complete fetched table can exist only if the actual
post-startup memory passes the incident-header comparisons. -/
theorem BootSnapshot.agrees {u : Fin (R+1)} {ibase hbase starbase header dst : ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w}
    (b : BootSnapshot G u pin ext ibase hbase starbase header dst boot pub mac bank)
    (det : boot.deterministic = true) (returns : (dispatchTable boot eval).withoutAccept = true)
    {ticks burst clock : ℕ}
    (p : NativePath (processorMachine (dispatchTable boot eval) pub mac bank
      (G.processorFields u pin ext ibase hbase starbase)) ticks burst clock) :
    (G.transferFrame u header dst).Agrees (readings b.mem) := by
  obtain ⟨⟨z,mz,run⟩,_⟩ := (Code.execute_iff_runs returns).mp p.property.1
  obtain ⟨s,m,_,_,_,pre,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic det b.run
  obtain ⟨_,_,_,_,_,bc,_⟩ := Runs.seq_iff.mp tail
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst b.mem b.input b.fit).1
  exact ((readBroadcast_test _ pub mac _ _ b.frame b.fit bits).sound bc).1

/-- The word tested at the reference position by every team in an accepting native tuple
is one common Boolean value, including on the all-batch finite boot program. -/
theorem acceptedTuple_commonTag
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (bank : Fin (R+1) → Bank w)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      boot (pub u) (mac u) (bank u))
    (det : boot.deterministic = true) (returns : (dispatchTable boot eval).withoutAccept = true) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let M (u) := processorMachine (dispatchTable boot eval) (pub u) (mac u) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ bnd : ∀ u, Bounds r (M u).inputSize, NativeTuple M bnd →
      ∃ tag : Bool, ∀ u, readings (snap u).mem ((f u).addr (f u).partner 0) = tag.toNat := by
  intro f M bnd paths
  let val (u : Fin (R+1)) := readings (snap u).mem ((f u).addr (f u).partner 0)
  have atEdge (u v : Fin (R+1)) (hne : u ≠ v) :
      readings (snap u).mem ((f u).addr v 0) = val u :=
    (snap u).agrees det returns (paths u) v v.isLt (fun h => hne (Fin.ext h.symm)) 0 (snap u).fit.branch
  have allEqual (u v : Fin (R+1)) : val u = val v := by
    by_cases he : u = v
    · rw [he]
    have cap := (snap u).fit.branch.trans_le (snap u).fit.cap
    let pos : Fin (r*link) := ⟨0, by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using cap⟩
    have wire := G.read_exterior_swap u v he pin ext (ibase u) (hbase u) (starbase u)
      (ibase v) (hbase v) (starbase v) (snap u).mem (snap v).mem (snap u).input (snap v).input pos
    exact (atEdge u v he).symm.trans ((congrArg Fin.val wire).trans (atEdge v u (Ne.symm he)))
  have bits := (G.broadcast_input 0 pin ext (ibase 0) (hbase 0) (starbase 0) (header 0) (dst 0)
    (snap 0).mem (snap 0).input (snap 0).fit).1 0 (snap 0).fit.branch
  change val 0 < 2 at bits
  by_cases hz : val 0 = 0
  · exact ⟨false,fun u => (allEqual u 0).trans hz⟩
  · exact ⟨true,fun u => (allEqual u 0).trans (by change val 0 = 1; omega)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnsigned

/-! # Positive native auxiliary tapes for arbitrary unsigned sparse directories

Truth-table guards, unary tests, field gadget factors, repeated equalities and
profile constraints all preserve the sign of individual traces. This applies
to packed bottom boxes with zero padding and to inherited public guards.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open CellSparse CellMacro Copied
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0295 (SafeStmt PreservesSign preserves guardSafe fixed seq loop cond list sweepSafe totalsSafe signFalseSafe
 )

/-- A stored factor has no signed entry table. -/
abbrev UnsignedFactor := Factor.SignFree

/-- Every stored factor in the directory preserves the sign of a passing trace. -/
abbrev UnsignedDirectory := Directory.SignFree

private theorem profileSafe (copies : ℕ) (selector : CellSparse.Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    SafeStmt (profileRow copies selector w hist routes) := by
  apply seq (loop _ (fixed .guess (by decide))) _
  apply seq _ (loop _ (seq (fixed _ (by decide)) (seq (fixed _ (by decide)) (fixed _ (by decide)))))
  apply seq (loop _ (guardSafe _)) _
  apply seq
  · apply list
    intro s hs
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
    exact seq (seq (loop _ (cond _ _ (guardSafe _) (guardSafe _)))
      (loop _ (loop _ (cond _ _ (guardSafe _) (guardSafe _))))) (guardSafe _)
  · apply list
    intro s hs
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
    exact seq (guardSafe _) (loop _ (loop _ (loop _ (guardSafe _))))

private theorem recordSafe (boxes : List (List Factor)) (r : Record) : SafeStmt (recordGuard boxes r) := by
  cases r with
  | zero | equal => exact loop _ (loop _ (guardSafe _))
  | box => exact guardSafe _
  | profile c s w h rs => exact profileSafe c s w h rs

private theorem safeFields (D : Directory) (h : UnsignedDirectory D) : SafeStmt D.checkAssignment := by
  apply seq _ (seq _ (totalsSafe D))
  · apply list
    intro s hs
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
    exact recordSafe _ _
  · apply sweepSafe
    intro b hb f hf ix off copy
    obtain ⟨r,hr,hb'⟩ := List.mem_filterMap.mp hb
    cases r with
    | zero | equal | profile => contradiction
    | box id base count stride =>
      obtain rfl := Option.some.inj hb'
      change f ∈ D.boxes.getD id [] at hf
      rw [List.getD_eq_getElem?_getD] at hf
      cases pick : D.boxes[id]? with
      | none => simp [pick] at hf
      | some box =>
        simp only [pick,Option.getD_some] at hf
        have safe := h box (List.mem_of_getElem? pick) f hf
        cases f with
        | sign => exact safe.elim
        | truth | gadget | unary => exact seq (guardSafe _) signFalseSafe

/-- No signed auxiliary cancellation is possible in the real bytecode traces
of an unsigned sparse field directory, including all profile and subtotal rows. -/
theorem unsigned_positive (D : Directory) (h : UnsignedDirectory D) (e : List ℕ) (wires ext tail : List Bool) (sg : Bool)
    (run : (tail,sg) ∈ Compact.assignmentTails D e wires ext) : sg = false :=
  preserves (safeFields D h e) ⟨true,false⟩ _ _ _ run

/-- Exact unsigned native tape count at a fixed initial wire assignment. -/
theorem unsigned_card (D : Directory) (h : UnsignedDirectory D) (e : List ℕ) (wires ext : List Bool) :
    ((Compact.assignmentTails D e wires ext).card : ℤ) = D.weight (lookup (wires ++ ext)) := by
  rw [← Compact.assignmentTails_sum D e wires ext]
  let T := Compact.assignmentTails D e wires ext
  change (T.card : ℤ) = ∑ p ∈ T, TeamTape.haltWeight true p.2
  calc (T.card : ℤ) = ∑ _ ∈ T, (1 : ℤ) := by simp
       _ = _ := by
         apply Finset.sum_congr rfl
         rintro ⟨tail,sg⟩ ht
         rw [unsigned_positive D h e wires ext tail sg ht]
         rfl

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI

end
