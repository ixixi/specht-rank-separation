module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0067
public import OAI.Computability.BorderVNP.PlaneProof.S0161
public import OAI.Computability.BorderVNP.PlaneProof.S0103

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMSources

/-!
# Addressing actual literal and tally inputs of the native reader

The query operands may lie in three separated physical regions: the row
pin, the column pin, and the team's unsigned coordinate/gadget tallies.
Only polynomially many bit source addresses are stored. The literal advice
may be delivered strided, one bit per processor, before the native pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput

variable {h pin tally w : ℕ} {J : Type*} [Fintype J]

/-- The actual shared source address of each query wire. The tally bank holds
parameter counts first and then numbered gadget counts. -/
noncomputable def sourceAddress (row col tallies : ℕ) : Board.Physical h pin tally J → ℕ
  | .inl (side,j) => (if side then col else row)+j.val
  | .inr (.inl i,j) => tallies+i.val*tally+j.val
  | .inr (.inr l,j) => tallies+(h+(Fintype.equivFin J l).val)*tally+j.val

/-- Every operand in the gather list reads its prescribed bit directly from
one of the two delivered pin fields or the contiguous native tally output. -/
theorem sourceAddress_value (m : Memory w) (row col tallies : ℕ)
    (r c : Fin ((h+2)*pin) → Bool) (μ : Fin h → ℕ) (δ : J → ℕ)
    (hr : ∀ j, m (row+j.val) = wordBit w (r j))
    (hc : ∀ j, m (col+j.val) = wordBit w (c j))
    (hm : ∀ (i : Fin h) (j : Fin tally), m (tallies+i.val*tally+j.val) = wordBit w ((μ i).testBit j.val))
    (hd : ∀ (l : J) (j : Fin tally),
      m (tallies+(h+(Fintype.equivFin J l).val)*tally+j.val) = wordBit w ((δ l).testBit j.val)) :
    ∀ i : Fin (Fintype.card (Board.Physical h pin tally J)),
      m (sourceAddress row col tallies ((Fintype.equivFin _).symm i)) =
        wordBit w (number (Board.physicalInput r c μ δ) i) := by
  intro i
  obtain ⟨a,rfl⟩ := (Fintype.equivFin (Board.Physical h pin tally J)).surjective i
  simp only [number,Function.comp_apply,Equiv.symm_apply_apply]
  rcases a with ⟨s,j⟩ | ⟨i | l,j⟩
  · cases s
    · exact hr j
    · exact hc j
  · exact hm i j
  · exact hd l j

private theorem bits_at (m : Memory w) (p : ℕ) (bs : List Bool)
    (h : ∀ i : Fin bs.length, (m (p+i.val)).val = (bs[i.val]).toNat) :
    DiagonalTallyBits.BitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨h ⟨0,by simp⟩,ih (p+1) (fun i => by
      have h' := h ⟨i.val+1,by simp⟩
      simpa [Nat.add_assoc,Nat.add_comm 1] using h')⟩

/-- The packing contract follows from the actual chronological binary words
in the dense array, including at a word boundary. -/
theorem wordsAt_of_flat (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ i : Fin xs.flatten.length, (m (p+i.val)).val = (xs.flatten[i.val]).toNat) :
    DiagonalTallyBits.WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨bits_at m p b ?_,ih (p+b.length) ?_⟩
    · intro i
      have hb := h ⟨i.val,by simp; omega⟩
      simpa [List.getElem_append_left i.isLt] using hb
    · intro i
      have hb := h ⟨b.length+i.val,by simp only [List.flatten_cons,List.length_append]; omega⟩
      simpa [Nat.add_assoc,List.getElem_append_right] using hb

/-- The literal-copy kernel's exact memory image supplies the native pack's
entire advised prefix. Extra bits beyond that prefix can carry the pin test. -/
theorem wordsAt_of_delivered (f : BroadcastFrame) (a : AdviceLayout)
    (original after : Memory w) (xs : List (List Bool)) (hlen : xs.flatten.length ≤ a.count)
    (image : readings after = a.copied f (readings original) a.count)
    (physical : ∀ i : Fin xs.flatten.length,
      (original (a.src f i.val)).val = (xs.flatten[i.val]).toNat) :
    DiagonalTallyBits.WordsAt after a.dst xs := by
  apply wordsAt_of_flat
  intro i
  exact (congrFun image (a.dst+i.val)).trans
    ((a.copied_at f (readings original) (i.isLt.trans_le hlen)).trans (physical i))

/-- The exact bit length of the advised payload at physical word width. -/
theorem payloadBits_length {u v k : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    ((payload w base start c src).map BurstRAM.wordBits).flatten.length = (6+3*k+u)*w := by
  let data := payload w base start c src
  have all (xs : List (Word w)) : (xs.map BurstRAM.wordBits).flatten.length = xs.length*w := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [BurstRAM.wordBits,ih,Nat.add_mul,Nat.add_comm]
  exact (all data).trans (congrArg (·*w) (payload_length base start c src))

/-- Polynomial overhead for both staging and evaluation in the complete fixed
instruction table. -/
theorem staged_ticks_le {u v k w B : ℕ} (hu : u ≤ B) (hv : v ≤ B) (hk : k ≤ B) (hw : w ≤ B) :
    prepareTicks u k w + ticks k v ≤ 128*(B+1)^2 := by
  have hp := DiagonalTallyBits.ticks_le (6+3*k+u) w
  have scale := Nat.mul_le_mul (show 8*(6+3*k+u) ≤ 8*(6+4*B) by omega) (Nat.add_le_add_right hw 1)
  unfold prepareTicks ticks
  nlinarith

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridWalks

/-! # Realizing host-graph walks as physical cable routes

The ordered vertices of each walk become equality boxes. Its first and last
boxes share the endpoint cell, so those two extra hops never add cross-cell load.
The same visit count controls the private equality records retained in a cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.WalkLayout

open BorderVNP.Crossing BorderVNP.Shortening Finset SimpleGraph
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G : Type} (graph : SimpleGraph G) (place : N.Site → G)
variable (walk : ∀ e : N.Edge, graph.Walk (place (N.src e)) (place (N.dst e)))
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- One inserted equality box for every ordered vertex in the physical route. -/
abbrev routes : N.WireRoutes where
  interior e := (walk e).length + 1
  place e i := position ((walk e).getVert i.val)

/-- Old sites retain their placement. Equality sites are placed at the visited tiles. -/
abbrev cells : (N.subdivide (routes N graph place walk position)).Site → G :=
  Sum.elim place (fun p => (walk p.1).getVert p.2.val)

/-- Each vertex is counted with its multiplicity in the ordered walk. -/
theorem sum_vertex_hits {s t : G} (w : graph.Walk s t) (g : G) :
    (∑ i : Fin (w.length+1), if w.getVert i.val = g then 1 else 0) = w.support.count g := by
  induction w with
  | @nil u =>
    change (∑ _ : Fin 1, if u = g then 1 else 0) = [u].count g
    rw [Fin.sum_univ_one]
    by_cases hu : u = g <;> simp [hu]
  | @cons x y z h w ih =>
    rw [Walk.length_cons, Fin.sum_univ_succ]
    change (if x = g then 1 else 0) + (∑ i : Fin (w.length+1), if w.getVert i.val = g then 1 else 0) =
      (x :: w.support).count g
    rw [ih,List.count_cons,add_comm]
    simp

/-- At a fixed cell, the crossing load omits all same-cell wires. -/
private theorem crossing_eq {C : Type} (c : N.Site → C) (v : C) :
    N.crossingLoad c v =
      ∑ e, if c (N.src e) ≠ c (N.dst e) then
        if c (N.src e) = v then N.width e else 0 else 0 := by
  unfold Network.crossingLoad
  symm
  rw [← sum_filter]
  exact sum_subtype _ (fun _ => by simp) _

private abbrev hopSrc (e : N.Edge) (i : Fin ((walk e).length+2)) :=
  cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src ⟨e,i⟩)

private abbrev hopDst (e : N.Edge) (i : Fin ((walk e).length+2)) :=
  cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,i⟩)

private theorem src_zero (e : N.Edge) : hopSrc N graph place walk position e 0 = place (N.src e) :=
  rfl

private theorem src_succ (e : N.Edge) (i : Fin ((walk e).length+1)) :
    hopSrc N graph place walk position e i.succ = (walk e).getVert i.val := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src ⟨e,i.succ⟩) =
    cells N graph place walk position (.inr ⟨e,i⟩)
  apply congrArg
  simp only [Network.subdivide, Fin.cases_succ]

private theorem dst_cast (e : N.Edge) (i : Fin ((walk e).length+1)) :
    hopDst N graph place walk position e i.castSucc = (walk e).getVert i.val := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,i.castSucc⟩) =
    cells N graph place walk position (.inr ⟨e,i⟩)
  apply congrArg
  simp only [Network.subdivide, Fin.lastCases_castSucc]

private theorem dst_last (e : N.Edge) :
    hopDst N graph place walk position e (Fin.last ((walk e).length+1)) = place (N.dst e) := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,(Fin.last ((walk e).length+1))⟩) =
    cells N graph place walk position (.inl (N.dst e))
  apply congrArg
  simp only [Network.subdivide, Fin.lastCases_last]

private theorem dst_zero (e : N.Edge) : hopDst N graph place walk position e 0 = place (N.src e) :=
  (dst_cast N graph place walk position e 0).trans (walk e).getVert_zero

/-- The outgoing cross-cell width is at most the width-weighted number of actual visits. -/
theorem crossingLoad_le (g : G) :
    (N.subdivide (routes N graph place walk position)).crossingLoad
      (cells N graph place walk position) g ≤ ∑ e, N.width e * (walk e).support.count g := by
  rw [crossing_eq]
  erw [Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  rw [← sum_vertex_hits graph, mul_sum]
  change (∑ i : Fin ((walk e).length+2), if hopSrc N graph place walk position e i ≠
    hopDst N graph place walk position e i then if hopSrc N graph place walk position e i = g then N.width e else 0
    else 0) ≤ _
  rw [Fin.sum_univ_succ, src_zero, dst_zero]
  simp only [ne_self_iff_false,ite_false,zero_add,src_succ]
  apply sum_le_sum
  intro i _
  by_cases hv : (walk e).getVert i.val = g <;> simp [hv]
  split <;> omega

/-- Every actual crossing hop is one edge of the host graph. -/
theorem adjacent (e : (N.subdivide (routes N graph place walk position)).CrossingEdge
    (cells N graph place walk position)) :
    graph.Adj (cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src e.val))
      (cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst e.val)) := by
  rcases e with ⟨⟨e,i⟩,hc⟩
  change hopSrc N graph place walk position e i ≠ hopDst N graph place walk position e i at hc
  change graph.Adj (hopSrc N graph place walk position e i) (hopDst N graph place walk position e i)
  revert hc
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [src_zero,dst_zero]; simp
  · rw [src_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last, dst_last, Fin.val_last, Walk.getVert_length]
      simp
    · rw [Fin.succ_castSucc, dst_cast]
      intro _
      exact (walk e).adj_getVert_succ k.isLt

/-- Public and expanded private equality records use the same visit bound. Every visit
costs one inserted site and two endpoint records of the original cable width. -/
theorem fine_records [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ) (g : G) :
    localRecords (N.subdivide (routes N graph place walk position)) expanded
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0))
        (fun v => cells N graph place walk position v = g) =
    localRecords N expanded prior payload (fun v => place v = g) +
      ∑ e, (1+2*recordCost expanded (N.width e)) * (walk e).support.count g := by
  rw [BorderVNP.Cover.subdivision_records_eq]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [← sum_vertex_hits graph, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : (walk e).getVert i.val = g <;> simp [cells,h]

end Packing.WalkLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFineView

/-! # Reading the real public bits of a stored grouped network

Each real public bit names one lane of an attached word. The local table reads
that bit at the word's host and assigns false to every unnamed lane. All internal
cable assignments and all unary power owners remain at their original sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {A P : Type} {width : A → ℕ} (N : Network D A width)
    (lane : P ↪ Σ a, Fin (width a))

/-- Give each real lane a width-one port at the host of the containing word. -/
def layout : Network D P (fun _ => 1) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach p := N.attach (lane p).1
  position := N.position
  in_ball := N.in_ball

/-- Read a real bit with evidence of its location, clamping an unused lane to zero. -/
private noncomputable def fill (s : Σ a, Fin (width a))
    (get : ∀ p : P, lane p = s → Bool) : Bool :=
  if h : ∃ p, lane p = s then get h.choose h.choose_spec else false

/-- Extend a fine input to all grouped words using the specified zero padding. -/
noncomputable def extend (x : Ports (fun _ : P => 1)) : Ports width :=
  fun a i => fill lane ⟨a,i⟩ (fun p _ => x p 0)

/-- Every real lane reads precisely the width-one bit assigned to its named port. -/
theorem extend_lane (x : Ports (fun _ : P => 1)) (p : P) :
    extend lane x (lane p).1 (lane p).2 = x p 0 := by
  have h : ∃ q, lane q = lane p := ⟨p,rfl⟩
  unfold extend fill
  rw [dite_eq_left h]
  exact congrArg (fun q => x q 0) (lane.injective h.choose_spec)

/-- A lane outside the embedding is clamped to the fixed padding bit. -/
theorem extend_unused (x : Ports (fun _ : P => 1)) (a : A) (i : Fin (width a))
    (h : ¬ ∃ p, lane p = ⟨a,i⟩) : extend lane x a i = false := by
  simp only [extend,fill,dite_eq_right h]

/-- Each old grouped table reads only the real slots owned by its host and the
fixed false values of the unnamed lanes of its words. -/
noncomputable def tables {K : Type*} (T : N.Tables K) : (layout N lane).Tables K :=
  fun v z x => T v z fun a i => fill lane ⟨a.val,i⟩ fun p hp =>
    x ⟨p,(congrArg (fun s : Σ a, Fin (width a) => N.attach s.1) hp).trans a.property⟩ 0

/-- Pointwise agreement for any internal cable assignment and every real input. -/
theorem read {K : Type*} (T : N.Tables K) (a : N.Assignment)
    (x : Ports (fun _ : P => 1)) (v : N.Site) :
    (layout N lane).read (tables N lane T) a x v = N.read T a (extend lane x) v := rfl

/-- The resulting tensor equals the grouped tensor at the actual zero extension. -/
theorem value {K : Type*} [CommSemiring K] (T : N.Tables K) (x : Ports (fun _ : P => 1)) :
    (layout N lane).value (tables N lane T) x = N.value T (extend lane x) := rfl

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Every original unary power occurrence reads its local use bit through the
same port restriction as the interpreted entry at its owner. -/
noncomputable def words {tags : N.Tables (Entry Param Gadget)}
    (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b (layout N lane) (tables N lane tags) where
  site := w.site
  selected := tables N lane w.selected
  located v _ _ i h := w.located v _ _ i h
  exact v _ _ := w.exact v _ _

/-- The fine-slot presentation of a stored tagged network and all its power words. -/
noncomputable def tracked (t : Tracked Team Param Gadget b N) :
    Tracked Team Param Gadget b (layout N lane) :=
  ⟨tables N lane t.tags, words N lane t.words⟩

/-- The polynomial tensor agrees for all gadget interpretations and arbitrary
literal, pin and exterior settings of the fine inputs. -/
theorem tracked_tensor {K : Type*} [CommSemiring K] (t : Tracked Team Param Gadget b N)
    (values : Gadget → K) (x : Ports (fun _ : P => 1)) :
    ((tracked N lane t).valued values).tensor x =
      (t.valued values).tensor (extend lane x) := rfl

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridExternal

/-! # Public external port intervals for the bottom bundle

Fine external bits are injected into named lanes of a few public bundle ports. Unused
external lanes may be supplied arbitrarily. The topology, private tensor contraction
and selected unary use bits of the original network are all preserved on the live lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
variable (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)

/-- Public interval ports attached to their owning sites. The internal cables and boxes
of the physical network retain their actual indices. -/
abbrev packExternal : Network D A width where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach := owner
  position := N.position
  in_ball := N.in_ball

/-- Recover the original fine bit assignments from their specified group and lane. -/
def readExternal (x : Ports width) : Ports (fun _ : P => 1) := fun p _ => x (lane p).1 (lane p).2

/-- A site may read each of its old external bits at its numbered location in a
public word owned by that same site. -/
def externalTables (aligned : ∀ p, owner (lane p).1 = N.attach p) {R : Type*} (t : N.Tables R) :
    (N.packExternal width owner).Tables R := fun v a x =>
  t v a (fun p _ => x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2)

/-- Exact value on all grouped external inputs. In particular, irrelevant positions
never contribute a multiplicity to the contraction. -/
theorem value_packExternal (aligned : ∀ p, owner (lane p).1 = N.attach p)
    {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports width) :
    (N.packExternal width owner).value (N.externalTables width lane owner aligned table) x =
      N.value table (readExternal width lane x) := rfl

/-- Put copy-number slices side by side in each physical group word. -/
def externalCopyEquiv (b : ℕ) : Fin b × ((a : A) × Fin (width a)) ≃
    ((a : A) × Fin (b*width a)) where
  toFun p := ⟨p.2.1,finProdFinEquiv (p.1,p.2.2)⟩
  invFun p := ((finProdFinEquiv.symm p.2).1,⟨p.1,(finProdFinEquiv.symm p.2).2⟩)
  left_inv := by rintro ⟨i,a,k⟩; simp
  right_inv := by rintro ⟨a,k⟩; exact congrArg (Sigma.mk a) (finProdFinEquiv.apply_symm_apply k)

/-- Live fine ports in all copies are still injected, even with partially empty groups. -/
def repeatLane (b : ℕ) : Fin b × P ↪ ((a : A) × Fin (b*width a)) :=
  ((Function.Embedding.refl _).prodMap lane).trans (externalCopyEquiv width b).toEmbedding

/-- Grouping every copy into the same interval port yields one public external
descriptor of width `b*width a`, exactly like the `b` slices of each internal cable. -/
abbrev groupedRepeat (b : ℕ) : Network D A (fun a => b*width a) :=
  (N.repeatGrid b).packExternal (fun a => b*width a) owner

/-- The actual external descriptor charge at each site, with a single charge for each
interval rather than a charge per live bit. -/
theorem groupedRepeat_records [Fintype A] (b : ℕ) (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    Shortening.localRecords (N.groupedRepeat width owner b) expanded prior payload test =
      Shortening.testedWidth (fun v => Shortening.boxCost expanded (prior v) (payload v)) test +
      Shortening.testedWidth (fun e => Shortening.recordCost expanded (b*N.width e)) (fun e => test (N.src e)) +
      Shortening.testedWidth (fun e => Shortening.recordCost expanded (b*N.width e)) (fun e => test (N.dst e)) +
      Shortening.testedWidth (fun a => Shortening.recordCost expanded (b*width a)) (fun a => test (owner a)) := rfl

/-- The bottom bundle computes independent tensor copies after their external lanes
are concatenated. Unused positions in any group word can have any values. -/
theorem value_groupedRepeat (aligned : ∀ p, owner (lane p).1 = N.attach p) (b : ℕ)
    {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports (fun a => b*width a)) :
    (N.groupedRepeat width owner b).value
      ((N.repeatGrid b).externalTables _ (repeatLane width lane b) owner
        (fun p => aligned p.2) (N.repeatTables b table)) x =
      ∏ i : Fin b, N.value table (fun p _ => x (lane p).1 (finProdFinEquiv (i,(lane p).2))) :=
  N.value_repeatGrid b table (readExternal _ (repeatLane width lane b) x)

end Crossing.Network

namespace Diagonal.CellEntries

open Crossing
variable {D b : ℕ} {P A : Type} {N : Network D P (fun _ => 1)}
variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
variable (width : A → ℕ) (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)
variable (aligned : ∀ p, owner (lane p).1 = N.attach p)

/-- External interval grouping only changes the argument reader of the same local
tables. Every selected power retains its original host site and fine bit value. -/
def PowerWords.packExternal {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b (N.packExternal width owner)
      (N.externalTables width lane owner aligned tags) where
  site := words.site
  selected := N.externalTables width lane owner aligned words.selected
  located := fun v a _ w hw => words.located v a _ w hw
  exact := fun v a _ => words.exact v a _

/-- Transport the tagged physical term with its original named uses to the interval
port layout. -/
def Tracked.packExternal (t : Tracked Team Param Gadget b N) :
    Tracked Team Param Gadget b (N.packExternal width owner) :=
  ⟨N.externalTables width lane owner aligned t.tags,t.words.packExternal width lane owner aligned⟩

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPhysicalTree

/-!
# Physical adaptive trees and their measured predecessor coordinates

The program at each finite stage acts on the actual K child packs. Its
state can also carry the public relative catalogs, layouts and capacity
proofs needed by the next stage. Reindexing a physical output is allowed
when it preserves its tensor, charged length and midpoint counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Packing PlacedStep
open scoped Classical

universe u

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ}

variable (e : PaidIdentity K D m)
variable (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- Actual histogram type above an indexed tuple of child states. Specifying
the finite bin instance here also fixes the template used in all saved rows. -/
def StepIndex (i : Fin b) (c : Fin k → A i.val)
    (s : PlacedStep m (B i) (depth (i.val+1)) (fun a => view i.val (c a))) :=
  PlacedStep.Index (B := B i) (P := Port k P i.val) (bits := width bits k i.val)
    (child := fun a => view i.val (c a)) s e

set_option maxHeartbeats 2000000 in
/-- The geometry and public state of an actual combining node. -/
structure Program where
  /-- The chosen physical step at each realized child tuple. -/
  step : ∀ (i : Fin b) (c : Fin k → A i.val), PlacedStep m (B i) (depth (i.val+1)) (fun a => view i.val (c a))
  /-- Save the new physical pack and its public relative information for the next step. -/
  advance : ∀ (i : Fin b) (c : Fin k → A i.val), StepIndex (B := B) e view i c (step i c) → A (i.val+1)
  /-- Storage, including any reindexing, preserves the actual tensor. -/
  tensor : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)) (x : Ports (width bits k (i.val+1))),
    (view (i.val+1) (advance i c q)).pack.tensor x = (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).pack.tensor x
  /-- Storage preserves the charged length. -/
  length : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)), (view (i.val+1) (advance i c q)).length = (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).length
  /-- Storage preserves the concentration of positive-length cable widths by tile. -/
  concentration : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)), (view (i.val+1) (advance i c q)).concentration =
    (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).concentration

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- The actual joint histogram is the index of each chosen successor. -/
noncomputable def system : System k b A where
  choose n hn c := ⟨(F.step ⟨n,hn⟩ c).Index e,inferInstance,F.advance ⟨n,hn⟩ c⟩

/-- Every node in the physical program computes the exact pointwise tensor
identity obtained by sorting intervals and applying the paid crossing. -/
theorem exact : F.system.Exact (fun n a => (view n a).pack) := by
  intro n hn c x
  let i : Fin b := ⟨n,hn⟩
  refine ((F.step i c).tensor_sum e x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (F.tensor i c q x).symm)
  ext q
  constructor <;> intro _ <;> exact Finset.mem_univ _

/-- Every particular input tuple and its adaptive node histories satisfy the
pointwise expansion with all leaf ports retained. -/
theorem tensor_histories (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) (x : Ports (width bits k n)) :
    (parallelLeaves (fun a => (view 0 a).pack) n a).tensor x =
      ∑ q, (view n ((F.system.layer n).state ((F.system.histories n hn a).term q))).pack.tensor x :=
  F.system.tensor_histories _ F.exact n hn a x

/-- Use the actual state coordinates and predecessor projections of the same
node histories that occur in the exact tensor expansion. -/
noncomputable def batch : Batch k := F.system.batch (fun n a => (view n a).length)
  (fun n a => (view n a).concentration)

/-- Both finite-stage inequalities propagate to the batch of the concrete
node histories. Here the input condition is precisely the measured physical
pair for each public histogram above the listed child states. -/
theorem stageBounds {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      let W := (∑ j, (view i.val (c j)).length) / k
      let X := childMaximum (fun j => view i.val (c j)) hk
      ((F.step i c).result e q).length / k ≤ r*W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
      ((F.step i c).result e q).concentration / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)) :
    F.batch.StageBounds hk r V C := by
  intro i z
  let c := fun j => (F.system.layer i.val).state (z.1 j)
  let q : (F.step i c).Index e := z.2.2
  change (view (i.val+1) (F.advance i c q)).length / k ≤ _ ∧
    (view (i.val+1) (F.advance i c q)).concentration / k ≤ _
  rw [F.length i c q,F.concentration i c q]
  exact rows i c q

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEpochTransport

/-! # Tagged initial wire subdivision and the flat batch numbering between epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

variable {D k b : ℕ} {P Team Team' Param Gadget : Type} [Fintype Team] [Fintype Team']
    [Fintype Param] {bits : P → ℕ} {N : Network D P bits}
    {tags : N.Tables (Entry Param Gadget)}

namespace PowerWords

/-- Renumbering the batch labels does not change a single polynomial factor. -/
noncomputable def relabel (w : PowerWords Team Param Gadget b N tags) (batch : Team' ≃ Team) :
    PowerWords Team' Param Gadget b N tags where
  site s := w.site (batch s.1, s.2)
  selected v z x s := w.selected v z x (batch s.1,s.2)
  located v z x s h := w.located v z x (batch s.1,s.2) h
  exact v z x := by
    refine (w.exact v z x).trans ?_
    exact Fintype.sum_equiv (batch.symm.prodCongr (Equiv.refl (Param × Fin b))) _ _
      (fun s => by simp [slotPower])

/-- At a subdivision vertex, only the retained original sites read a
power word. Every new site is an equality check with zero exponents. -/
noncomputable def subdivide (w : PowerWords Team Param Gadget b N tags) (routes : Network.WireRoutes N) :
    PowerWords Team Param Gadget b (N.subdivide routes) (N.subdivideTables routes tags) where
  site s := Sum.inl (w.site s)
  selected := by
    rintro (old | new) z x s
    · exact decide (N.subdivideTables routes
        (fun v a y => if w.selected v a y s then (1 : ℕ) else 0) (.inl old) z x ≠ 0)
    · exact false
  located v z x s h := by
    rcases v with old | new
    · change decide ((if w.selected old _ _ s then (1:ℕ) else 0) ≠ 0) = true at h
      have pass (bit : Bool) : decide ((if bit then (1:ℕ) else 0) ≠ 0) = true → bit = true := by
        cases bit <;> simp
      exact congrArg Sum.inl (w.located old _ _ s (pass _ h))
    · contradiction
  exact v z x := by
    rcases v with old | new
    · refine (w.exact old _ _).trans ?_
      apply Finset.sum_congr rfl
      intro s _
      change slotPower s (w.selected old _ _ s) =
        slotPower s (decide ((if w.selected old _ _ s then (1:ℕ) else 0) ≠ 0))
      cases w.selected old _ _ s <;> rfl
    · change (counters (if _ then (1 : Entry Param Gadget) else 0)).1 = ∑ s, slotPower s false
      rw [guard_noPower]
      simp

end PowerWords

namespace Tracked

/-- Install the actual initial subdivision used by the physical epoch. -/
noncomputable def subdivide (t : Tracked Team Param Gadget b N) (routes : Network.WireRoutes N) :
    Tracked Team Param Gadget b (N.subdivide routes) :=
  ⟨N.subdivideTables routes t.tags, t.words.subdivide routes⟩

/-- Subdivision commutes with interpretation, including at all added Boolean guards. -/
theorem subdivide_tensor {E : Type*} [CommSemiring E]
    (t : Tracked Team Param Gadget b N) (routes : Network.WireRoutes N)
    (values : Gadget → E) (x : Ports bits) :
    ((t.subdivide routes).valued values).tensor x = (t.valued values).tensor x := by
  refine Eq.trans ?_ (N.value_subdivide routes (t.valued values).table x)
  apply congrArg (fun T : (N.subdivide routes).Tables (MvPolynomial Param E) => (N.subdivide routes).value T x)
  funext v z y
  rcases v with old | new
  · rfl
  · change interpret values (if _ then 1 else 0) = (if _ then 1 else 0)
    split <;> simp_all

variable {steps : ℕ} {M : Network D (Port k P steps) (width bits k steps)}

/-- The flat child numbering of the public input and output fields. Sites
and internal wires are identical, so only the external slot reads change. -/
noncomputable def flat (t : Tracked Team Param Gadget b M) :
    Tracked Team Param Gadget b (flattenPack steps (⟨M,t.tags⟩ : Pack D _ _ (Entry Param Gadget))).layout := by
  let selected := (flattenPack steps (⟨M,t.words.selected⟩ : Pack D _ _ (PowerSlot Team Param b → Bool))).table
  exact ⟨(flattenPack steps (⟨M,t.tags⟩ : Pack D _ _ (Entry Param Gadget))).table,
    ⟨t.words.site, selected, fun v _ _ w h => t.words.located v _ _ w h, fun v _ _ => t.words.exact v _ _⟩⟩

/-- Every free slot still names its own original copy after flattening the pack. -/
theorem flat_tensor {E : Type*} [CommSemiring E] (t : Tracked Team Param Gadget b M)
    (values : Gadget → E) (x : Ports (fun q : Fin (k^steps) × P => bits q.2)) :
    (t.flat.valued values).tensor x = (t.valued values).tensor (nestedPorts bits k steps x) := rfl

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzSiteLoad

/-!
# Per-tile descriptor and expanded bounds for the actual subdivided pack

Grouping old cable ends by source address and move is enough to bound all new
equality boxes and their two ends. The incoming data of any old box, including
previously retained history, remains at its actual site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {I : Type*} [Fintype I]
  {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

/-- Source address of each old cable in the product deck group. -/
def sourceAddress (r : SiteRoutes p I d L) (e : p.layout.Edge) : I → Deck (d+1) :=
  reduceMove d (r.origin (p.layout.src e))

/-- Noncharged wires use the empty code, which produces no intermediate equality site. -/
noncomputable def moveCode (r : SiteRoutes p I d L) (e : p.layout.Edge) : Option (allowedMoves I L) :=
  if he : r.active e then some (r.step e he) else none

/-- Endpoint carry of a catalog hop. A dummy code can be charged at its own source. -/
noncomputable def endCarry (d : ℕ) (t : Option (allowedMoves I L) × Fin (hopCount L h)) : I → Deck (d+1) :=
  t.1.elim 1 (fun s => reduceMove d (hopCarry (s,t.2) 1))

omit [Fintype P] in
/-- Each real equality box and its two ends are charged at a true endpoint of the preceding
hop. The terminal hop in the upper bound may contribute an additional record. -/
private theorem equality_load (r : SiteRoutes p I d L) (expanded : Bool) (b : I → Deck (d+1))
    (e : p.layout.Edge) :
    (∑ j : Fin ((r.routes h).interior e), if productAddress d (r.physical h (.inr ⟨e,j⟩)) = b then
      1+2*recordCost expanded (p.layout.width e) else 0) ≤
    3 * ∑ j : Fin (hopCount L h), if r.sourceAddress e * endCarry d (r.moveCode e,j) = b then
      recordCost expanded (p.layout.width e) else 0 := by
  by_cases he : r.active e
  · let n := (r.routes h).interior e
    have hn : n+1 = hopCount L h := by simp [n,routes,he,hopCount]
    let F (i : Fin (hopCount L h)) :=
      if r.sourceAddress e * endCarry d (r.moveCode e,i) = b then recordCost expanded (p.layout.width e) else 0
    have hf (j : Fin n) : productAddress d (r.physical h (.inr ⟨e,j⟩)) =
        r.sourceAddress e * endCarry d (r.moveCode e,(finCongr hn) j.castSucc) := by
      rw [r.physical_equality he,hopAddress]
      simp [moveCode,he,endCarry,sourceAddress]
      rfl
    calc
      _ ≤ ∑ j : Fin n, 3*F (finCongr hn j.castSucc) := by
        apply sum_le_sum
        intro j _
        rw [hf j]
        dsimp only [F]
        split_ifs
        · unfold recordCost; omega
        · simp
      _ ≤ ∑ i : Fin (n+1), 3*F (finCongr hn i) := by rw [Fin.sum_univ_castSucc]; omega
      _ = ∑ i : Fin (hopCount L h), 3*F i := Equiv.sum_comp (finCongr hn) (fun i => 3*F i)
      _ = _ := (mul_sum _ _ _).symm
  · have : IsEmpty (Fin ((r.routes h).interior e)) := Fin.isEmpty_iff.mpr (by simp [routes,he])
    rw [Finset.sum_of_isEmpty]
    exact Nat.zero_le _

/-- The actual `localRecords` for both modes of §6, retaining all old payloads and
histories, satisfies a bound independent of level and pack size. -/
theorem localRecords_subdivided_le (r : SiteRoutes p I d L) (expanded : Bool)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (old : ∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (r.origin v) = a) ≤ M) (b : I → Deck (d+1)) :
    localRecords (p.layout.subdivide (r.routes h)) expanded (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun _ => 0)) (fun v => productAddress d (r.physical h v) = b) ≤
      (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*M := by
  classical
  let w (e : p.layout.Edge) := recordCost expanded (p.layout.width e)
  let rows := sourceRows r.sourceAddress r.moveCode (fun e => (w e : ℝ))
  have hpos := sourceRows_nonneg r.sourceAddress r.moveCode (fun e => Nat.cast_nonneg (w e))
  have hrow (a : I → Deck (d+1)) : sourceMass rows a ≤ (M:ℝ) := by
    rw [show rows = _ by rfl,sourceMass_rows]
    have he : testedWidth w (fun e => r.sourceAddress e = a) ≤ M := by
      apply le_trans _ (old a)
      unfold localRecords
      change testedWidth w (fun e => r.sourceAddress e = a) ≤
        _ + testedWidth w (fun e => r.sourceAddress e = a) + _ + _
      omega
    unfold testedWidth at he
    have he' : (∑ e, if r.sourceAddress e = a then w e else 0) ≤ M := by
      convert! he using 2 with e
      split_ifs <;> rfl
    exact_mod_cast he'
  have hz := slotMass_le_max rows (endCarry (h := h) d) hpos hrow b
  change slotMass (sourceRows r.sourceAddress r.moveCode (fun e => (w e:ℝ))) _ b ≤ _ at hz
  rw [slotMass_rows] at hz
  have hZ : (∑ e, ∑ j : Fin (hopCount L h), if r.sourceAddress e * endCarry d (r.moveCode e,j) = b then
      w e else 0) ≤ Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h))*M := by
    exact_mod_cast hz
  rw [subdivision_records_eq]
  have horig : (fun v => productAddress d (r.physical h (.inl v)) = b) =
      fun v => reduceMove d (r.origin v) = b := by
    funext v
    change (productAddress d (r.site v) = b) = _
    rw [r.address_site]
  rw [horig]
  have hadd := sum_le_sum (s := (univ : Finset p.layout.Edge)) (fun e _ => r.equality_load (h := h) expanded b e)
  rw [← mul_sum] at hadd
  rw [add_mul,one_mul,mul_assoc]
  have final := Nat.add_le_add (old b) (hadd.trans (Nat.mul_le_mul_left 3 hZ))
  convert! final using 2
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPreparedBins

/-!
# Preparing the short segment types and their canonical charts

For a fixed upper bound on all wire lengths, the relative sites determine a
finite list of types valid at every congruence level. We discard types longer
than the common upper bound before choosing a chart. This gives the same
positive scale throughout all the rounds of an epoch, including when the set
of relative sites changes after every profile replacement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Set MeasureTheory Filter Packing
open scoped Topology Classical

variable {D : ℕ}

/-- The catalog radius measures exactly half of the distance between its two lifted endpoints. -/
theorem Catalog.SegmentType.dist_ends {I : Type*} [Fintype I] (s : Catalog.SegmentType I) :
    dist s.ends.1 s.ends.2 = 2*s.radius := by
  change dist (shiftTo s.center _) (shiftTo s.center _) = _
  rw [(shiftTo_isometry s.center).dist_eq,dist_productLine,s.unit,mul_one,
    show -s.radius-s.radius = -(2*s.radius) by ring,abs_neg,abs_of_nonneg (by linarith [s.positive])]

/-- Finite public geometric data chosen for one combining round. No field
coefficients, packet width, fan-in, cover level or profile histogram enter this list. -/
structure PreparedBins (D : ℕ) (S : Finset (HyperbolicHost (Cube D))) (h η : ℝ) where
  /-- Finite ordered type list. -/
  types : Finset (Catalog.SegmentType (Cube D))
  /-- One reserved public type provides an address for inactive cable descriptors. -/
  nonempty : types.Nonempty
  /-- Every prepared type is short at the common scale. -/
  short : ∀ t ∈ types, t.radius ≤ h
  /-- Every actual nonconstant cable of length at most `2h` appears at every level. -/
  represents : ∀ d (x y : SurfaceHost (Cube D) (d+1)),
    Catalog.relative d x ∈ S → Catalog.relative d y ∈ S → x ≠ y → dist x y ≤ 2*h →
    ∃ t ∈ types, Catalog.Realizes x y t.ends
  /-- The canonical chart at each prepared segment type. -/
  chart : ∀ t : types, BinChart D (Framed.relativeWindow (Cube D)) t.val.radius η
  /-- Even boundary representatives use the tie-resolved base tile. -/
  relative : ∀ t b, (chart t).center b ∈ Framed.relativeWindow (Cube D)
  /-- Every actual test is measurable, with Haar-null frontier. -/
  regular : ∀ (t : types) b, MeasurableSet ((chart t).code ⁻¹' {b}) ∧
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val)
      (frontier ((chart t).code ⁻¹' {b})) = 0
  /-- Each signed direction action preserves the ideal bin masses. -/
  invariant : ∀ (t : types) j b,
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val) ((chart t).code ⁻¹' {(chart t).perm j b}) =
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val) ((chart t).code ⁻¹' {b})

/-- One common short scale works for every possible input catalog, even catalogs
arising from a different fan-in or an earlier stage in a physical epoch. -/
theorem exists_preparedBins {η : ℝ} (hη : 0 < η) :
    ∃ hMax > 0, ∀ h ∈ Ioc (0:ℝ) hMax, ∀ S : Finset (HyperbolicHost (Cube D)),
      Nonempty (PreparedBins D S h η) := by
  obtain ⟨hMax,hm,hbins⟩ := exists_binChart_subset (D := D) hη
  refine ⟨hMax,hm,?_⟩
  intro h hh S
  obtain ⟨V,hV,hcatalog⟩ := Catalog.finite_segments S.finite_toSet (2*h)
  let reserved : Catalog.SegmentType (Cube D) :=
    ⟨WithLp.toLp 2 (fun _ => UpperHalfPlane.I),PiLp.single 2 (fun _ => false) (1:ℂ),h,
      by rw [PiLp.norm_single,norm_one],hh.1⟩
  let V' := hV.toFinset.filter (fun t => t.radius ≤ h)
  let T := insert reserved V'
  have hshort (t) (ht : t ∈ T) : t.radius ≤ h := by
    rcases Finset.mem_insert.mp ht with he | he
    · subst t; exact le_rfl
    · exact (Finset.mem_filter.mp he).2
  let c₀ : HyperbolicHost (Cube D) := WithLp.toLp 2
    (fun _ => gammaSL 1 (toBaseTile UpperHalfPlane.I) • UpperHalfPlane.I)
  have hc₀ : c₀ ∈ Framed.relativeWindow (Cube D) := fun _ => toBaseTile_mem UpperHalfPlane.I
  have test (t : T) := hbins t.val.radius ⟨t.val.positive,(hshort t.val t.property).trans hh.2⟩
    (productPositions (Cube D)) (Framed.speed t.val) (Framed.window (Cube D)) Framed.window_compact
    (Framed.relativeWindow (Cube D)) Framed.relativeWindow_subset c₀ t.val.direction t.val.unit
  choose charts spec using test
  refine ⟨⟨T,Finset.insert_nonempty _ _,hshort,?_,charts,?_,fun t => (spec t).2.1,fun t => (spec t).2.2⟩⟩
  swap
  · intro t b
    rcases (spec t).1 b with hm | he
    · exact hm
    · simpa only [he] using hc₀
  intro d x y hx hy hne hxy
  obtain ⟨t,ht,hr⟩ := hcatalog d x y hx hy hne hxy
  have he := hr.choose_spec.2.2
  rw [t.dist_ends] at he
  exact ⟨t,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr ht,by linarith⟩),hr⟩

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The positive minimum length used to bound the midpoint bit concentration exists
also when the prepared catalog is empty. -/
theorem PreparedBins.exists_minLength : ∃ δ > 0, ∀ t : B.types, δ ≤ 2*t.val.radius := by
  by_cases hn : Nonempty B.types
  · let U := B.types.image (fun t => 2*t.radius)
    have hu : U.Nonempty := (show B.types.Nonempty from ⟨hn.some.val,hn.some.property⟩).image _
    refine ⟨U.min' hu,?_,fun t => Finset.min'_le _ _ (Finset.mem_image_of_mem _ t.property)⟩
    obtain ⟨t,_,he⟩ := Finset.mem_image.mp (U.min'_mem hu)
    rw [←he]; linarith [t.positive]
  · exact ⟨1,zero_lt_one,fun t => (hn ⟨t⟩).elim⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenFramedEndpoints

/-!
# Signed slots and true quotient lengths for sampled packs

The measured direction bin uses `true` for the negative end of the geodesic.
After decoding its tile shift and relative direction, both resulting points
are exactly the old slots moved by the whole-pack sample. On sufficiently
deep surfaces the common short length is preserved exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Crossing Hecke Set
open scoped Classical

variable {D d n : ℕ} {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem productLine_neg (v : PiLp 2 (fun _ : I => ℂ)) (t : ℝ) :
    productLine (-v) t = productLine v (-t) := by
  ext1 i
  change tangentLine (unitDirection (-(v i))) (t * ‖-(v i)‖) =
    tangentLine (unitDirection (v i)) ((-t)*‖v i‖)
  by_cases h : v i = 0
  · simp [h,tangentLine]
  · simp [tangentLine,unitDirection,h,neg_mul,smul_neg,neg_smul]

/-- Projection at the specified absolute output tile. -/
noncomputable def tileProject (t : I → Deck d) (x : HyperbolicHost I) : SurfaceHost I d :=
  productProjection d (translatePoint (deckRep t) x)

/-- Installing a lifted pattern cannot increase distances in the quotient. -/
theorem tileProject_nonexpanding (t : I → Deck d) (x y : HyperbolicHost I) :
    dist (tileProject t x) (tileProject t y) ≤ dist x y :=
  (productProjection_dist_le _ _ _).trans_eq ((translatePoint_isometry _).dist_eq _ _)

/-- The data supplied to the canonical placement construction for a moved cable. -/
noncomputable def record {S : Type} (s : Catalog.SegmentType (Cube D)) (kind : S)
    (b : Cube D → gamma 1) (sample : PackSample (lattice 1) elliptic (Cube D) d n) :
    CanonicalPlacement.Segment (Cube D → Deck d) S (relativeWindow (Cube D)) where
  tile := shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1)
  kind := kind
  center := (configuration s b sample.1 sample.2.1).1
  direction := (configuration s b sample.1 sample.2.1).2
  mem := configuration_center s b sample.1 sample.2.1
  norm := configuration_unit s b sample.1 sample.2.1

/-- The point read from either signed slot of the sampled segment is exactly
the point obtained by moving its corresponding input endpoint. -/
theorem projects {S : Type} (s : Catalog.SegmentType (Cube D)) (kind : S)
    (b : Cube D → gamma 1) (sample : PackSample (lattice 1) elliptic (Cube D) d n) (neg : Bool) :
    let y := record s kind b sample
    tileProject y.tile (endpoint y.center y.direction s.radius neg) =
      sampleMove sample (productProjection _ (translatePoint b (if neg then s.ends.1 else s.ends.2))) := by
  intro y
  cases neg with
  | false => exact (projects_line s b sample s.radius).symm
  | true =>
    change tileProject y.tile (shiftTo y.center (productLine (-y.direction) s.radius)) = _
    rw [productLine_neg]
    exact (projects_line s b sample (-s.radius)).symm

/-- On deep levels the actual distance between the moved quotient endpoints equals
the length measured in the lifted segment catalog, uniformly in every listed motion. -/
theorem eventually_length (R : ℝ) (hR : 0 ≤ R) :
    ∃ l, ∀ d ≥ l, ∀ n (s : Catalog.SegmentType I) (b : I → gamma 1)
      (sample : PackSample (lattice 1) elliptic I d n), 2*s.radius ≤ R →
      dist (sampleMove sample (productProjection _ (translatePoint b s.ends.1)))
        (sampleMove sample (productProjection _ (translatePoint b s.ends.2))) = 2*s.radius := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) R
  refine ⟨l,?_⟩
  intro d hd n s b sample hr
  let c := configuration s b sample.1 sample.2.1
  let a := deckRep (shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1))
  let pos (t : ℝ) := translatePoint a (shiftTo c.1 (productLine c.2 t))
  have hdist : dist (pos (-s.radius)) (pos s.radius) = 2*s.radius := by
    rw [show dist (pos (-s.radius)) (pos s.radius) =
      dist (productLine c.2 (-s.radius)) (productLine c.2 s.radius) by
        unfold pos; rw [(translatePoint_isometry a).dist_eq,(shiftTo_isometry c.1).dist_eq]]
    rw [dist_productLine,configuration_unit,mul_one,show -s.radius-s.radius = -(2*s.radius) by ring,
      abs_neg,abs_of_nonneg (by linarith [s.positive])]
  have hnear : pos s.radius ∈ Metric.closedBall (pos (-s.radius)) R := by
    change dist (pos s.radius) (pos (-s.radius)) ≤ R
    rw [dist_comm,hdist]; exact hr
  have hs := (hl d hd (pos (-s.radius))).dist_eq
    ⟨pos (-s.radius),Metric.mem_closedBall_self hR⟩ ⟨pos s.radius,hnear⟩
  change dist (productProjection d (pos (-s.radius))) (productProjection d (pos s.radius)) =
    dist (pos (-s.radius)) (pos s.radius) at hs
  change dist (sampleMove sample (productProjection _ (translatePoint b (shiftTo s.center (productLine s.direction (-s.radius))))))
    (sampleMove sample (productProjection _ (translatePoint b (shiftTo s.center (productLine s.direction s.radius))))) = _
  rw [projects_line,projects_line]
  exact hs.trans hdist

/-- Public numbering of the finite Hecke candidate list, prepared independently of the seed charts. -/
noncomputable def sampleNames (I : Type*) [Fintype I] (n : ℕ) :
    (Equiv.Perm I × ProductSample (lattice 1) elliptic I n) ≃
      Fin (Fintype.card (Equiv.Perm I × ProductSample (lattice 1) elliptic I n)) :=
  Fintype.equivFin _

/-- A finite catalog of moves used by the iteration depends only on the word cutoff
and the seed table, independently of the level at which the moves are applied. -/
noncomputable def samplePattern (I : Type*) [Fintype I] (D n bins : ℕ) (chart : Fin bins → SeedChart I D) :
    Catalog.Pattern I D := by
  classical
  let M := Equiv.Perm I × ProductSample (lattice 1) elliptic I n
  let e := sampleNames I n
  exact
    { moves := Fintype.card M
      depth := n
      perm := fun m => (e.symm m).1
      matrix := fun m => wordMatrix (e.symm m).2
      clears := fun m => wordMatrix_clears (e.symm m).2
      bins := bins
      chart := chart }

/-- Identify the catalog entry for the chosen permutation and words, leaving the
variable final deck translation outside the finite pattern. -/
theorem samplePattern_move (D bins : ℕ) (chart : Fin bins → SeedChart I D)
    (s : PackSample (lattice 1) elliptic I d n) :
    ∃ j : Fin (samplePattern I D n bins chart).moves, ∀ x : HyperbolicHost I,
      sampleMove s (productProjection _ x) = productProjection d
        (translatePoint (deckRep s.2.2) (Catalog.motion ((samplePattern I D n bins chart).perm j)
          ((samplePattern I D n bins chart).matrix j) x)) := by
  let e := sampleNames I n
  refine ⟨e (s.1,s.2.1),?_⟩
  intro x
  simp only [samplePattern,e,Equiv.symm_apply_apply]
  exact sampleMove_projection s x

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenWireCap

/-!
# The small wire-length cap is invariant across shortening rounds

The distance between the spatial chart and the corresponding geodesic at
radius `r` is at most `r` times the tangent norm. Thus the endpoint hook
and each interior cable stay within the old cap `2h` whenever the canonical
half-lengths lie in `[0,h]`. This same scale can be fixed before the epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Catalog CombiningStep
open scoped Classical

variable {I : Type*} [Fintype I]

/-- At every nonnegative radius, the chart-to-geodesic discrepancy costs
at most the radius times the full product tangent norm. -/
theorem product_hook_le_radius {r : ℝ} (hr : 0 ≤ r) (v : PiLp 2 (fun _ : I => ℂ)) :
    dist (productChart (r • v)) (productLine v r) ≤ r * ‖v‖ := by
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hr (norm_nonneg _)), host_dist_sq, mul_pow,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ dist_nonneg
  have hi : 0 ≤ r * ‖v i‖ := mul_nonneg hr (norm_nonneg _)
  have hpt : (r * ‖v i‖) • unitDirection (v i) = r • v i := by
    rw [mul_smul, norm_smul_unitDirection]
  change dist (tangentChart (r • v i)) (tangentLine (unitDirection (v i)) (r * ‖v i‖)) ≤ _
  rw [← hpt,tangentChart_hook _ (unitDirection_norm _) hi]
  exact sub_le_self _ (Real.arsinh_nonneg_iff.mpr hi)

variable {D : ℕ}

/-- Two sites in the Euclidean unit ball install at distance at most one
full original segment length. -/
theorem SeedChart.atSite_dist (c : SeedChart I D) (hr : 0 ≤ c.radius)
    {u v : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    dist (c.atSite u) (c.atSite v) ≤ 2*c.radius := by
  unfold atSite
  rw [(shiftTo_isometry c.center).dist_eq]
  refine (productChart_dist_le _ _).trans ?_
  rw [dist_smul₀,c.axes.isometry.dist_eq,Real.norm_eq_abs,abs_of_nonneg hr]
  have hlen : dist u v ≤ 2 := (dist_le_norm_add_norm _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left hlen hr).trans_eq (mul_comm _ _)

/-- Bound the discrepancy at an actual physical terminal. -/
theorem SeedChart.atTerminal_dist (c : SeedChart I D) (hr : 0 ≤ c.radius) (u : Fin D × Bool) :
    dist (c.atTerminal u) (c.atSite (antipodalPosition u)) ≤ c.radius := by
  unfold atTerminal atSite
  rw [(shiftTo_isometry c.center).dist_eq,dist_comm]
  refine (product_hook_le_radius hr _).trans (mul_le_of_le_one_right hr ?_)
  rw [c.axes.norm_map]
  rcases u with ⟨i,b⟩
  cases b <;> simp [antipodalPosition]

variable [NeZero D] {m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}
variable {A : Type} [Fintype A] {Q : Type*} [PseudoMetricSpace Q]

/-- A single cap `2h` is preserved by every actual joint histogram. The
endpoint tolerance can always be narrowed to `min ν 1`, in which case the
hypothesis `η ≤ 4` holds independently of the paid identity. -/
theorem preserved_wire_cap (e : PaidIdentity K D m) (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I Q) {η h : ℝ} (hη : η ≤ 4)
    (fits : g.fits p bin perm positive h η)
    (hret : ∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ 2*h)
    (q : Counts e p bin perm) :
    ∀ c : (physical p bin perm e positive q).Edge, postMask p bin perm e positive q c = true →
      let N := physical p bin perm e positive q
      let z := g.postSites p bin perm e positive q
      dist (z (N.src c)) (z (N.dst c)) ≤ 2*h := by
  let t := SeedIntervals.partition p.layout bin perm m
  let b := SeedIntervals.bundle p.layout bin perm m positive
  let j := SeedIntervals.blocks p.layout bin perm m
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  let up := fun a v => (g.chart a).atSite ((G a).position v)
  let down := fun a v => g.project a (up a v)
  apply t.edge_bound G g.old down (fun c => (bin c.1).isSome)
  · intro c hc; exact hret _ hc
  · intro a u
    rw [← g.projects a u]
    refine (g.nonexpanding a _ _).trans ?_
    let c := g.chart a
    have hterm : (G a).position ((G a).attach u) = antipodalPosition ((b a).terminal u) :=
      e.profile_placedAt (j a) (q a).val ((b a).terminal u)
    change dist (g.lift a u) (c.atSite ((G a).position ((G a).attach u))) ≤ 2*h
    rw [hterm]
    have hnear := fits.2 a u
    have hh := c.atTerminal_dist (fits.1 a).1 ((b a).terminal u)
    have hfrac : (η/4) * c.radius ≤ c.radius :=
      mul_le_of_le_one_left (fits.1 a).1 (by linarith)
    exact (dist_triangle _ (c.atTerminal ((b a).terminal u)) _).trans
      ((add_le_add (hnear.trans hfrac) hh).trans (by linarith only [(fits.1 a).2]))
  · intro a x
    refine (g.nonexpanding a _ _).trans ?_
    exact ((g.chart a).atSite_dist (fits.1 a).1 ((G a).in_ball ((G a).src x)) ((G a).in_ball ((G a).dst x))).trans
      (mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num))

omit [Field K] [Fintype A] in
/-- Tightening the bin and hook tolerances preserves all conditions for the
original savings. -/
theorem CombiningStep.Placement.fits_mono (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I Q) {h h' ν ν' : ℝ}
    (hh : h ≤ h') (hν : ν ≤ ν') (fits : g.fits p bin perm positive h ν) :
    g.fits p bin perm positive h' ν' :=
  ⟨fun a => ⟨(fits.1 a).1, (fits.1 a).2.trans hh⟩, fun a u =>
    (fits.2 a u).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hν (by norm_num))
      (fits.1 a).1)⟩

end Shortening

end BorderVNP
end Computability
end OAI

end
