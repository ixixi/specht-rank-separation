module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0204
public import OAI.Computability.BorderVNP.PlaneProof.S0163
public import OAI.Computability.BorderVNP.PlaneProof.S0132
public import OAI.Computability.BorderVNP.PlaneProof.S0207
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0205
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0028
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0199
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0200
public import OAI.Computability.BorderVNP.PlaneProof.S0123
public import OAI.Computability.BorderVNP.PlaneProof.S0171

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicMovedBin

/-!
# Reading the actual sampled bin from a cable's source tile

A prepared segment type fixes its midpoint tangent frame relative to the
tile of its source endpoint. Its dynamic source tile and the common pack
translation suffice to recover the canonical moved midpoint tile and the
bin of the prepared chart. The emitted frame uses finite tables and deck
arithmetic, with the matrices and the factor permutation fixed by the pack
motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicMovedBin

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Crossing PackMotions Framed
open scoped Classical

variable {q D n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)

/-- Integral representative of the source endpoint's tile, using the joint
lift of the relative segment in each factor. -/
noncomputable def sourceTile (t : B.types) (b : Cube D → gamma 1) (i : Cube D) : gamma 1 :=
  b i * (Catalog.toTile t.val.ends.1 i)⁻¹

/-- At every positive cover depth the source tile is the canonical address
of the projected source point, including tie-resolved boundaries. -/
theorem sourceTile_address (t : B.types) (b : Cube D → gamma 1)
    (l : ℕ) (hl : 0 < l) (i : Cube D) :
    addressAt l hl ((productProjection l (translatePoint b t.val.ends.1)) i) =
      (sourceTile B t b i : Deck l) := by
  cases l with
  | zero => omega
  | succ l =>
    change ((toBaseTile (gammaSL 1 (b i) • t.val.ends.1 i))⁻¹ : Deck (l+1)) = _
    rw [toBaseTile_smul, QuotientGroup.mk_mul, _root_.mul_inv_rev, QuotientGroup.mk_inv, inv_inv]
    rfl

private noncomputable def anchoredFrame (t : B.types) (j : Cube D) : SL :=
  gammaSL 1 (Catalog.toTile t.val.ends.1 j) * frameOfTangent (t.val.center j) (t.val.direction j)

private theorem source_frame (t : B.types) (b : Cube D → gamma 1) (p : Equiv.Perm (Cube D))
    (i : Cube D) :
    gammaSL 1 (sourceTile B t b (p i)) * anchoredFrame B t (p i) = sourceFrame t.val b p i := by
  simp [sourceTile, anchoredFrame, sourceFrame, mul_assoc]

/-- The deck name and relative bin of the exact whole-pack sample for this
oriented segment, prior to serialization into bits. -/
noncomputable def sampleBin {l : ℕ} (t : B.types) (b : Cube D → gamma 1)
    (p : Equiv.Perm (Cube D)) (word : ProductSample (lattice 1) elliptic (Cube D) n)
    (shift : Cube D → Deck l) : (Cube D → Deck l) × B.Bin :=
  (shiftedAddress shift (movedCarry t.val b p word), ⟨t, (B.chart t).code (configuration t.val b p word)⟩)

/-- Canonical tile bits and the one-hot relative bin of a sampled active edge. -/
noncomputable def binWires {l : ℕ} (a : (Cube D → Deck l) × B.Bin) :
    ProductSlots q l ⊕ B.Bin → Bool :=
  Sum.elim (productWires l (a.1 ∘ enum)) (fun u => decide (u=a.2))

private noncomputable def relativeBin (t : B.types) (p : Equiv.Perm (Cube D))
    (u : Fin q → SL) : B.Bin :=
  let z (i : Cube D) := frameCoordinates (u (enum.symm i))
  ⟨t, (B.chart t).code (WithLp.toLp 2 (fun i => (z i).1),
    fromAngles (speed t.val) p (fun i => (z i).2 ^ 2))⟩

/-- One circuit computes the exact moved midpoint tile and relative chart
bin for all segment types, source lifts, and common posttranslations. -/
theorem movedBin_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d →
      ∃ f : VPVNP.VerifierNetwork.Frame
        (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ (t : B.types) (b : Cube D → gamma 1) (shift : Cube D → Deck (d+2*n)),
          f.eval (rowInput t (shift ∘ enum)
            (fun j => (sourceTile B t b (enum j) : Deck (d+2*n+2*n)))) =
          binWires B enum (sampleBin B t b p word shift) := by
  let g (j : Fin q) := wordMatrix word (enum j)
  let perm := (enum.trans p).trans enum.symm
  let rel (t : B.types) (j : Fin q) := anchoredFrame B t (enum j)
  let code (t : B.types) (u : Fin q → SL) (i : B.Bin) := decide (i = relativeBin B enum t p u)
  obtain ⟨C,k,all⟩ := geometricPackRow_frames (T := ↥B.types) (I := B.Bin) (g := g)
    (fun j => wordMatrix_clears word (enum j))
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := all d hd perm rel code
  refine ⟨f, hs, fun t b shift => ?_⟩
  let move (j : Fin q) := gammaSL 1 (shift (enum j)).out *
    (g j * (gammaSL 1 (sourceTile B t b (enum (perm j))) * rel t (perm j)))
  have motion (j) : move j = gammaSL 1 (shift (enum j)).out *
      (wordMatrix word (enum j) * sourceFrame t.val b p (enum j)) := by
    simp only [move, rel, perm, Equiv.trans_apply, Equiv.apply_symm_apply, source_frame, g]
  have tiles (j) : (frameCarry (move j) : Deck (d+2*n)) = (sampleBin B t b p word shift).1 (enum j) := by
    rw [motion, frameCarry_translate, QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rfl
  have frames (i : Cube D) : relativeFrame (move (enum.symm i)) =
      relativeFrame (wordMatrix word i * sourceFrame t.val b p i) := by
    rw [motion, relativeFrame_translate, Equiv.apply_symm_apply]
  have bin : relativeBin B enum t p (fun i => relativeFrame (move i)) = (sampleBin B t b p word shift).2 := by
    dsimp only [relativeBin, sampleBin]
    simp only [frames]
    rfl
  have hactual := he t (fun j => (shift (enum j)).out) (fun j => sourceTile B t b (enum j))
  simp only [QuotientGroup.out_eq'] at hactual
  rw [show shift ∘ enum = (fun j => shift (enum j)) from rfl, hactual]
  funext o
  cases o with
  | inl j =>
    change deckWires _ (frameCarry (move j.1) : Deck _) j.2 = _
    rw [tiles]
    rfl
  | inr i =>
    change decide (i = relativeBin B enum t p (fun j => relativeFrame (move j))) =
      decide (i = (sampleBin B t b p word shift).2)
    rw [bin]

/-- For an active physical cable the chart bin and midpoint tile computed
from its prepared type and lift are exactly the geometric sample tag. -/
theorem sampleBin_eq_tag {copies depth : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)
    (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) depth n) :
    B.tag (d := depth) input active kind lift w.1 s w.2.val =
      some (sampleBin B (kind w) (lift w) s.1 s.2.1 s.2.2) := by
  simp only [PreparedBins.tag, sampledBin, dite_eq_left w.2.property]
  rfl

/-- The public tile address of an actual source site is the deck reduction
of the prepared segment's source lift. -/
theorem label_source_address {copies l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (L : PreparedBins.Labels B input active sites) (w : Active input active) (hl : 0 < l) :
    (fun j => addressAt l hl ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j))) =
      (fun j => (sourceTile B (L.kind w) (L.lift w) (enum j) : Deck l)) := by
  rw [← L.src w]
  exact funext (fun j => sourceTile_address B (L.kind w) (L.lift w) l hl (enum j))

/-- At a physical old cable row, the source address comes directly from
the placed source site. The resulting output bits encode precisely the
actual sampled tag for that edge. -/
theorem activeMovedBin_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d),
      ∃ f : VPVNP.VerifierNetwork.Frame
        (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
          (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (w : Active input active)
          (shift : Cube D → Deck (d+2*n)),
          ∃ a : (Cube D → Deck (d+2*n)) × B.Bin,
            B.tag (d := d+2*n) input active L.kind L.lift w.1 (p,word,shift) w.2.val = some a ∧
            f.eval (rowInput (L.kind w) (shift ∘ enum) (fun j => addressAt _ (by omega)
              ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j)))) = binWires B enum a := by
  obtain ⟨C,k,H⟩ := movedBin_frames B enum p word
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := H d hd
  refine ⟨f,hs,fun input active sites L w shift => ?_⟩
  refine ⟨sampleBin B (L.kind w) (L.lift w) p word shift,
    sampleBin_eq_tag B input active L.kind L.lift w (p,word,shift), ?_⟩
  rw [label_source_address B enum input active sites L w]
  exact he _ _ _

end Shortening.PublicMovedBin

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection

/-! # Forgetting auxiliary state in a physical histogram tree

A projection retains the actual local branch index at each child tuple. Its
recursive action on a history applies those branch equivalences at each node.
Thus profiles leading to the same physical pack retain their separate indices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

variable {k b : ℕ} {X A : ℕ → Type*}

/-- A map of adaptive states with exact correspondence of the local branches
and the physical state saved at each branch. -/
structure Projection (R : System k b X) (S : System k b A) where
  /-- Physical state carried by the decorated state. -/
  physical : ∀ n, X n → A n
  /-- Local branch correspondence before saving. -/
  branch : ∀ n (hn : n < b) (c : Fin k → X n),
    (R.choose n hn c).Index ≃ (S.choose n hn (physical n ∘ c)).Index
  /-- Forgetting the decoration commutes with this actual successor. -/
  successor : ∀ n hn c q, physical (n+1) ((R.choose n hn c).term q) =
    (S.choose n hn (physical n ∘ c)).term (branch n hn c q)

namespace Projection

variable {R : System k b X} {S : System k b A} (p : Projection R S)

/-- Forget auxiliary data on the bottom inputs of the same tree. -/
def leaves : (n : ℕ) → Leaves k (X 0) n → Leaves k (A 0) n
  | 0, a => p.physical 0 a
  | n+1, a => fun i => leaves n (a i)

/-- Correspondence of two history enumerations and the resulting physical states. -/
structure History (n : ℕ) (hn : n ≤ b) (x : Leaves k (X 0) n) (a : Leaves k (A 0) n) where
  /-- Map of branch histories. -/
  index : (R.histories n hn x).Index ≃ (S.histories n hn a).Index
  /-- Projected stored state on each particular history. -/
  root : ∀ q, p.physical n (state n hn x q) = state n hn a (index q)

private def castBranch (S : System k b A) {n : ℕ} (hn : n < b) {a a' : Fin k → A n}
    (h : a = a') : (S.choose n hn a).Index ≃ (S.choose n hn a').Index := h ▸ Equiv.refl _

private theorem castBranch_term (S : System k b A) {n : ℕ} (hn : n < b) {a a' : Fin k → A n}
    (h : a = a') (q : (S.choose n hn a).Index) :
    (S.choose n hn a).term q = (S.choose n hn a').term (castBranch S hn h q) := by
  subst a'; rfl

/-- Canonical recursive map. Every child history is mapped separately, then
the specified local correspondence acts on its chosen root histogram. -/
def histories : (n : ℕ) → (hn : n ≤ b) → (x : Leaves k (X 0) n) → p.History n hn x (p.leaves n x)
  | 0, _, _ => ⟨Equiv.refl _, fun _ => rfl⟩
  | n+1, hn, x => by
    have lower : n ≤ b := by omega
    have stage : n < b := by omega
    let child (i : Fin k) := histories n lower (x i)
    let children := Equiv.piCongrRight fun i => (child i).index
    let input (c : ∀ i, (R.histories n lower (x i)).Index) :=
      fun i => state (S := R) n lower (x i) (c i)
    let target (c : ∀ i, (S.histories n lower (p.leaves n (x i))).Index) :=
      fun i => state (S := S) n lower (p.leaves n (x i)) (c i)
    have agree (c) : p.physical n ∘ input c = target (children c) := funext fun i => (child i).root (c i)
    let fiber (c) := (p.branch n stage (input c)).trans (castBranch S stage (agree c))
    refine ⟨Equiv.sigmaCongr (β₁ := fun c => (R.choose n stage (input c)).Index)
      (β₂ := fun c => (S.choose n stage (target c)).Index) children fiber,?_⟩
    rintro ⟨c,q⟩
    exact (p.successor n stage (input c) q).trans (castBranch_term S stage (agree c) _)

/-- Projection acts on the genuine row-major flat leaves without reordering. -/
theorem leaves_flat (n : ℕ) (x : Fin (k^n) → X 0) :
    p.leaves n (leavesEquiv k _ n x) = leavesEquiv k _ n (p.physical 0 ∘ x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun i => ih (fun j => x (copyIndex k n (i,j)))

/-- Map all branch choices at the given decorated flat inputs to the actual
physical histories on their specified projections. -/
def flat (x : Fin (k^b) → X 0) (a : Fin (k^b) → A 0) (start : ∀ i, p.physical 0 (x i) = a i) :
    p.History b le_rfl (leavesEquiv k _ b x) (leavesEquiv k _ b a) := by
  have he := (p.leaves_flat b x).trans (congrArg (leavesEquiv k _ b) (funext start))
  exact he ▸ p.histories b le_rfl (leavesEquiv k _ b x)

/-- The bounded machine forgets only its capacity proof. Its local profile
correspondence is literally the identity at every child tuple. -/
def capacity (S : System k b A) (good : ∀ n, A n → Prop) (closed : Capacity.Closed S good) :
    Projection (Capacity.restrict S good closed) S where
  physical _ := Subtype.val
  branch _ _ _ := Equiv.refl _
  successor _ _ _ _ := rfl

end Projection
end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPayloadBound

/-! # Scalar occurrence counts carried by the physical box records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing
open scoped BigOperators Classical

variable {D : ℕ} {P Param Gadget : Type*} {bits : P → ℕ} {N M : Network D P bits}

/-- The physical expanded payload at this box accounts for every scalar
occurrence at any assignment of its local wires and external inputs. -/
def PayloadBound (tags : N.Tables (Entry Param Gadget)) (payload : N.Site → ℕ) : Prop :=
  ∀ v z x g, (counters (tags v z x)).2 g ≤ payload v

/-- Moving a box and its payload through the same actual storage bijection
preserves the occurrence bound for all local choices. -/
theorem PayloadBound.stored {tags : N.Tables (Entry Param Gadget)} {payload : N.Site → ℕ}
    (h : PayloadBound tags payload) (save : Storage N M) :
    PayloadBound (save.tables tags) (payload ∘ save.site.symm) := fun v _ _ g => h (save.site.symm v) _ _ g

/-- A tag table with no scalar entries fits the zero initial scalar payload. -/
theorem PayloadBound.of_zero (tags : N.Tables (Entry Param Gadget))
    (h : ∀ v z x, (counters (tags v z x)).2 = 0) : PayloadBound tags (fun _ => 0) := by
  intro v z x g
  rw [h]
  rfl

namespace PowerWords

variable {b : ℕ} {Team Extra : Type*} [Fintype Team] [Fintype Param] [Fintype Extra]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N) (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

/-- Summing the owners' scalar subtotals counts every host box and each
additional cube site once, for any selector-dependent assignment of owners. -/
theorem counts_le_payload {payload : N.Site → ℕ} (h : PayloadBound tags payload)
    (single : ∀ i g, (counters (extra i)).2 g ≤ 1) (g : Gadget) :
    (∑ t, (words.localTally edges ports extra owner).counts t g) ≤
      (∑ v, payload v) + Fintype.card Extra := by
  let val := fun i : N.Site ⊕ Extra =>
    (counters (i.elim (fun v => tags v (edges v) (ports v)) extra)).2 g
  change (∑ t, ∑ i : {i : N.Site ⊕ Extra // owner i = t}, val i.val) ≤ _
  rw [Fintype.sum_fiberwise owner val,Fintype.sum_sum_type]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun v _ => h v _ _ g
  · change (∑ i : Extra, (counters (extra i)).2 g) ≤ Fintype.card Extra
    calc
      _ ≤ ∑ _ : Extra, (1 : ℕ) := Finset.sum_le_sum fun i _ => single i g
      _ = _ := by simp

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewScale

/-! # Exterior interval widths for the actual initial product cover

For the team count and initial depth chosen in §7.1, a consecutive site
block fits inside either the literal or a single physical exterior field.
The threshold is uniform over every positive processor count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Filter Packing TeamScales Crossing
open scoped Classical

variable (I : Type) [Fintype I] [Nonempty I]

private theorem eventually_blockWidth (e : ℝ) (he : 1/10 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      blockWidth (r*n) V ≤ width n e := by
  let F := CoverScale.factor I
  have hF : 0 < (F : ℝ) := by exact_mod_cast (zero_lt_one.trans (CoverScale.one_lt_factor I))
  have hslack := eventually_le_rounded_width he (by linarith) (show (0 : ℝ) < 1 by norm_num) (F : ℝ)
  have hbase := eventually_rpow_gap (show (0 : ℝ) < 9/10 by norm_num) (CoverScale.sites I 1 : ℝ)
  filter_upwards [hslack,hbase,eventually_ge_atTop 1] with n hw hb hn
  simp only [one_mul] at hw
  simp only [Real.rpow_zero,mul_one] at hb
  intro r hr V
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hb' := hb.trans (le_mul_of_one_le_left (Real.rpow_nonneg hn'.le _) hr')
  have hv := (CoverScale.initial_sites I hb').1
  change (r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F < (V : ℝ) at hv
  have hV : 0 < V := Fintype.card_pos
  apply (ceilDiv_le_iff_le_mul hV).mpr
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_mul]
  calc
    (r : ℝ)*n = ((r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F) * ((F : ℝ)*(n : ℝ)^(1/10 : ℝ)) := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      field_simp
      rw [← Real.rpow_add hn']
      norm_num
    _ ≤ (V : ℝ)*(width n e : ℝ) := mul_le_mul hv.le hw (by positivity) (by positivity)

/-- Uniform site-block hypotheses for the exact ceiling allocation, for either
all processor slots or any positive retained prefix no larger than `r*n`. -/
theorem eventually_block_fields {α τ : ℝ} {K : ℕ} (hα : 0 < α) (hα' : α < 1/1000)
    (hτ : 0 ≤ τ) (hτ' : τ < α/100) (hK : 1 ≤ K) (fan : τ * Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ slots : ℕ, 0 < slots → slots ≤ r*n →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let g := blockWidth slots V
      0 < g ∧ slots ≤ V*g ∧ g ≤ literal α n ∧ g ≤ link (τ/5) (teams α τ K n) n := by
  have hlit := eventually_blockWidth I (1-α/3) (by linarith)
  have hext := eventually_blockWidth I (1-τ/5-2*α) (by linarith)
  have ht := eventually_many_teams hα τ hK 1
  filter_upwards [hlit,hext,ht,eventually_ge_atTop 1] with n h₁ h₂ ht hn
  intro r hr slots hs hslots V g
  have hv : 0 < V := Fintype.card_pos
  have hroom : slots ≤ V*g := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hg : 0 < g := by
    by_contra! hz
    rw [Nat.le_zero.mp hz,mul_zero] at hroom
    omega
  have htotal : r*n ≤ V*blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hmono : g ≤ blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mpr (hslots.trans htotal)
  refine ⟨hg,hroom,hmono.trans (h₁ r hr),?_⟩
  exact hmono.trans ((h₂ r hr).trans (link_lower hn ht (teams_le hK hn hτ fan)))

/-- Exterior field widths from the manuscript's floor division automatically
meet the per-team incidence bound used in the sewn intercell estimate. -/
theorem physical_exterior_le (ξ : ℝ) (R r n : ℕ) :
    r*R*link ξ (R+1) n ≤ exterior ξ r n := by
  simpa only [exterior,Nat.add_sub_cancel,Nat.mul_assoc] using
    Nat.mul_le_mul_left r (exterior_links_le ξ (R+1) n)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPaidInstall

/-! # The installed public directory supplies the actual paid-site fragment

The stable site row supplies the staging offset and merged box ID. For each
incident bundle the endpoint pass chooses an end belonging to the site,
including at a loop. Therefore the full serialized record list generated
by the public stage is the list verified by the private physical-site proof.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint CellAddressPhysical CellAddressCircuit CellAddresses ParseBatchSort VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0188 (paidReference)
open scoped Classical

private theorem ownerBase {D edges ports : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (edgeID : N.Edge ↪ Fin edges) (portID : P ↪ Fin ports)
    (aux : N.Site → ℕ) (v : N.Site) (z : {z : N.Edge // N.src z = v ∨ N.dst z = v})
    (name : N.Edge) (hn : z.val = name) (side : Bool) (h : (if side then N.src name else N.dst name) = v) :
    (if side then wireBase N cell (cell (N.src name)) edgeID portID aux ⟨N.src name,rfl⟩ ⟨name,.inl rfl⟩
      else wireBase N cell (cell (N.dst name)) edgeID portID aux ⟨N.dst name,rfl⟩ ⟨name,.inr rfl⟩) =
        wireBase N cell (cell v) edgeID portID aux ⟨v,rfl⟩ z := by
  subst name
  rcases z with ⟨z,hz⟩
  cases side <;> dsimp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> subst v <;> rfl

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev N := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
    (seed : S ↪ Fin n) (portID : P ↪ Fin u) (cell : (N e p bin perm positive first q).Site → Fin C)
    (aux : (N e p bin perm positive first q).Site → ℕ)
    {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))
    (ids : Frame σ (Fin (siteCapacity e s n) × Fin w)) {x : σ → Bool}
    (rep : Represents (N e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
      (outputRows e p bin perm positive first q oldEdge seed) portID F x)
    (fit : ∀ c, let G := N e p bin perm positive first q
      guessedSize G cell c + siteSize G cell c aux + suppliedSize G cell c < 2^w)

include rep fit in
/-- Each actual operand of the canonical paid-site cable-base array is the
corresponding output of the installed geometry/address frame. -/
theorem installed_paidBase (t : S) (a : Fin e.count) (v : (e.net a).Site)
    (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    rawWord e seed s k counts (CellAddressViews.frame F) ids x t
      (.inr ⟨.inr (.inr ⟨a,v⟩),some (some r)⟩) =
      bases e p bin perm positive first q t a v cell (outputRows e p bin perm positive first q oldEdge seed) portID aux r := by
  let V : TemplateSite e := .inr (.inr ⟨a,v⟩)
  let G := N e p bin perm positive first q
  let here : G.Site := .inr ⟨t,V⟩
  let B := PaidBox.Bundle (e.net a) v
  let code (z : B) : TemplateEdge e × Bool := match z with
    | .inl z => (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
    | .inr u => (.inr (.inl (a,u.val)),false)
  let z := (Fintype.equivFin B).symm r
  let E := cable e p bin perm positive first q t a v z
  have href : reference e V r = some (code z) := by
    change paidReference e a v z = some (code z)
    cases z <;> rfl
  have hz : E.val = .inr (.inr ⟨t,(code z).1⟩) := by change (cable _ _ _ _ _ _ _ _ _ _ z).val = _; cases z <;> rfl
  have hs := reference_site e p bin perm positive first q t V r (code z).1 (code z).2 href
  have he := installed_endpoint_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t V r
    (code z).1 (code z).2 href
  rw [install_value] at he
  rw [he]
  change (if (code z).2 then wireBase G cell _ _ portID aux _ _ else wireBase G cell _ _ portID aux _ _) = _
  exact ownerBase G cell (outputRows e p bin perm positive first q oldEdge seed) portID aux here E
    (.inr (.inr ⟨t,(code z).1⟩)) hz (code z).2 hs

include rep fit in
/-- The frozen public packet generator produces exactly the private paid fragment at
the site offset, box-ID frame output, public count word, and shared cable bases. -/
theorem emitted_fragment (t : S) (a : Fin e.count) (v : (e.net a).Site)
    (hc : value (fun b => counts.eval x (t,some a,b)) = (q t).val a)
    (boxes : List (List CellSparse.Factor)) :
    let G := N e p bin perm positive first q
    let V : TemplateSite e := .inr (.inr ⟨a,v⟩)
    let here : G.Site := .inr ⟨t,V⟩
    let raw := rawWord e seed s k counts (CellAddressViews.frame F) ids x t
    let off := siteBase G cell (cell here) (siteRows e p oldSite seed) aux ⟨here,rfl⟩
    let id := value (fun b => ids.eval x (siteSlot e s (seed t) V,b))
    let physical := bases e p bin perm positive first q t a v cell (outputRows e p bin perm positive first q oldEdge seed) portID aux
    emitted e first raw V = (PaidBinding.fragment (PaidBox.widths (e.net a) v) ((q t).val a) off id physical boxes).records := by
  intro G V here raw off id physical
  have hs := installed_site_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t V
  rw [install_value] at hs
  have fields : (fun i : Operands e V => word e raw (pin e V i)) =
      PaidBinding.fields (PaidBox.widths (e.net a) v) ((q t).val a) off id physical := by
    funext i
    rcases i with _ | _ | h | r
    · exact hs
    · rfl
    · exact congrArg (fun c => PaidBox.header (PaidBox.widths (e.net a) v) c h) hc
    · exact installed_paidBase e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t a v r
  change (BankPacket.Paid.rows _).map (BankPacket.RecordCode.read (fun i : Operands e V => word e raw (pin e V i))) = _
  rw [fields]
  rfl

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPipeline

/-! # End-to-end packet stage on the public geometry directory

The preceding public passes expose the checked count fields and successor
directory. This stage resolves the actual shared/supplied word starts, computes
merged box numbers from the per-site box counts, and emits every tagged sparse
seed-site packet. The earlier gates and the branch-validity wire are shared.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening.StaticRows CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) {S : Type*} [Fintype S]
variable {n u C d k w : ℕ} (seed : S ↪ Fin n) (oldSites oldEdges : ℕ)
variable {τ σ : Type*} [Fintype τ] [Fintype σ]
variable (F : Fields (siteCapacity e oldSites n) (edgeCapacity e oldEdges n) u C d k w τ)
variable (boxCount : Fin (siteCapacity e oldSites n) → Fin w → τ)

private def boxPins (i : BankBoxOrdinal.Input (siteCapacity e oldSites n) k w) : τ :=
  i.2.elim (F.owner i.1) (boxCount i.1)

/-- Exclusive owner-bucket box prefix on the actual successor directory, with the
same site cells as the physical wire/staging address pass. -/
noncomputable def directoryIDs : Frame τ (Fin (siteCapacity e oldSites n) × Fin w) :=
  (BankBoxOrdinal.frame _ _ _).subst (Frame.initial (boxPins e oldSites oldEdges F boxCount))

set_option maxHeartbeats 1000000 in
/-- The first box of a site is exactly the box selected by its merged directory ID.
This also covers inherited sites with several entries and sites contributing an empty list. -/
theorem directory_get {α : Type*} (x : τ → Bool) (boxes : Fin (siteCapacity e oldSites n) → List α)
    (hcount : ∀ v, value (x ∘ boxCount v) = (boxes v).length)
    (room : ∀ c, (BankBoxOrdinal.table (fun v => value (x ∘ F.owner v)) boxes c).length < 2^w)
    (v : Fin (siteCapacity e oldSites n)) (j : Fin (boxes v).length) (default : α) :
    (BankBoxOrdinal.table (fun v => value (x ∘ F.owner v)) boxes (value (x ∘ F.owner v))).getD
      (value (fun b => (directoryIDs e oldSites oldEdges F boxCount).eval x (v,b))+j.val) default =
      (boxes v).get j := by
  let z := (Frame.initial (boxPins e oldSites oldEdges F boxCount)).eval x
  have ho (v) : BankBoxOrdinal.ownerWord z v = value (x ∘ F.owner v) := by
    simp [BankBoxOrdinal.ownerWord,z,boxPins,Function.comp_def]
  have hc (v) : BankBoxOrdinal.countWord z v = (boxes v).length := by
    simpa [BankBoxOrdinal.countWord,z,boxPins,Function.comp_def] using hcount v
  have hv : (fun b => (directoryIDs e oldSites oldEdges F boxCount).eval x (v,b)) =
      (fun b => (BankBoxOrdinal.frame (siteCapacity e oldSites n) k w).eval z (v,b)) :=
    funext fun b => Frame.subst_eval _ _ x (v,b)
  rw [hv]
  exact BankBoxOrdinal.frame_getD z _ boxes ho hc room v j default

variable (countPin : S × Option (Fin e.count) × Fin w → τ)

/-- Actual raw word values at all installed locations on the successor's public bits. -/
noncomputable def directoryRaw (x : τ → Bool) (s : S) : Raw e → ℕ :=
  rawWord e seed oldSites oldEdges (Frame.initial countPin) (CellAddressViews.frame F)
    (directoryIDs e oldSites oldEdges F boxCount) x s

/-- Complete fixed seed-site packet stage, including the branch-validity return wire.
The polynomial bounds of the cell address, box scan and packet arithmetic phases are
charged once in addition to the previous public directory frame. -/
theorem pipeline (first : Fin D × Bool) (prior : Frame σ τ) (valid : τ) :
    ∃ f : Frame σ ((S × Output e first × Fin w) ⊕ Unit),
      f.size ≤ prior.size + (CellAddressViews.frame F).size +
        (2+2*(siteCapacity e oldSites n+1)*BankBoxOrdinal.laneCost (Nat.clog 2 (siteCapacity e oldSites n)) k w) +
        4 + Fintype.card S * ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      (∀ x, f.eval x (.inr ()) = prior.eval x valid) ∧
      ∀ x s, let raw := directoryRaw e seed oldSites oldEdges F boxCount countPin (prior.eval x) s
        Fits e w raw → ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (.inl (s,z,j))) =
          (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  obtain ⟨pack,hsize,hpacket⟩ := installed_packets e seed oldSites oldEdges (Frame.initial countPin)
    (CellAddressViews.frame F) (directoryIDs e oldSites oldEdges F boxCount) first
  let flag : Frame τ Unit := Frame.initial (fun _ => valid)
  let full := (Crossing.parallelFrame pack flag).subst prior
  refine ⟨full,?_,fun x => by simp [full,flag],?_⟩
  · have hs := BankBoxOrdinal.frame_size (siteCapacity e oldSites n) k w
    simp only [Frame.initial_size,zero_add,directoryIDs,Frame.subst_size] at hsize
    simp only [full,flag,Frame.subst_size,Crossing.parallelFrame_size,Frame.initial_size,add_zero]
    omega
  · intro x s raw hfit z hword
    have h := hpacket (prior.eval x) s hfit z hword
    simp only [full,Frame.subst_eval,Crossing.parallelFrame_eval_inl]
    dsimp only [raw,directoryRaw]
    exact h

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FinitePrewireOuter

/-! # Physical equality fanout and zero clamps for an arbitrary input bit network

The outer tensor has one visible terminal for each retained field slot and one
joining terminal per original query bit. Each private interior edge name is one
summed Boolean index. A degree-two test at each joining terminal installs its
literal clamp or its equality to the corresponding public or interior wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch
open scoped BigOperators Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (f : X → (Y ⊕ I) ⊕ Bool)

/-- The join bit and its source. For a clamp the second incidence is unused by
the truth table and uses the join bit's existing equality chain. -/
def operand (x : X) (j : Fin 2) : (Y ⊕ X) ⊕ I :=
  if j = 0 then .inl (.inr x) else
    match f x with
    | .inl (.inl y) => .inl (.inl y)
    | .inl (.inr e) => .inr e
    | .inr _ => .inl (.inr x)

/-- The bounded-degree physical fanout and join-test layout. -/
noncomputable abbrev outer := Layout.ofArguments (fun _ : X => 2) (operand f)

/-- At each join compare the old input with its wired source or its actual clamp. -/
def test {A : Type*} [Zero A] [One A] (x : X) (u : Fin 2 → Bool) : A :=
  if u 0 = (f x).elim (fun _ => u 1) id then 1 else 0

omit [Fintype X] [Fintype Y] [Fintype I] in
private theorem test_read {A : Type*} [Zero A] [One A]
    (y : Y → Bool) (x : X → Bool) (h : I → Bool) (t : X) :
    test (A := A) f t (fun j => Sum.elim (Sum.elim y x) h (operand f t j)) =
      if x t = Prewire.readInput f y h t then 1 else 0 := by
  rcases ht : f t with (v | e) | b <;> simp [test, operand, Prewire.readInput, ht]

/-- The boundary tensor of the fanout component, before attaching the old input
network. The same interior assignment supplies every occurrence of a named bit. -/
theorem outer_value {A : Type*} [CommSemiring A] (y : Y → Bool) (x : X → Bool) :
    (outer f).network.value ((outer f).tables (test (A := A) f)) (fun p _ => p.elim y x) =
      ∑ h : I → Bool, if x = Prewire.readInput f y h then 1 else 0 := by
  refine ((outer f).network_value (test (A := A) f) (Sum.elim y x)).trans ?_
  unfold Layout.contract
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  change (∏ t, test f t (fun j => Sum.elim (Sum.elim y x) h (operand f t j))) = _
  simp_rw [test_read]
  rw [Fintype.prod_boole]
  by_cases he : x = Prewire.readInput f y h
  · simp [he]
  · simp [he, funext_iff.not.mp he]

/-- The fanout model has bit cables, distinct visible leaf sites and at most
three incident endpoints at every vertex. -/
theorem outer_trivalent : (outer f).network.Trivalent := by
  refine ⟨fun _ => rfl,fun v => ?_⟩
  have ht := (outer f).degree_le_three (fun _ => by change 2 ≤ 3; decide) v
  unfold Network.bitDegree
  convert ht using 2
  ext e
  rcases e with p | ⟨e,b⟩
  · simp [Layout.incident]
  · cases b <;> simp [Layout.incident]

/-- The full wiring overhead is linear in the number of old input slots.
The bound includes both the old join leaves and the retained public leaves. -/
theorem outer_volume (h : Fintype.card Y + Fintype.card I ≤ Fintype.card X) :
    (outer f).network.bitVolume ≤ 15 * Fintype.card X := by
  unfold Network.bitVolume
  rw [Layout.volume_eq,Layout.uses_eq]
  simp only [outer,Layout.ofArguments,Fintype.card_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id]
  omega

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCellTraceCompact

/-! # Private choice tapes of the compact sparse cell evaluator

The genuine burst parser, generator and bytecode reversal are deterministic.
The tape compiler preserves every accepted binary choice tape of the emitted
interpreter, with its terminal sign. The inclusive native clock may be odd.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Compact

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateValue TeamPrivateFragment
open RoutingISA RoutingISA.CompactMachine CellMacro.Generator CellMacro.StackTape
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0125 (installed bytePort_injective)

private theorem leaves_lift {K L Q S : Type} {V : Type*} [DecidableEq K] [DecidableEq L]
    {c : StackCode K Q} {d : StackCode L S} (port : K → L) (hp : Function.Injective port) (label : Q → S)
    (base : Stacks L) (out : S → V) (w : Q → V)
    (hc : ∀ q, d (label q) = (c q).rename port label) (hw : ∀ q, out (label q) = w q)
    (fuel : ℕ) (q : Q) (s : Stacks K) :
    FieldReplay.leaves d out fuel (label q) (installStacks port base s) = FieldReplay.leaves c w fuel q s := by
  induction fuel generalizing q s with
  | zero => rfl
  | succ f ih =>
    rw [FieldReplay.leaves,hc,FieldReplay.leaves]
    cases c q <;> simp only [StackOp.rename,Function.comp_apply,installStacks_at hp,installStacks_update hp,ih,hw]

/-- Extending a stopping clock preserves every consumed tape and terminal output. -/
theorem stableLeaves {K Q : Type} {V : Type*} [DecidableEq K] (C : StackCode K Q)
    (w : Q → V) {small big : ℕ} {q : Q} {s : Stacks K} (halt : StopsWithin C small q s) (le : small ≤ big) :
    FieldReplay.leaves C w big q s = FieldReplay.leaves C w small q s := by
  induction small generalizing big q s with
  | zero => exact halt.elim
  | succ f ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    have fb : f ≤ b := by omega
    cases h : C q <;> simp only [StopsWithin,h] at halt <;> simp only [FieldReplay.leaves,h]
    case choose => simp only [ih halt.1 fb,ih halt.2 fb]
    all_goals exact ih halt fb

private theorem stableReturn {Q Γ : Type} {V : Type*} {m : ℕ} (P : TapeTable Q Γ m) (blank : Γ)
    (w : FieldSelect.Return Q Γ V m) {small big : ℕ} {q : Q} {s : Fin m → SymbolTape Γ}
    (halt : TapeStops P blank small q s) (le : small ≤ big) (bs : List Bool) :
    FieldSelect.nativeReturn P blank w big q s bs = FieldSelect.nativeReturn P blank w small q s bs := by
  induction small generalizing big q s bs with
  | zero => exact halt.elim
  | succ f ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    have fb : f ≤ b := by omega
    cases h : P q (fun i => (s i).head) <;> simp only [TapeStops,h] at halt <;> simp only [FieldSelect.nativeReturn,h]
    case one => exact ih halt fb bs
    case two =>
      cases bs with
      | nil => rfl
      | cons bit bs => cases bit <;> first | exact ih halt.1 fb bs | exact ih halt.2 fb bs

private theorem observedSign {Q : Type} {d : ℕ} (T : Table Q d) (f : ℕ) (q : Q) (t : Fin d → Track) (bs : List Bool) :
    (TeamPrivateCall.evaluate T f q t bs).bind Prod.fst =
      FieldProcessor.trackReturn T (fun _ _ neg => neg) f q t bs := by
  induction f generalizing q t bs with
  | zero => rfl
  | succ f ih =>
    cases h : T q (heads t) with
    | halt a sg => cases a <;> cases bs <;> simp [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]
    | one => simpa only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h] using ih _ _ _
    | two =>
      cases bs with
      | nil => simp only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]; rfl
      | cons b bs => simp only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]; exact ih _ _ _

private theorem returnSigns {K Q : Type} {m : ℕ} (e : K ≃ Fin m) (c : StackCode K Q)
    (neg : Q → Bool) (f : ℕ) (q : Control Q m) (t : Fin m → SymbolTape (Option Bool)) (bs : List Bool) :
    FieldSelect.nativeReturn (table e c neg) none (fun _ _ b => b) f q t bs =
      FieldSelect.nativeReturn (table e c neg) none (terminalOutput neg) f q t bs := by
  induction f generalizing q t bs with
  | zero => rfl
  | succ f ih =>
    cases h : table e c neg q (fun i => (t i).head) with
    | halt a b =>
      have eq : b = terminalOutput neg q (fun i => (t i).head) b := by
        cases q with
        | ready q => cases hc : c q <;> simp [table,hc,terminalOutput] at h ⊢; tauto
        | idle | write => simp [table] at h
      simp only [FieldSelect.nativeReturn,h,← eq]
    | one => simpa only [FieldSelect.nativeReturn,h] using ih _ _ _
    | two =>
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,h]
      | cons => simp only [FieldSelect.nativeReturn,h]; exact ih _ _ _

private noncomputable def signedMacro (gen : Fragment IO) :
    TeamSite.Macro (Control (Label (frontend gen)) (tapeCount gen)) (Option Bool)
      (tapeCount gen) CellDispatch.PrivateCell.symbolWidth where
  alphabet := CellDispatch.PrivateCell.alphabet
  digit := some
  inputTape := tapePorts gen (.inl IO.env)
  table := tapeTable gen
  start := entry gen

private theorem choiceSign {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w))
    (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n words ↔
      FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen)))
        (nativeClock n) (entry gen) (input none some (tapePorts gen (.inl IO.env)) (TeamPrivateCall.inputBits words)) bs =
        some sg := by
  let M := signedMacro gen
  let t := input none some (tapePorts gen (.inl IO.env)) (TeamPrivateCall.inputBits words)
  rw [choices,TeamPrivateCall.mem_outcomes_iff]
  have he := FieldProcessor.trackReturn_eq M (fun _ _ b => b) (nativeClock n) (entry gen) t bs
  change FieldProcessor.trackReturn (trackTable CellDispatch.PrivateCell.alphabet (tapeTable gen))
    (fun _ _ b => b) _ _ (inputTracks gen words) bs = FieldSelect.nativeReturn (tapeTable gen) none
    (fun _ _ b => b) _ _ t bs at he
  have hs := returnSigns (tapePorts gen) (program (frontend gen)) (negative (frontend gen)) (nativeClock n) (entry gen) t bs
  change _ ↔ FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen))) _ _ t bs = _
  change FieldSelect.nativeReturn (tapeTable gen) none (fun _ _ b => b) _ _ t bs =
    FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen))) _ _ t bs at hs
  rw [← hs,← he,← observedSign]
  cases hx : TeamPrivateCall.evaluate _ _ _ _ _ with
  | none => simp
  | some p => rcases p with ⟨out,u⟩; cases out with
    | none => cases sg <;> simp [TeamPrivateCall.sign]
    | some b => cases b <;> cases sg <;> simp [TeamPrivateCall.sign]

/-- Membership in the real native outcome enumeration, on the compact argument
words, equals membership in the emitted interpreter's dictionary of individual
accepting tapes. No preparatory phase consumes a branch bit. -/
theorem packed_choices_iff {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2 * (3*((CompactFrame.pack w payload).length*w) + genCost +
      (2*(CellMacro.stream ops).length+1)+CellMacro.budget ops) ≤ n^25) (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      (bs,sg) ∈ FieldReplay.leaves CellMacro.code CellMacro.negative (CellMacro.budget ops)
        byteStart (CellMacro.bank (CellMacro.stream ops) [] []) := by
  let words := CompactFrame.pack w payload
  let wire := TeamPrivateCall.inputBits words
  let prep := frontend gen
  obtain ⟨a,ha,parsed⟩ := CompactFrame.decode_packed (src := IO.env) (dst := IO.row) (by decide) hw payload
    (io [] wire []) rfl rfl
  have image : Function.update (Function.update (io [] wire []) IO.env []) IO.row payload = io payload [] [] := by
    funext i; cases i <;> simp [io]
  rw [image] at parsed
  have pre := prefix_run (CompactFrame.decode IO.env IO.row) gen parsed compiled
  have lim : a+(genCost+(2*(CellMacro.stream ops).length+1))+CellMacro.budget ops ≤ stackClock n := by
    unfold stackClock; omega
  let t := input none some (tapePorts gen (.inl IO.env)) wire
  have bank : values (tapePorts gen) t = prep.bank (io [] wire []) := by
    rw [show t = _ from rfl,values_input]
    funext p
    cases p with
    | inl i => cases i <;> simp [Fragment.bank,io]
    | inr j => simp [Fragment.bank]
  have halt := (stack_value prep wire ops pre lim).1
  have stops := (simulation (tapePorts gen) (program prep) (negative prep) (stackClock n)
    (.inl prep.body.body.entry) t).1.2 (bank ▸ halt)
  rw [choiceSign]
  change FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative prep)) (nativeClock n)
    (entry gen) t bs = _ ↔ _
  have clock : 2*stackClock n ≤ nativeClock n := (Nat.mul_div_le ..).trans (Nat.le_succ _)
  change FieldSelect.nativeReturn (table (tapePorts gen) (program prep) (negative prep)) none
    (terminalOutput (negative prep)) (nativeClock n) (.ready (.inl prep.body.body.entry)) t bs = _ ↔ _
  rw [stableReturn _ _ _ stops clock,nativeReturn_iff,bank]
  let cost := a+(genCost+(2*(CellMacro.stream ops).length+1))
  let available := stackClock n - cost
  have remain : CellMacro.budget ops ≤ available := by dsimp [available,cost]; omega
  have run := TeamLink.routine_id pre (program prep) Sum.inl (.inr byteStart) (fun _ => rfl)
  change (bs,sg) ∈ FieldReplay.leaves (program prep) (negative prep) (stackClock n)
    (.inl prep.body.body.entry) (prep.bank (io [] wire [])) ↔ _
  have front := FieldSelect.leaves_segment run (negative prep) available
  change FieldReplay.leaves (program prep) (negative prep) (available+cost) (.inl prep.body.body.entry)
    (prep.bank (io [] wire [])) = FieldReplay.leaves (program prep) (negative prep) available
    (.inr byteStart) (prep.bank (io (CellMacro.stream ops) [] [])) at front
  rw [show stackClock n = available + cost by dsimp [available,cost]; omega,front]
  let store := prep.bank (io (CellMacro.stream ops) [] [])
  have hl := leaves_lift (c := CellMacro.code) (d := program prep) (bytePort prep) (bytePort_injective prep)
    Sum.inr store (negative prep) CellMacro.negative (fun _ => rfl) (fun _ => rfl)
    available byteStart (CellMacro.bank (CellMacro.stream ops) [] [])
  rw [show installStacks (bytePort prep) store (CellMacro.bank (CellMacro.stream ops) [] []) = store
    from installed prep _] at hl
  rw [hl,byteStart,stableLeaves _ _ (CellMacro.execute ops ⟨true,false⟩ [] _ le_rfl).1 remain]

end FiniteDiagonal.CellTrace.Compact

end BorderVNP
end Computability
end OAI

end
