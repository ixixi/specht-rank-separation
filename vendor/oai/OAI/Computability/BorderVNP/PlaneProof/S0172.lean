module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0161
public import OAI.Computability.BorderVNP.PlaneProof.S0163
public import OAI.Computability.BorderVNP.PlaneProof.S0152
public import OAI.Computability.BorderVNP.PlaneProof.S0139
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0108

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicRelative

/-!
# Finite relative site table for one shortening motion

A row stores the site's normalized position in the old catalog and the product
deck address of its tile. The chosen permutation and cleared matrices act on
the whole lifted point. The relative output depends only on the old catalog
entry and the low residues. The separate posttranslation affects its tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Crossing Catalog Epoch Cover Cover.AddressCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Integral lift of the tile containing each coordinate. -/
noncomputable def carry (x : HyperbolicHost I) : I → gamma 1 :=
  fun i => (toTile x i)⁻¹

omit [Fintype I] in
/-- Recovering a lifted point uses the carry of its own tile, including on seams. -/
theorem carry_smul_normalize (x : HyperbolicHost I) (i : I) :
    gammaSL 1 (carry x i) • normalize x i = x i := by
  change gammaSL 1 (toTile x i)⁻¹ • (gammaSL 1 (toTile x i) • x i) = x i
  rw [map_inv,inv_smul_smul]

/-- Actual lifted site after the permuted motion and the shared posttranslation. -/
noncomputable def moved (p : Pattern I D) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) : HyperbolicHost I :=
  translatePoint shift (motion (p.perm n) (p.matrix n) x)

/-- Contents of the relative point table at a low address, before any deep
level, tile translation or histogram has been chosen. -/
noncomputable def lowSite (p : Pattern I D) (n : Fin p.moves) (t : HyperbolicHost I)
    (key : I → Deck (1 + 2*p.depth)) : HyperbolicHost I :=
  WithLp.toLp 2 fun i =>
    Cover.Frame.relativeFrame (Cover.Frame.movedLowFrame (p.matrix n i)
      (key (p.perm n i)) (t (p.perm n i)).toSL2R) • UpperHalfPlane.I

private theorem frame_position (p : Pattern I D) (n : Fin p.moves)
    (shift : I → gamma 1) (x : HyperbolicHost I) (i : I) :
    (gammaSL 1 (shift i) * (p.matrix n i *
      (gammaSL 1 (carry x (p.perm n i)) * (normalize x (p.perm n i)).toSL2R))) •
        UpperHalfPlane.I = moved p n shift x i := by
  rw [mul_smul,mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,carry_smul_normalize]
  rfl

/-- The fixed table yields the exact normalized position of every lifted site.
All left posttranslations and all representatives of the same low key agree. -/
theorem lowSite_exact (p : Pattern I D) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) :
    lowSite p n (normalize x) (fun i => (carry x i : Deck (1 + 2*p.depth))) =
      normalize (moved p n shift x) := by
  ext1 i
  let j := p.perm n i
  let g := gammaSL 1 (shift i) * (p.matrix n i *
    (gammaSL 1 (carry x j) * (normalize x j).toSL2R))
  have hf : Cover.Frame.relativeFrame g = Cover.Frame.relativeFrame
      (Cover.Frame.movedLowFrame (p.matrix n i) (carry x j : Deck (1 + 2*p.depth))
        (normalize x j).toSL2R) := by
    dsimp only [g]
    rw [Cover.Frame.relativeFrame_translate,Cover.Frame.moved_relative_eq (p.clears n i)]
  change Cover.Frame.relativeFrame _ • UpperHalfPlane.I = _
  rw [← hf,Cover.Frame.relativeFrame,mul_smul,show g • UpperHalfPlane.I = _ from
    frame_position p n shift x i]
  rfl

/-- Successor catalog name of the moved site. The two members of a tie use
the same normalization and the catalog is shared by all choices of profile. -/
noncomputable def movedIndex (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) (hx : normalize x ∈ S) : ↥(p.nextSites e S) :=
  ⟨normalize (moved p n shift x),Finset.mem_union_left _
    (p.mem_movedSites S n x hx shift)⟩

/-- Finite lookup of the successor catalog index. An out-of-catalog row
has no index. Every input row arising from a physical lift has one. -/
noncomputable def lowIndex (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) (t : ↥S)
    (key : I → Deck (1 + 2*p.depth)) : Option ↥(p.nextSites e S) :=
  if h : lowSite p n t.val key ∈ p.nextSites e S then some ⟨_,h⟩ else none

/-- All deep lifts of a catalogued row select its actual successor index
from the fixed table, before its high tile address is computed. -/
theorem lowIndex_exact (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) (hx : normalize x ∈ S) :
    lowIndex p e S n ⟨normalize x,hx⟩ (fun i => (carry x i : Deck (1 + 2*p.depth))) =
      some (movedIndex p e S n shift x hx) := by
  have h := lowSite_exact p n shift x
  have hm := (movedIndex p e S n shift x hx).property
  change normalize (moved p n shift x) ∈ p.nextSites e S at hm
  simp only [lowIndex,dite_eq_left (h ▸ hm),Option.some.injEq,Subtype.ext_iff]
  exact h

/-- Integral displacement supplied by the same low-residue table in one
factor. Its value is independent of the modulus at which it will be used. -/
noncomputable def lowCarry (p : Pattern I D) (n : Fin p.moves) (t : HyperbolicHost I)
    (i : I) (key : Deck (1 + 2*p.depth)) : gamma 1 :=
  Cover.Frame.frameCarry (Cover.Frame.movedLowFrame (p.matrix n i) key (t (p.perm n i)).toSL2R)

/-- The output deck name is the posttranslation times the modular correction
times the integral carry from the fixed table, with the permuted source factor. -/
theorem carry_exact (p : Pattern I D) (n : Fin p.moves) (shift : I → gamma 1)
    (x : HyperbolicHost I) (i : I) {d : ℕ} (hd : 1 ≤ d) :
    (carry (moved p n shift x) i : Deck (d+2*p.depth)) =
      (shift i : Deck (d+2*p.depth)) * Cover.Frame.placedTile (p.clears n i) hd
        (fun key => (lowCarry p n (normalize x) i key : Deck (d+2*p.depth)))
        (carry x (p.perm n i) : Deck (d+2*p.depth+2*p.depth)) := by
  change ((Cover.Frame.toBaseTile (moved p n shift x i))⁻¹ : Deck _) = _
  rw [← frame_position p n shift x i]
  change (Cover.Frame.frameCarry (_ * _) : Deck _) = _
  rw [Cover.Frame.frameCarry_translate,QuotientGroup.mk_mul,
    Cover.Frame.moved_carry_eq (p.clears n i) hd]
  rfl

/-- The canonical product tile wires of a lifted point. Enumerating the
factors only numbers the wires; the tile itself is obtained by normalization. -/
noncomputable def tileWord (enum : Fin q ≃ I) (l : ℕ) (x : HyperbolicHost I) :
    ProductSlots q l → Bool :=
  productWires l (fun i => (carry x (enum i) : Deck l))

/-- Wires read by one retained record in a pack. -/
noncomputable def siteInput (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I))
    (l z : ℕ) (shift : I → gamma 1) (x : HyperbolicHost I) (hx : normalize x ∈ S) :
    ↥S ⊕ (ProductSlots q l ⊕ ProductSlots q z) → Bool :=
  rowInput (⟨normalize x,hx⟩ : ↥S) (fun i => (shift (enum i) : Deck l))
    (fun i => (carry x (enum i) : Deck z))

/-- Exact semantics of a moved public site row. The two outputs are the deep
tile address and the unique one-hot index in the next round's catalog. -/
def SiteRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) (d : ℕ)
    (f : Frame (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕ ProductSlots q (d+2*p.depth+2*p.depth)))
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ shift x (hx : normalize x ∈ S),
    f.eval (siteInput enum S _ _ shift x hx) =
      Sum.elim (tileWord enum _ (moved p n shift x))
        (fun t => decide (t = movedIndex p e S n shift x hx))

set_option maxHeartbeats 1200000 in
/-- For a fixed motion every retained site's address and successor index are
computed by a shared Boolean circuit polynomial in the cover depth. -/
theorem siteRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (n : Fin p.moves) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, SiteRow enum p e S n d f ∧ Frame.size f ≤ C*(d+1)^k := by
  let g (i : Fin q) := p.matrix n (enum i)
  let perm := (enum.trans (p.perm n)).trans enum.symm
  let types (t : ↥S) (j : Fin q) := (t.val (enum j)).toSL2R
  let classify (_ : ↥S) (u : Fin q → Cover.Frame.SL) (v : ↥(p.nextSites e S)) :=
    decide (v.val = WithLp.toLp 2 (fun i => u (enum.symm i) • UpperHalfPlane.I))
  obtain ⟨C,k,h⟩ := geometricPackRow_frames (T := ↥S) (I := ↥(p.nextSites e S))
    (g := g) (fun i => p.clears n (enum i))
  refine ⟨C,k,?_⟩
  intro d hd
  obtain ⟨f,hsize,he⟩ := h d hd perm types classify
  refine ⟨f,?_,hsize⟩
  intro shift x hx
  let old : ↥S := ⟨normalize x,hx⟩
  let mtx (i : Fin q) := gammaSL 1 (shift (enum i)) *
    (g i * (gammaSL 1 (carry x (enum (perm i))) * types old (perm i)))
  have hpos (i) : mtx i • UpperHalfPlane.I = moved p n shift x (enum i) := by
    simpa only [mtx,g,perm,Equiv.trans_apply,Equiv.apply_symm_apply,types,old]
      using frame_position p n shift x (enum i)
  have hrel : WithLp.toLp 2 (fun i => Cover.Frame.relativeFrame (mtx (enum.symm i)) •
      UpperHalfPlane.I) = normalize (moved p n shift x) := by
    ext1 i
    change Cover.Frame.relativeFrame _ • UpperHalfPlane.I = _
    rw [Cover.Frame.relativeFrame,mul_smul,hpos,Equiv.apply_symm_apply]
    rfl
  rw [siteInput,he]
  funext j
  cases j with
  | inl j =>
    change deckWires _ (Cover.Frame.frameCarry (mtx j.1) : Deck _) j.2 = _
    rw [Cover.Frame.frameCarry,hpos]
    rfl
  | inr j =>
    change decide (j.val = WithLp.toLp 2 (fun i => Cover.Frame.relativeFrame (mtx (enum.symm i)) •
      UpperHalfPlane.I)) = decide (j = movedIndex p e S n shift x hx)
    rw [hrel]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,Subtype.ext_iff]; rfl)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicEndpointSuccessor

/-!
# Public cable and site table for the next shortening epoch

One circuit consumes the preceding cut descriptors, site payloads and histogram
counts. Its rows describe the actual sewn layout, including the unused slots, on
every branch. A single copy of the frame producing these inputs suffices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals CombiningStep StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable {nSites nEdges nSeeds w : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ≃ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm) {B : Type*}

/-- Input to the successor serializer after interval cuts and the shared histogram computation. -/
abbrev Source (B A : Type*) (nSites nEdges nSeeds w : ℕ) :=
  (Fin (siteCapacity e nSites nSeeds) × B) ⊕ (Serializer.Row nEdges D × Serializer.DirectoryInput w) ⊕
    (A × Option (Fin e.count) × Fin w)

/-- The data consumed by the cable and bank serializers are the actual current-round outputs. -/
structure SourceData (x : Source e B A nSites nEdges nSeeds w → Bool) : Prop where
  /-- Cut, inverse-seed and old cable records at every physical candidate, including padding. -/
  directory : ∀ r, Serializer.DirectoryRepresents e p bin perm positive oldSite old seed.toEmbedding dummy r
    (fun t => x (.inr (.inl (r,.inl t))))
    (fun t => value (fun j => x (.inr (.inl (r,.inr (t,j)))) ))
  /-- Matched block count and multiplicities of every term in the branch histogram. -/
  histogram : ∀ a (i : Option (Fin e.count)), value (fun j => x (.inr (.inr (a,i,j)))) =
    i.elim (blocks p.layout bin perm m a) (q a).val
  /-- All emitted bank cable widths fit in the width field. -/
  bankWidths : ∀ a u, Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u .width < 2^w

/-- Complete correspondence between the compiled successor table and the sewn pack. -/
structure Result (x : Source e B A nSites nEdges nSeeds w → Bool)
    (y : Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w → Bool) : Prop where
  /-- Old and new site records have their prescribed public data. -/
  sites : ∀ z, y (.inl (.inl z)) = x (.inl z)
  /-- Endpoint words and widths are correct at every cable number, including holes. -/
  rows : PublicEndpoints.Represents (output e p bin perm positive first q).layout (siteRows e p oldSite seed.toEmbedding)
    (outputRows e p bin perm positive first q old seed.toEmbedding) dummy (y ∘ Sum.inl)
  /-- The enable bit agrees with physical cable presence independently of its width. -/
  occupied : ∀ i, y (.inr i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q old seed.toEmbedding)

private theorem bank_padded (a : A) (u : TemplateEdge e) (col : Serializer.Column) :
    Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u (bankColumn col) =
      Serializer.fieldAt (Packing.Names.layout (output e p bin perm positive first q).layout
        (outputRows e p bin perm positive first q old seed.toEmbedding) dummy)
        (siteRows e p oldSite seed.toEmbedding) (Packing.Names.rowSlot (candidateEquiv e nEdges seed (.inr (a,u)))) col := by
  rw [candidateEquiv_bank e p bin perm old seed]
  let L := (output e p bin perm positive first q).layout
  let names := outputRows e p bin perm positive first q old seed.toEmbedding
  let z : L.Edge := .inr (.inr ⟨a,u⟩)
  cases col
  · exact congrArg (fun v => (siteRows e p oldSite seed.toEmbedding v).val) (Packing.Names.src_slot L names dummy z).symm
  · exact congrArg (fun v => (siteRows e p oldSite seed.toEmbedding v).val) (Packing.Names.dst_slot L names dummy z).symm
  · exact (Packing.Names.width_slot L names dummy z).symm

/-- Gate budget of the combined serializer, after sharing its incoming table. -/
def cost (nEdges nSeeds w : ℕ) : ℕ :=
  3 + nEdges*(2*D+1)*3 * (2*StaticTerminalCircuit.nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) +
    nSeeds * (4 * (∑ u : TemplateEdge e, Packing.BankCircuit.nodeBudget e u) * (100*(w+1)^2))

set_option maxHeartbeats 2000000 in
/-- A fixed Boolean frame produces the next table for every choice of the old pack, bins and
histogram, at a cost linear in the number of candidate rows and quadratic in word length. -/
theorem exists_frame (B : Type*) [Fintype B] (nSites nEdges w : ℕ) (seed : A ≃ Fin nSeeds)
    (siteFits : siteCapacity e nSites nSeeds ≤ 2^w) (edgeFits : edgeCapacity e nEdges nSeeds ≤ 2^w) :
    ∃ f : Frame (Source e B A nSites nEdges nSeeds w)
        (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w),
      f.size ≤ cost e nEdges nSeeds w ∧
      ∀ {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
        (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
        (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
        (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
        (first : Fin D × Bool) (q : Counts e p bin perm) (x : Source e B A nSites nEdges nSeeds w → Bool),
        SourceData e p bin perm positive oldSite old seed dummy first q x →
          Result e p bin perm positive oldSite old seed dummy first q x (f.eval x) := by
  let S := Source e B A nSites nEdges nSeeds w
  let sites : Frame S (Fin (siteCapacity e nSites nSeeds) × B) := Frame.initial Sum.inl
  let dir : Frame S (Serializer.Row nEdges D × Serializer.DirectoryInput w) := Frame.initial (Sum.inr ∘ Sum.inl)
  let hist : Frame S (A × Option (Fin e.count) × Fin w) := Frame.initial (Sum.inr ∘ Sum.inr)
  obtain ⟨fo,hfo,eo⟩ := Serializer.exists_physical_oldRows e nSites nEdges w dir
  obtain ⟨fb,hfb,eb⟩ := Packing.BankCircuit.exists_bankFrame e (fun a => (seed a).val) nSites nEdges w hist
  let f := merge e seed sites fo fb
  refine ⟨f,?_,?_⟩
  · have hsize := merge_size e seed sites fo fb
    have ha : Fintype.card A = nSeeds := (Fintype.card_congr seed).trans (Fintype.card_fin _)
    rw [ha] at hfb
    simp only [sites,dir,hist,Frame.initial_size,zero_add] at hsize hfo hfb
    dsimp only [f,cost,sites]
    omega
  intro P bits p bin perm positive oldSite old dummy first q x h
  let L := (output e p bin perm positive first q).layout
  let names := outputRows e p bin perm positive first q old seed.toEmbedding
  let verts := siteRows e p oldSite seed.toEmbedding
  let padded := Packing.Names.layout L names dummy
  have oldVals (r : Serializer.Row nEdges D) := eo p bin perm positive oldSite old seed.toEmbedding dummy x r
    siteFits (by simpa [dir,Function.comp_def] using h.directory r) first q
  have bankVals (a : A) (u : TemplateEdge e) (c : Packing.BankCircuit.Column) :
      value (fun j => fb.eval x (a,u,c,j)) =
        Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c := by
    let raw (i : Option (Fin e.count)) := value (fun j => hist.eval x (a,i,j))
    have he : raw = fun i => i.elim (blocks p.layout bin perm m a) (q a).val := by
      funext i
      simpa [raw,hist] using h.histogram a i
    have hr : Packing.BankCircuit.read e (fun s => (seed s).val) nSites nEdges a u raw c =
        Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c := by
      rw [he]
      exact Packing.BankCircuit.read_physical e p bin perm positive first q oldSite old seed.toEmbedding a u c
    have room : Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c < 2^w := by
      cases c
      · exact (names _).isLt.trans_le edgeFits
      · exact (verts _).isLt.trans_le siteFits
      · exact (verts _).isLt.trans_le siteFits
      · exact h.bankWidths a u
    exact (eb x a u c (hr.trans_lt room)).trans hr
  have fields (i : Fin (edgeCapacity e nEdges nSeeds)) (col : Serializer.Column) :
      value (fun j => f.eval x (.inl (fieldPin i col j))) =
        Serializer.fieldAt padded verts (Packing.Names.rowSlot i) col := by
    obtain ⟨r,rfl⟩ := (candidateEquiv e nEdges seed).surjective i
    rcases r with r | ⟨a,u⟩
    · rw [show f = merge e seed sites fo fb from rfl,merge_field_old,candidateEquiv_old]
      exact (oldVals r).2 col
    · exact (merge_field_bank e seed sites fo fb x a u col).trans
        ((bankVals a u _).trans (bank_padded e p bin perm positive oldSite old seed dummy first q a u col))
  refine ⟨fun z => (merge_site e seed sites fo fb x z.1 z.2).trans (Frame.initial_eval _ _ _),
    ⟨?_,fun i => fields i .width⟩,?_⟩
  · intro i side
    cases side
    · exact fields i .dst
    · exact fields i .src
  · intro i
    obtain ⟨r,rfl⟩ := (candidateEquiv e nEdges seed).surjective i
    rcases r with r | ⟨a,u⟩
    · rw [show f = merge e seed sites fo fb from rfl,merge_present_old,candidateEquiv_old]
      exact (oldVals r).1
    · exact iff_of_true (merge_present_bank e seed sites fo fb x a u)
        ⟨.inr (.inr ⟨a,u⟩), (candidateEquiv_bank e p bin perm old seed a u).symm⟩

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueGeometricReader

/-!
# The branch pin and entry reader for the signed universal table

The selected Frobenius power, common vector, distinguished index and both
shared readers precede the choice of the diagonal layout. The row circuit
bound is obtained directly from the chart advice that produced the place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResiduePins ResidueEntryVerifier Module IsLocalRing MvPolynomial
open scoped BigOperators Classical

universe u

variable {Pin Wire Proc E : Type*} [Fintype Wire] [Fintype Proc]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- The literal equations used for the arithmetic branch of the signed paired family. -/
noncomputable abbrev signedAdviceEquations (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s)) :=
  advice.equations (numberedTable E (2*(k+1)) k s)
    (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
    (pairedDegreeExponent (k+1)) ((k+2)^(2*(k+1)))

/-- On the concrete branch of Proposition 9.2, one common matrix reader serves every
layout and input. For its distinguished index the claimed unit-plus-column identity
fails on at least one input of each expansion of the true signed row. -/
theorem geometric_signed_reader_fixed (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s))
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (signedAdviceEquations k s e advice i)))
    [Finite (ResidueField branch.place)]
    {D : ℕ} (B : Basis (Fin D) (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let g := signedAdviceEquations k s e advice
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index (Fin D) (Fin h) H
    let size := adviceGateBudget (2*(k+1)) k s
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ScalarEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g ∧
      (∀ (J : Type*) [Fintype J] (m : ℕ) (gadgets : J → E),
        GadgetEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g m gadgets) ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro g h S H I size
  obtain ⟨r,hr,hbound,hfix,Ω,star,hstar,hcol⟩ :=
    geometric_branch_excludes_unit_evaluator (Pin := Pin) (Wire := Wire) p k s e g branch B L hL
  have hg (i : Fin h) : VPVNP.circuitSize (g i) ≤ size := advice.equations_circuitSize ..
  refine ⟨r,hr,hbound,hfix,Ω,star,hstar,?_,?_,?_⟩
  · exact exists_scalar_reader p B (p^r) H size (pow_pos (Fact.out : p.Prime).pos r) g hg
  · intro J _ m gadgets
    exact exists_reader_over_base p B (p^r) H size m (pow_pos (Fact.out : p.Prime).pos r) g hg gadgets

  · intro layout encode Path _ μ a hex
    obtain ⟨j,hj⟩ := hcol layout encode Path μ a hex
    refine ⟨j, ?_⟩
    by_cases he : j = star
    · simpa only [ite_eq_left he] using hj
    · simpa only [ite_eq_right he] using hj

/-- On the concrete branch of Proposition 9.2, one common matrix reader serves every
layout and input. For its distinguished index the claimed unit-plus-column identity
fails on at least one input of each expansion of the true signed row. -/
theorem geometric_signed_reader (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s))
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (signedAdviceEquations k s e advice i)))
    [Finite (ResidueField branch.place)]
    {D : ℕ} (B : Basis (Fin D) (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let g := signedAdviceEquations k s e advice
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index (Fin D) (Fin h) H
    let size := adviceGateBudget (2*(k+1)) k s
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ScalarEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g ∧
      (∀ (J : Type*) [Fintype J] (m : ℕ) (gadgets : J → E),
        GadgetEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g m gadgets) ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  obtain ⟨r,hr,hb,_,Ω,star,hstar,reader,gadget,hex⟩ :=
    geometric_signed_reader_fixed (Pin := Pin) (Wire := Wire) p k s e advice branch B L hL
  exact ⟨r,hr,hb,Ω,star,hstar,reader,gadget,hex⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactWriteBurst

/-! # Fetching the packed descriptor written by the outer RAM

A directory entry names the first written word and the actual compact word count.
When its pointer and length fields are separate from the output interval, both
survive the stores and the native burst delivers exactly the new descriptor words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM CellDispatch Packing.Directory.ISA

variable {w : ℕ}

/-- A contiguous native read of a word interval recovers the data written into that interval. -/
theorem previous_putWords (m : Memory w) (dst : ℕ) (xs : List (Word w)) :
    TeamRAM.previous (putWords m dst xs) (.burst dst xs.length) = xs := by
  change List.ofFn (fun j : Fin xs.length => putWords m dst xs (dst+j.val)) = xs
  simp_rw [putWords_read]
  exact List.ofFn_getElem ..

/-- The actual physical argument read of the specified directory row yields the canonical
packed payload. Only the pointer and word count need to be outside the write interval. -/
theorem row_burst_written (f : Frame) (m : Memory w) (i dst : ℕ) (xs : List Bool)
    (pointer : (m (f.address i+1)).val = dst)
    (count : (m (f.address i+2)).val = (CompactFrame.pack w xs).length)
    (apart : ∀ a ∈ [f.address i+1, f.address i+2], a < dst ∨ dst+(CompactFrame.pack w xs).length ≤ a) :
    let mt := putWords m dst (CompactFrame.pack w xs)
    TeamRAM.previous mt (f.burst mt i) = CompactFrame.pack w xs := by
  dsimp only
  rw [Frame.burst, putWords_outside _ _ _ _ (apart _ (by simp)),
    putWords_outside _ _ _ _ (apart _ (by simp)), pointer, count, previous_putWords]

/-- A live writer execution prepares the argument consumed by the actual indexed cell
call, keeping the public frame and the row's recorded owner intact. -/
theorem writer_row {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {src dst : ℕ}
    (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w)
    (i : ℕ) (pointer : (m ((Frame.ofMemory pub m).address i+1)).val = dst)
    (count : (m ((Frame.ofMemory pub m).address i+2)).val = (CompactFrame.pack w xs).length)
    (apart : ∀ a ∈ [(pub 0).val,(pub 0).val+14,(pub 0).val+15,(Frame.ofMemory pub m).address i,
      (Frame.ofMemory pub m).address i+1,(Frame.ofMemory pub m).address i+2],
      a < dst ∨ dst+(CompactFrame.pack w xs).length ≤ a) :
    ∃ es t mt, Runs pub macros writer s m es t mt ∧
      traceCost es ≤ setup.slots+(step.slots+1)*xs.length+2 ∧
      Frame.ofMemory pub mt = Frame.ofMemory pub m ∧
      mt ((Frame.ofMemory pub mt).address i) = m ((Frame.ofMemory pub m).address i) ∧
      TeamRAM.previous mt ((Frame.ofMemory pub mt).burst mt i) = CompactFrame.pack w xs := by
  let f := Frame.ofMemory pub m
  let mt := putWords m dst (CompactFrame.pack w xs)
  have stay (a : ℕ) (ha : a ∈ [(pub 0).val,(pub 0).val+14,(pub 0).val+15,
      f.address i,f.address i+1,f.address i+2]) : mt a = m a :=
    putWords_outside _ _ _ _ (apart a ha)
  have frame : Frame.ofMemory pub mt = f := by
    unfold f Frame.ofMemory
    rw [stay _ (by simp), stay _ (by simp), stay _ (by simp)]
  obtain ⟨es,t,run,cost⟩ := writer_runs (pub := pub) (macros := macros) s m xs hw width
    base length destination source separate srcFit dstFit
  refine ⟨es,t,mt,run,cost,frame,?_,?_⟩
  · rw [frame]
    exact stay _ (by simp)
  · rw [frame]
    apply row_burst_written f m i dst xs pointer count
    intro a ha
    exact apart a (by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using
      (Or.inr (Or.inr (Or.inr (Or.inr ha)))))

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end
