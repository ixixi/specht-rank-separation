module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0190
public import OAI.Computability.BorderVNP.PlaneProof.S0227
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0184
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.VPVNP.CircuitComposition
public import OAI.Computability.BorderVNP.PlaneProof.S0230
public import OAI.Computability.VPVNP.RAMTapeWord
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0226

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedRoundSource

/-! # Checked cable fields for the geometric successor

This is the public round after the motion and old endpoint lookups. A single table supplies
the clipped intervals, inverse seed IDs, actual block counts and public profile multiplicities.
The final bit checks every seed's histogram. Each accepting guess tuple corresponds to the
same physical branch used by the next placement and tensor sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Shortening.PublicEndpoints.Successor Shortening.PublicRelative
open VPVNP.VerifierNetwork ParseBatchSort ParseBatchVerifier BankCircuit
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {σ : Type*} [Fintype σ]
variable {M nSites nSeeds k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
variable (col : Columns σ M D w) (code : A ↪ Fin (2^k)) (seed : A ≃ Fin nSeeds)
variable {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K)
variable (bin : pack.layout.Edge → Option A) (positive : pack.layout.Edge → Bool)
variable (oldSite : pack.layout.Site ↪ Fin nSites) (slot : pack.layout.Edge ↪ Fin M)
variable (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A)

omit [Fintype σ] in
/-- Meaning of the old endpoint pins and moved bin rows. These data precede the cut pass.
The capacity is for the actual populations, uniformly across every possible next profile. -/
structure Ready (x : σ → Bool) : Prop where
  /-- Live charged rows and their decoded bin addresses. -/
  population : PublicPopulation.Represents p pack.layout bin slot code x
  /-- Fixed-multiplier population bound, covering the largest paid template cable. -/
  room : ∀ a, widthMultiplier e * count pack.layout bin a < 2^w
  /-- Old widths are available on uncharged cables too. -/
  widths : ∀ c, value (x ∘ p.width (slot c)) = pack.layout.width c
  /-- Stable occupied flags from the prior directory. -/
  occupied : ∀ u, x (col.occupied u) = true ↔ u ∈ Set.range slot
  /-- The same orientation as the chosen geometric labeling. -/
  orientation : ∀ c, x (col.positive (slot c)) = positive c
  /-- Both old endpoint pointers. -/
  endpoints : ∀ c, value (x ∘ col.endpoint (slot c) true) = (oldSite (pack.layout.src c)).val ∧
    value (x ∘ col.endpoint (slot c) false) = (oldSite (pack.layout.dst c)).val
  /-- Padding pointers are only read for unused virtual output slots. -/
  padding : ∀ r, value (x ∘ col.padding r) = (siteRows e (densePack pack slot) oldSite seed.toEmbedding
    (dummy (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val

private noncomputable def allChecks (A : Type*) [Fintype A] : Frame A Unit :=
  (Frame.initial id).step (fun _ => every (fun i => .input ((Fintype.equivFin A).symm i)))

private theorem allChecks_eval (x : A → Bool) : (allChecks A).eval x () = true ↔ ∀ a, x a = true := by
  have h : (Frame.initial (id : A → A)).eval x = x := funext (Frame.initial_eval id x)
  rw [allChecks,Frame.step_eval,h,every_eval]
  constructor
  · intro hx a
    exact ((Fintype.equivFin A).symm_apply_apply a) ▸ hx ((Fintype.equivFin A) a)
  · intro hx i
    exact hx _

private theorem allChecks_size (A : Type*) [Fintype A] : (allChecks A).size ≤ 2*Fintype.card A+1 := by
  have h := every_size (fun i => (StatementCircuit.Expr.input ((Fintype.equivFin A).symm i) : Expr A)) 1 (fun _ => le_rfl)
  simpa [allChecks] using Frame.step_size_le (Frame.initial (id : A → A))
    (fun _ : Unit => every (fun i => .input ((Fintype.equivFin A).symm i))) _ (fun _ => h)

/-- Gate bound of the old directory, the independently computed matched size and the profile
tests, all charged by sparse rows and legal seed bins. -/
def roundSourceCost (A D M k w C E C' E' terms offsetCost countCost : ℕ) : ℕ :=
  offsetCost + PoolCircuit.scatterCost A M D C E k w + M*Fintype.card (Band D)*(48*w) +
    1 + M*Fintype.card (Band D)*(3300*(w+1)^2) +
    (1+D*(2*(A+M+1)*PublicPopulation.laneCost (Nat.clog 2 (A+M)) k w)) +
    (countCost+2+A*(C'*(w+1)^E')) + (1+A*guardBudget terms w) + (2*A+1)

/-- The complete cable-field source required by the geometric successor, with one validity
bit. All profiles are guessed as ordinary fixed-width words; every valid geometric summand
has exactly one such bit tuple by `BankCircuit.branches`. -/
theorem checked_fields (hm : 0 < m) :
    ∃ C E C' E' : ℕ, ∀ (nSites M nSeeds k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w) (code : A ↪ Fin (2^k))
      (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A) (guess : A → Fin e.count → Fin w → σ),
      nSeeds ≤ 2^w → ∃ f : Frame σ (CableFields e A M w ⊕ Unit),
        f.size ≤ roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
          (PublicPopulation.offsets p).size (PublicPopulation.frame p code).size ∧
        ∀ {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A)
          (positive : pack.layout.Edge → Bool) (oldSite : pack.layout.Site ↪ Fin nSites)
          (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          Ready e p col code seed pack bin positive oldSite slot dummy x →
          let L := densePack pack slot
          let label := CutCircuit.denseBin pack.layout slot bin
          let j := blocks L.layout label perm m
          let words := fun a t i => x (guess a t i)
          let orient := positive ∘ (Names.denseSlot pack.layout slot).symm
          (f.eval x (.inr ()) = true ↔ Accepted e j words) ∧
          ∀ (first : Fin D × Bool) (q : Counts e L label perm),
            (∀ a t, (q a).val t = value (words a t)) → ∀ {B : Type*}
              (sites : Fin (siteCapacity e nSites nSeeds) × B → Bool),
            SourceData e L label perm orient oldSite (CutCircuit.denseRows pack.layout slot)
              seed dummy first q (Sum.elim sites (f.eval x ∘ Sum.inl)) := by
  obtain ⟨C,E,old⟩ := old_directory_frames e hm
  obtain ⟨C',E',hist⟩ := histogram_frames e hm
  refine ⟨C,E,C',E',fun nSites M nSeeds k w A σ _ _ p col code seed perm guess hn => ?_⟩
  obtain ⟨d,hd,ed⟩ := old nSites M nSeeds k w p col code seed perm hn
  obtain ⟨h,hh,eh⟩ := hist M k w p code perm guess
  let rows := parallelFrame d h
  let fields : Frame (CableFields e A M w) (A × Option (Fin e.count) × Fin w) := Frame.initial Sum.inr
  obtain ⟨test,ht,et⟩ := exists_checks e w fields
  let flag := (allChecks A).subst test
  let result := flag.withInput.subst rows
  refine ⟨result,?_,?_⟩
  · simp only [result,Frame.subst_size,Frame.withInput_size,rows,parallelFrame_size,flag]
    have hflag := allChecks_size A
    simp only [fields,Frame.initial_size,zero_add] at ht
    dsimp only [roundSourceCost]
    omega
  · intro P bits pack bin positive oldSite slot x dummy hx L label j words orient
    have hpos : 1 ≤ widthMultiplier e := Nat.le_add_right _ _
    have fit (a : A) : count pack.layout bin a < 2^w :=
      (Nat.le_mul_of_pos_left _ hpos).trans_lt (hx.room a)
    have hdir := ed pack bin positive oldSite slot x dummy hx.population fit hx.widths
      hx.occupied hx.orientation hx.endpoints hx.padding
    obtain ⟨hj,hg⟩ := eh pack.layout bin slot x hx.population fit
    have hsource (i : CableFields e A M w) : result.eval x (.inl i) = rows.eval x i := by
      simp only [result,Frame.subst_eval,Frame.withInput_eval_inl]
    have hcheck : result.eval x (.inr ()) = true ↔ ∀ a, test.eval (rows.eval x) a = true := by
      rw [show result.eval x (.inr ()) = (allChecks A).eval (test.eval (rows.eval x)) () by
        simp [result,flag,Frame.subst_eval],allChecks_eval]
    have hraw : fields.eval (rows.eval x) = h.eval x := by
      funext i
      simp [fields,rows]
    constructor
    · rw [hcheck,et,hraw]
      simp only [hj,hg,j,L,label,words,densePack]
    · intro first q hq B sites
      constructor
      · intro r
        have hleft : (fun t => Sum.elim sites (result.eval x ∘ Sum.inl) (.inr (.inl (r,.inl t)))) =
            fun t => d.eval x (r,.inl t) := by
          funext t
          simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inl]
        have hright : (fun t => value (fun z => Sum.elim sites (result.eval x ∘ Sum.inl)
            (.inr (.inl (r,.inr (t,z)))))) = fun t => value (fun z => d.eval x (r,.inr (t,z))) := by
          funext t
          simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inl]
        rw [hleft,hright]
        exact hdir r
      · intro a t
        simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inr]
        cases t with
        | none => exact hj a
        | some t => simpa only [hg,words,Option.elim_some] using (hq a t).symm
      · apply physical_width_fits e L label perm orient first q oldSite _ seed.toEmbedding
        intro a
        exact (Nat.mul_le_mul_left _ (CutCircuit.dense_count pack.layout slot bin a).le).trans_lt (hx.room a)

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCompiledCandidateTables

/-! # Compiling all input packs' candidate population tables

Each candidate histogram uses the cable names reserved for its own pack.
The physical input wires are common, so every pack can read the retained
output of the same endpoint join. The total work sums the actual numbers
of reserved rows and charges one tile table per pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

private theorem sum_batch_budget {K : ℕ} (r : Fin K → ℕ) (V A W : ℕ) :
    ∑ i, (r i+V+1)*A*W = ((∑ i, r i)+K*(V+1))*A*W := by
  simp only [←Finset.sum_mul,Nat.add_assoc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_add]

set_option maxHeartbeats 1000000 in
/-- Literal candidate populations in the input bank of the full deck selection sequence. -/
theorem packTables_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ)
      {U : Fin copies → Type*} [∀ i, Fintype (U i)] {σ : Type*} [Fintype σ]
      (a : ∀ i, CandidatePins (↥B.types) (U i) σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (PackTables B.Bin q (d+2*n) m w copies),
        (∀ T : ℕ, (∀ i, Fintype.card (U i) ≤ T) → w ≤ Nat.clog 2 (T+1) →
          let V := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ 1 + ((∑ i, Fintype.card (U i))+copies*(V+1))*A*(Nat.clog 2 (T+V+2)+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : ∀ i, (input i).layout.Edge ↪ U i) (x : σ → Bool),
          (∀ i, CandidateReads B enum (a i) input active sites L i (slot i) x hd) →
          let bin := fun i j => candidateTag B input active sites L i (perm j) (word j)
          (∀ i j b, SeedIntervals.count (input i).layout (bin i j) b < 2^w) →
          ∀ i j b (g : Fin q → Deck (d+2*n)),
            value (fun k => f.eval x (i,j,b,g,k)) =
              SeedIntervals.count (input i).layout (bin i j) (g ∘ enum.symm,b) := by
  obtain ⟨A,p,one⟩ := candidate_frames B enum perm word
  refine ⟨A,p,?_⟩
  intro d hd w copies U instU σ instσ a
  choose frame size he using fun i => one d hd w (a i)
  obtain ⟨all,hall,run⟩ := exists_parallelFrames frame
  refine ⟨all.select (fun z => ⟨z.1,z.2⟩), ?_, ?_⟩
  · intro T hT hw V
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => size i T (hT i) hw)
    rw [sum_batch_budget] at sum
    exact hall.trans (Nat.add_le_add_left sum 1)
  · intro P bits K input active sites L slot x reads bin fits i j b g
    simp only [Frame.select_eval,run]
    exact he i input active sites L i (slot i) x (reads i) (fits i) j b g

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewOrdinal

/-! # Stable public row ordinals of all four-slot exterior cable candidates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- The two probe bits are stored in high/low order. -/
def bitPair : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

/-- Row-major ordering with the team varying slowest and the probe bits fastest. -/
def slotOrdinal (teams sites : ℕ) : (Fin teams × Fin sites × (Bool×Bool)) ≃ Fin (4*teams*sites) :=
  (((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) bitPair).trans finProdFinEquiv)).trans
    finProdFinEquiv).trans (finCongr (by ring)))

/-- Numeric form of the stable ordinal. -/
theorem slotOrdinal_val {teams sites : ℕ} (u : Fin teams) (s : Fin sites) (a b : Bool) :
    (slotOrdinal teams sites (u,s,a,b)).val = (u.val*sites+s.val)*4 + 2*a.toNat + b.toNat := by
  cases a <;> cases b <;> change _ + (sites*4)*u.val = _ <;>
    simp [bitPair,finTwoEquiv,finProdFinEquiv] <;> ring

/-- The stable exterior directory is appended after the fixed old cable rectangle. -/
def appendedSlot (old teams sites : ℕ) (x : Fin teams × Fin sites × (Bool×Bool)) : Fin (old+4*teams*sites) :=
  Fin.natAdd old (slotOrdinal teams sites x)

/-- Decoding by quotient and remainder returns the original team, site and both probes. -/
theorem appendedSlot_decode (old : ℕ) {teams sites : ℕ} (u : Fin teams) (s : Fin sites) (a b : Bool) :
    let idx := (appendedSlot old teams sites (u,s,a,b)).val - old
    idx/4/sites = u.val ∧ idx/4%sites = s.val ∧ idx%4/2 = a.toNat ∧ idx%4%2 = b.toNat := by
  have hs : 0 < sites := Nat.zero_lt_of_lt s.isLt
  dsimp only
  have addr : (appendedSlot old teams sites (u,s,a,b)).val = old+(slotOrdinal teams sites (u,s,a,b)).val := rfl
  rw [addr,Nat.add_sub_cancel_left,slotOrdinal_val]
  have digit : 2*a.toNat+b.toNat < 4 := by cases a <;> cases b <;> decide
  have parts : (2*a.toNat+b.toNat)/2 = a.toNat ∧ (2*a.toNat+b.toNat)%2 = b.toNat := by
    cases a <;> cases b <;> decide
  rw [Nat.add_assoc,Nat.mul_comm _ 4,Nat.mul_comm u.val sites]
  simp only [Nat.mul_add_div (by decide : 0 < 4),Nat.div_eq_of_lt digit,Nat.add_zero,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt digit,Nat.mul_add_div hs,Nat.div_eq_of_lt s.isLt,Nat.mod_eq_of_lt s.isLt,
    parts.1,parts.2,true_and]

/-- Each physical nonempty interval has its actual unique row in the appended
directory. All reserved probe positions fit even when no interval occupies them. -/
def pieceOrdinal {R r literal stride link g : ℕ} (old sites : ℕ) (hg : 0 < g)
    (small : g ≤ link) (fit : literal+R*link ≤ stride) (room : r*stride ≤ sites*g) :
    Pieces (fieldStart (R := R) (r := r) literal stride link) g link ↪ Fin (old+4*(R+1)*sites) where
  toFun c := appendedSlot old (R+1) sites (index sites hg fit room c)
  inj' := by
    intro a b eq
    apply index_injective sites hg small fit room
    apply (slotOrdinal (R+1) sites).injective
    apply Fin.ext
    have h := congrArg Fin.val eq
    change old+_ = old+_ at h
    exact Nat.add_left_cancel h

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelScratch

/-! # Allocation and word room for the complete contiguous chooser scratch region -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open TeamScales MeanChoice Filter

/-- Lay out labels, heads, paired nodes, demand and both mean arrays consecutively
starting at `base`, above the geometry and delivery producers. -/
def Layout.placed (l : Layout) (base : ℕ) : Layout :=
  let heads := base+l.cells
  let nodes := heads+l.cells
  let data := nodes+8*l.cableCount
  let cableMean := data+l.cells
  {l with heads,nodes,data,cableMean,dataMean := cableMean+l.labels^2}

/-- One-past-end address of the six arrays, including the output labels. -/
def scratchEnd (l : Layout) (base : ℕ) :=
  base+3*l.cells+8*l.cableCount+l.labels^2+l.labels

/-- Contiguous placement satisfies each disjointness requirement of the native initializer. -/
theorem Layout.allocated_placed (l : Layout) (base : ℕ) (cab : l.cables+l.cableCount*3 ≤ base)
    (del : l.deliveries+l.deliveryCount*7 ≤ base) : Allocated (l.placed base) := by
  constructor <;> dsimp only [Layout.placed] <;> (try rw [pow_two]) <;> omega

/-- Word address immediately following the final populated mean array. -/
theorem Layout.placed_end (l : Layout) (base : ℕ) :
    (l.placed base).dataMean+l.labels = scratchEnd l base := by
  unfold placed scratchEnd; ring

/-- Allocation never needs more words than the initializer's clock allowance. -/
theorem scratchEnd_le_init (l : Layout) (base : ℕ) : scratchEnd l base ≤ base+initTicks l := by
  unfold scratchEnd initTicks
  omega

/-- On the manuscript clock the whole chooser region occupies at most `nr` words
after the geometry and input-array high-water address. -/
theorem scratchEnd_le_polynomial (l : Layout) (base d n r z : ℕ) (m : ℕ → ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (old : base ≤ (2*n*r)^d)
    (clock : (directoryTicks l z m : ℝ) < r*(n:ℝ)^(95/100 : ℝ)) :
    scratchEnd l base ≤ (2*n*r)^(d+2) := by
  let X := 2*n*r
  have two : 2 ≤ X := by
    have hp : 0 < n*r := Nat.mul_pos hn hr
    dsimp [X]; rw [Nat.mul_assoc]; omega
  have hnr : n*r ≤ X := by dsimp [X]; rw [Nat.mul_assoc]; omega
  have pow : (n:ℝ)^(95/100 : ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
      (show (95/100 : ℝ) ≤ 1 by norm_num)
  have cl := clock.le.trans (mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg r))
  have max : directoryTicks l z m ≤ n*r := by rw [mul_comm] at cl; exact_mod_cast cl
  have budget : initTicks l ≤ directoryTicks l z m := Nat.le_add_right ..
  have h₁ : base ≤ X^(d+1) := old.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have h₂ : n*r ≤ X^(d+1) := hnr.trans (Nat.le_self_pow (by omega) _)
  calc
    scratchEnd l base ≤ base+initTicks l := scratchEnd_le_init ..
    _ ≤ X^(d+1)+X^(d+1) := Nat.add_le_add h₁ ((budget.trans max).trans h₂)
    _ = X^(d+1)*2 := by omega
    _ ≤ X^(d+1)*X := Nat.mul_le_mul_left _ two
    _ = _ := (pow_succ X (d+1)).symm

/-- All allocated addresses and all volume and score words fit simultaneously
from a polynomial producer base and the actual clock and volume bounds. -/
theorem eventually_scratch_word {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (B d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base z (l : Layout) (m : ℕ → ℕ),
      1 ≤ r → R ≤ n → logWidth r n^2 ≤ w → base ≤ (2*n*r)^d → l.labels = labelCount α a n →
      (directoryTicks l z m : ℝ) < r*(n:ℝ)^(95/100 : ℝ) →
      inputWidth l m ≤ B*(exterior ξ r n*R+1) →
      scratchEnd l base + wordEnvelope l.labels (inputWidth l m) < 2^w := by
  filter_upwards [eventually_envelope hα a small hξ B (d+2),eventually_ge_atTop 1] with n word hn
  intro r R w base z l m hr hR hw old Z clock volume
  rw [Z]
  exact word r R w _ _ hr hR hw (scratchEnd_le_polynomial l base d n r z m hn hr old clock) volume

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryTableReservation

/-! # Reserving a fixed gate count for a geometry program

The packet circuit may encode absolute addresses derived from the very
allocation containing its gates. Choose a public gate ceiling first, compile
at the resulting addresses, and append unused false AND gates up to that
ceiling. All original gate indices, output addresses and Boolean values
remain available at their genuine positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding.Table

open VPVNP BooleanTranscript VPVNP.BurstRAM DiagonalResidueRAM
openGroupedPrivate OAI.Computability.VPVNP.CircuitComposition (read_reindex)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0156 (refChunks)

variable {σ : Type*} {o b n : ℕ}

private def appendFalse (p : BooleanTranscript.Program σ n) : (extra : ℕ) → BooleanTranscript.Program σ (n+extra)
  | 0 => p
  | k+1 => (appendFalse p k).snoc (.and (.const false) (.const false))

private theorem appendFalse_run (p : BooleanTranscript.Program σ n) (x : σ → Bool) (extra : ℕ) :
    (appendFalse p extra).run x ∘ Fin.castAdd extra = p.run x := by
  funext i
  induction extra with
  | zero => rfl
  | succ k ih =>
    simpa only [Function.comp_apply,appendFalse,BooleanTranscript.Program.run,← Fin.castSucc_castAdd,Fin.snoc_castSucc] using ih

/-- Pad only the physical AND/NOT table. The selected references keep their
original numerical gate indices. -/
def reserve (t : Table σ o b) (ceiling : ℕ) : Table σ o b :=
  let extra := ceiling-t.size
  ⟨t.size+extra,appendFalse t.program extra,t.valid.reindex (Fin.castAdd extra),
    fun i j => (t.bit i j).reindex (Fin.castAdd extra)⟩

/-- The reserved count equals the exact numerical ceiling whenever the
proved compilation bound fits that ceiling. -/
theorem reserve_size (t : Table σ o b) (ceiling : ℕ) (fit : t.size≤ceiling) :
    (t.reserve ceiling).size=ceiling := by change t.size+(ceiling-t.size)=_; omega

/-- The returning guard agrees on every input, including rejecting branches. -/
theorem reserve_valid (t : Table σ o b) (ceiling : ℕ) (x : σ → Bool) :
    GeometryOutput.validBit (t.reserve ceiling) x=GeometryOutput.validBit t x := by
  change (t.valid.reindex _).read id x ((appendFalse t.program _).run x) = t.valid.read id x (t.program.run x)
  rw [read_reindex,appendFalse_run]

/-- Every projected bit retains the value of its original reference. -/
theorem reserve_bit (t : Table σ o b) (ceiling : ℕ) (x : σ → Bool) (i : Fin o) (j : Fin b) :
    ((t.reserve ceiling).bit i j).read id x ((t.reserve ceiling).program.run x) =
      (t.bit i j).read id x (t.program.run x) := by
  change ((t.bit i j).reindex _).read id x ((appendFalse t.program _).run x) = _
  rw [read_reindex,appendFalse_run]

/-- Reserving additional gates does not shift any actual output's absolute
address in the native valuation bank. -/
theorem reserve_address {u v : ℕ} (t : Table (Fin u ⊕ Fin v) o b) (ceiling base : ℕ) :
    address base (t.reserve ceiling).valid = address base t.valid ∧
      ∀ i j, address base ((t.reserve ceiling).bit i j) = address base (t.bit i j) := by
  have addr {n : ℕ} (r : Ref Bool (Fin u ⊕ Fin v) n) (d : ℕ) :
      address base (r.reindex (Fin.castAdd d)) = address base r := by
    cases r with
    | var i => cases i <;> rfl
    | const | gate => rfl
  exact ⟨addr _ _,fun i j => addr _ _⟩

/-- The entire serialized output-address suffix is the original row-major
gather directory, including the guard word, at the new fixed packet end. -/
theorem reserve_referenceWords {u v : ℕ} (t : Table (Fin u ⊕ Fin v) o b) (ceiling W base : ℕ) :
    GeometryOutput.referenceWords W base (t.reserve ceiling) = GeometryOutput.referenceWords W base t := by
  obtain ⟨guard,ports⟩ := t.reserve_address ceiling base
  simp only [GeometryOutput.referenceWords,guard,List.map_flatten,refChunks,List.map_ofFn,Function.comp_def,List.map_reverse]
  simp only [ports]

end GeometryFrameEncoding.Table

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteScalarCell

/-! # Reconstructing a checked cell weight at a fetched private opcode

The actual scalar-returning private call receives the same binary reports that
the sparse cell directory checked. For each physical assignment this recovers
the product of its field entries. Summing the joint reports gives each repeated
box its true contraction factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldScalar

open Crossing CellSparse FieldDirectory.Copies
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0159 (bank_claim)

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F] {copies w d : ℕ}

/-- The exact field multiplier of the validated count bits of a repeated cell. -/
theorem checked_product (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Index F → Fin d → Bool) :
    let B := directory N sites table copies d
    let z := bank N a x (claimBits d c)
    (B.weight z : F) * (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) =
      scan N sites table d a x c := by
  intro B z
  rw [scan,FieldPowers.evaluate]
  apply congrArg ((B.weight z : F) * ·)
  let eqn : Index F ≃ Fin B.reportedCounts.length := finCongr (by simp [B,directory])
  rw [← eqn.prod_comp (fun i => scalar N sites table copies d i ^ FieldPowers.digits (B.reportedCounts[i].map z))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hv : scalar N sites table copies d (eqn i) = (Fintype.equivFin F).symm i := by
    unfold scalar
    exact congrArg (Fintype.equivFin F).symm (Fin.ext rfl)
  rw [hv]
  have he : (B.reportedCounts[eqn i]).map z = List.ofFn (c i) := by
    change ((List.ofFn fun v : Index F => List.ofFn (claimAddress N copies d v))[eqn i]).map z = _
    simp only [Fin.getElem_fin,List.getElem_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    change bank N a x (claimBits d c) (claimAddress N copies d i j) = c i j
    exact bank_claim ..
  rw [he]

/-- At any setting of the count bits, evaluating the concrete field return
on the actual RAM words gives the same multiplier as the cell's power scanner. -/
theorem event_cell (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Index F → Fin d → Bool) (hw : 0<w) (e : TeamRAM.Event w) (fuel : ℕ)
    (words : e.old = burst F w (fun i => List.ofFn (c i))) (choices : e.choices = [])
    (fits : Fintype.card F*(2*d+1)+Fintype.card F < fuel) :
    let B := directory N sites table copies d
    let z := bank N a x (claimBits d c)
    (B.weight z : F) * (FieldProcessor.returned (routine F) (output F) fuel e).getD 0 =
      scan N sites table d a x c := by
  intro B z
  let counts := fun i : Index F => List.ofFn (c i)
  have hl := packet_length F counts d (by simp [counts]) (Fintype.card F) le_rfl
  rw [event_value F hw counts fuel e words (hl ▸ fits), choices]
  change (B.weight z : F) * (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (counts i)) = _
  exact checked_product N sites table a x c

/-- The two actual callback factors, the signed directory acceptance and the
field-valued private return, recover all repeated local site entries once. -/
theorem sum_events (sites : List N.Site) (table : N.Tables F) (hw : 0<w)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (fuel : ℕ) :
    let d := Nat.clog 2 (copies*sites.length+1)
    ∀ e : (Index F → Fin d → Bool) → TeamRAM.Event w,
      (∀ c, (e c).old = burst F w (fun i => List.ofFn (c i)) ∧ (e c).choices = []) →
      Fintype.card F*(2*d+1)+Fintype.card F < fuel →
      (∑ c, ((directory N sites table copies d).weight (bank N a x (claimBits d c)) : F) *
        (FieldProcessor.returned (routine F) (output F) fuel (e c)).getD 0) =
      ∏ i, (sites.map (N.read table (a i) (x i))).prod := by
  intro d e he hf
  have each c := event_cell N sites table a x c hw (e c) fuel (he c).1 (he c).2 hf
  exact (Finset.sum_congr rfl fun c _ => each c).trans (sum_scan N sites table a x)

end FieldScalar

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan

/-! # The native reads and writes for one live sparse exterior interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- A list marker and canonical binary gap precede an arbitrary next output
field. The caller has both the real prefix execution and its bit image. -/
theorem prefix_then {next : Code} {suffix : List Bool} {f : ℕ} (s : Bank w) (m : Memory w)
    (v : Reg) (b : Bool) (a : ℕ) (const : Constants (readings s)) (distinct : v ≠ 20)
    (bit : readings s v=b.toNat) (count : readings s 16=a)
    (room : readings s 20+1+(codeWord a.bits).length<2^w)
    (more : ∀ t mt es, Runs pub mac (.seq (emit false v) gap) s m es t mt →
      Output (.ofWords s m) ([b]++codeWord a.bits) (.ofWords t mt) →
      BoundedRun pub mac next t mt f (Output (.ofWords t mt) suffix)) :
    BoundedRun pub mac (.seq (emit false v) (.seq gap next)) s m (4+(11*a.bits.length+3+f))
      (Output (.ofWords s m) (b::(codeWord a.bits++suffix))) := by
  obtain ⟨es,t,mt,r,hr,first⟩ := marker_run (pub:=pub) (mac:=mac) v b s m const distinct bit (by omega)
  have cursor : readings t 20=readings s 20+1 := first.cursor
  obtain ⟨fs,z,mz,g,hg,second⟩ := gap_run (pub:=pub) (mac:=mac) t mt a
    (keeps_constants r (by rfl) (by rfl) (by rfl) const)
    ((congrArg Fin.val (r.keepsReg (by rfl : (emit false v).keeps 16=true))).trans count) (by omega)
  obtain ⟨gs,u,mu,q,hq,third⟩ := more z mz _ (r.seq g) (first.append second)
  refine ⟨_,_,_,r.seq (g.seq q),?_,first.append (second.append third)⟩
  rw [show traceCost (es++(fs++gs))=traceCost es+traceCost (fs++gs) from VPVNP.RAMBuckets.cost_append ..,
    show traceCost (fs++gs)=traceCost fs+traceCost gs from VPVNP.RAMBuckets.cost_append ..]
  omega

/-- All three addresses and their values are the true physical descriptor. -/
structure Row {w : ℕ} (m : Memory w) (atWord : ℕ) (s : Span) : Prop where
  logical : readings m atWord=s.start
  physical : readings m (atWord+1)=s.source
  length : readings m (atWord+2)=s.bits.length

/-- Native execution for one complete span. The descriptor cursor advances
three words and the logical cursor advances directly to the end of the live
bits. The trace bound depends on the binary width of the gap. -/
theorem span_run (s : Bank w) (m : Memory w) (r : Span) (p pos : ℕ)
    (const : Constants (readings s)) (atRow : readings s 21=p) (logical : readings s 26=pos)
    (row : Row m p r) (ordered : pos ≤ r.start)
    (input : r.Reads m)
    (tableFit : p+3<2^w) (srcFit : r.source+r.bits.length<2^w) (logicalFit : r.stop<2^w)
    (apart : CompactWrite.Disjoint r.source r.bits.length (readings s 20)
      (1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length))
    (dstFit : readings s 20+1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length<2^w) :
    BoundedRun pub mac span s m (19+11*(r.start-pos).bits.length+7*r.bits.length) (fun z =>
      z.reg 21=p+3 ∧ z.reg 26=r.stop ∧
      Output (.ofWords s m) (true::(codeWord (r.start-pos).bits++codeWord r.bits)) z) := by
  have fit : loadSpan.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config:={decide:=true}) [loadSpan,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,
      addressOpFits,const.2.1,atRow,logical,row.logical,row.physical,Nat.add_assoc,row.length]
    change r.start+r.bits.length<2^w at logicalFit
    omega
  obtain ⟨es,t,q,hq,eq⟩ := loadSpan.runReadOnly pub mac m s fit
  have regs : readings t 14=r.source ∧ readings t 15=r.source+r.bits.length ∧
      readings t 16=r.start-pos ∧ readings t 21=p+3 ∧ readings t 26=r.stop := by
    simp (config:={decide:=true}) [eq,loadSpan,Code.block,Code.evalNat,addressOp,const.2.1,
      atRow,logical,row.logical,row.physical,Nat.add_assoc,row.length,Span.stop]
  obtain ⟨src,past,num,ptr,logical'⟩ := regs
  have constants := keeps_constants q (by decide) (by decide) (by decide) const
  have dst : readings t 20=readings s 20 := congrArg Fin.val (q.keepsReg (by decide))
  have pref := prefix_then (pub:=pub) (mac:=mac) (next:=value) (suffix:=codeWord r.bits)
    (f:=7*r.bits.length+3) t m 1 true (r.start-pos) constants (by decide) constants.2.1 num
    (by omega) (fun u mu fs qr eff => by
      have offset : readings u 20=readings t 20+(1+(codeWord (r.start-pos).bits).length) := by
        simpa [NatState.ofWords,Nat.add_comm 1] using eff.cursor
      have source : readings u 14=r.source := (congrArg Fin.val (qr.keepsReg (by decide))).trans src
      have last : readings u 15=r.source+r.bits.length := (congrArg Fin.val (qr.keepsReg (by decide))).trans past
      have disj := split_apart apart
      apply value_run u mu r.bits (keeps_constants qr (by decide) (by decide) (by decide) constants)
        (by omega)
      · rw [source]
        apply eff.source _ input
        simpa [dst,Nat.add_comm 1] using disj.1
      · simpa [source,offset,dst] using disj.2
      · omega)
  obtain ⟨fs,u,mu,g,hg,effect⟩ := pref
  refine ⟨_,u,mu,q.seq g,?_,(congrArg Fin.val (g.keepsReg (by decide))).trans ptr,
    (congrArg Fin.val (g.keepsReg (by decide))).trans logical',?_⟩
  · change traceCost es ≤ 9 at hq
    rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact ⟨effect.cursor.trans (congrArg (·+_) dst),effect.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCellTrace

/-! # Native field factors of fully assigned sparse cells

A repeated site box has one physical subtotal report. On its unique passing
bit pattern, the fixed one-tape private scanner returns the actual product of
the selected fine-table entries. Its fetched event contributes that terminal
scalar to the physical program-counter-dependent path product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open Crossing VPVNP RAMTape BurstRAM FieldDirectory TeamPrivateTape FieldProcessor RoutingISA
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0091 (prod_counted)

private theorem return_mono {Q Γ : Type} {V : Type*} {m : ℕ} (P : TapeTable Q Γ m) (blank : Γ)
    (weight : FieldSelect.Return Q Γ V m) {small big : ℕ} {q : Q} {s : Fin m → SymbolTape Γ}
    {bs : List Bool} {z : V} (h : FieldSelect.nativeReturn P blank weight small q s bs = some z)
    (hle : small ≤ big) : FieldSelect.nativeReturn P blank weight big q s bs = some z := by
  induction small generalizing big q s bs with
  | zero => simp [FieldSelect.nativeReturn] at h
  | succ t ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    cases hp : P q (fun i => (s i).head) with
    | halt => simpa only [FieldSelect.nativeReturn,hp] using h
    | one => simp only [FieldSelect.nativeReturn,hp] at h ⊢; exact ih h (by omega)
    | two =>
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,hp] at h
      | cons b bs =>
        simp only [FieldSelect.nativeReturn,hp] at h ⊢
        exact ih h (by omega)

variable {F : Type*} [Field F] [Fintype F] {k width w : ℕ}

/-- The actual scalar return from a packed RAM event, with any legal larger clock,
requires no private guesses and equals the field product of its count bits. -/
theorem returned_count_burst (hk : 0 < k) (hw : 0 < w) (v : Fin k → F)
    (c : Fin width → Fin k → Bool) (ev : TeamRAM.Event w) (fuel : ℕ)
    (clock : 2*((2*k+1)*width+2) ≤ fuel) (old : ev.old = CompactFrame.pack w (Burst.payload c)) (z : F) :
    FieldProcessor.returned (Burst.macroFor v) (terminalOutput Burst.result) fuel ev = some z ↔
      ev.choices = [] ∧ z = ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i) := by
  rw [FieldProcessor.returned,old]
  constructor
  · intro h
    apply (Burst.native_burst_return hk hw v c fuel ev.choices z).mp
    exact return_mono _ _ _ h (by omega)
  · intro h
    apply return_mono _ _ _ ((Burst.native_burst_return hk hw v c 0 ev.choices z).mpr h)
    simpa using clock

private theorem bitDigits {n : ℕ} (a : Fin n → Bool) :
    FieldPowers.digits (List.ofFn a) = ((RAMSerialization.wordBits n).symm a).val := by
  let x := (RAMSerialization.wordBits n).symm a
  have eq : List.ofFn a = BurstRAM.wordBits x :=
    congrArg List.ofFn ((RAMSerialization.wordBits n).apply_symm_apply a).symm
  rw [eq]
  have digits (xs : List Bool) : FieldPowers.digits xs = TapeWord.value xs := by
    induction xs <;> simp [FieldPowers.digits,TapeWord.value, *]
  rw [digits,TapeWord.value_wordBits]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {copies : ℕ} (sites : List N.Site) (tbl : N.Tables F) (a : Fin copies → N.Assignment)
  (x : Fin copies → Ports bits)

omit [Fintype P] in
/-- The report's exact IDs and multiplicities give the local entry product in copy and site order. -/
theorem counted_burst_product (c : Fin (Fintype.card F) → Fin width → Bool)
    (valid : ∀ j, (Copies.ids N sites tbl a x).count j.val = ((RAMSerialization.wordBits width).symm (c j)).val) :
    (∏ j, ((Fintype.equivFin F).symm j)^FieldPowers.digits (List.ofFn (c j))) =
      (Copies.entries N sites tbl a x).prod := by
  simp only [bitDigits,← valid]
  have inRange (i : ℕ) (hi : i ∈ Copies.ids N sites tbl a x) : i < Fintype.card F := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    exact Fin.isLt _
  rw [← prod_counted (Fintype.equivFin F).symm _ inRange]
  have he (z : F) : FieldPowers.entry (Fintype.equivFin F).symm (Fintype.equivFin F z).val = z := by
    simp [FieldPowers.entry]
  simp [Copies.ids,List.map_map,Function.comp_def,he]

/-- At every fixed set of internal cable words and external ports, precisely one
sparse count report passes. Its actual native burst execution contributes the
correct field product and consumes the empty private tape. -/
theorem unique_report_native (hw : 0 < w) (fit : copies*sites.length < 2^width) :
    ∃! c : Fin (Fintype.card F) → Fin width → Bool,
      CellSparse.countsValid (Copies.bank N a x (Copies.claimBits width c))
        (Copies.directory N sites tbl copies width).reportedCounts
        ((Copies.ids N sites tbl a x).map fun i => (false,some i)) ∧
      ∀ (ev : TeamRAM.Event w) fuel, 2*((2*Fintype.card F+1)*width+2) ≤ fuel →
        ev.old = CompactFrame.pack w (Burst.payload fun i j => c j i) →
        ∀ z : F, FieldProcessor.returned (Burst.macroFor (Fintype.equivFin F).symm)
          (terminalOutput Burst.result) fuel ev = some z ↔
          ev.choices = [] ∧ z = ∏ i : Fin copies, (sites.map (N.read tbl (a i) (x i))).prod := by
  obtain ⟨c,hc,unique⟩ := Copies.unique_claims N sites tbl width fit a x
  refine ⟨c,⟨hc,?_⟩,fun other ho => unique other ho.1⟩
  intro ev fuel clock old z
  rw [returned_count_burst Fintype.card_pos hw _ _ ev fuel clock old z]
  rw [counted_burst_product N sites tbl a x c ((Copies.counts_iff ..).mp hc), Copies.entries_prod]

/-- The fetched private invocation multiplies the remaining architectural path by the
selected scalar product. All register choices and reads in the continuation are retained. -/
theorem pathProduct_count_call {pc reg arg routines : ℕ}
    (v : Fin k → F) (hk : 0 < k) (hw : 0 < w) (c : Fin width → Fin k → Bool)
    (M : TeamOpcode.Program pc reg arg routines) (pub : Fin arg → Word w)
    (lib : Fin routines → TeamSite.Macro (CellMacro.StackTape.Control (Burst.State k (Fintype.card F)) 1)
      (Option Bool) 1 CellDispatch.PrivateCell.symbolWidth)
    (ret : FieldProcessor.Returns (CellMacro.StackTape.Control (Burst.State k (Fintype.card F)) 1) (Option Bool) F 1 routines)
    (fuel : ℕ) (s next : TeamOpcode.State w pc reg) (ev : TeamRAM.Event w) (es : List (TeamRAM.Event w))
    (routine : Fin routines) (addr len target) (tag : (TeamOpcode.prepare M pub s).1 = .call routine addr len target)
    (installed : lib routine = Burst.macroFor v) (out : ret routine = terminalOutput Burst.result)
    (adv : (M.fetch pub (TeamSiteEvents.macros lib fuel) s).advance ev.choices ev.old = some (next,ev.sign))
    (clock : 2*((2*k+1)*width+2) ≤ fuel) (old : ev.old = CompactFrame.pack w (Burst.payload c))
    (tape : ev.choices = []) :
    pathProduct M pub lib ret fuel s (ev::es) =
      (∏ i, (v i)^FieldPowers.digits (List.ofFn fun j => c j i)) * pathProduct M pub lib ret fuel next es := by
  have got := (returned_count_burst hk hw v c ev fuel clock old _).mpr ⟨tape,rfl⟩
  simp only [pathProduct,foldEvents,adv,tag,eventWeight,installed,out,got,Option.getD_some]

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSpecializedChart

/-! # The same finite-field scalar advice in a fixed geometric replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} (chart : AdvisedBranch R)

omit [Fintype ι] in
/-- The finite chart's shortening entries satisfy every integral relation in
the reference field. They occupy the first block of the shared scalar advice. -/
theorem AdvisedBranch.preserves_paid (f : MvPolynomial G.Entry ℤ)
    (h : eval₂Hom (Int.castRingHom K) G.entry f = 0) :
    eval₂Hom (Int.castRingHom chart.E) (chart.gadgets ∘ Sum.inl) f = 0 := by
  have hf := chart.preserves_tables (rename (Sum.inl : G.Entry → G.Entry ⊕ ι) f)
  simpa [AdvisedBranch.gadgets, eval₂Hom_rename, Function.comp_def, h] using hf

/-- The paid identity interpreted by the reader in this chart. Its public
histogram count, layouts and widths are those of the fixed reference identity. -/
noncomputable def AdvisedBranch.shortening : PaidIdentity chart.E D m :=
  G.specialize (chart.gadgets ∘ Sum.inl) chart.preserves_paid

omit [Fintype ι] in
/-- The reader fetches the shortening scalar at its exact joint table position. -/
theorem AdvisedBranch.shortening_entry (a : G.Entry) :
    chart.shortening.entry a = chart.gadgets (.inl a) := rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end
