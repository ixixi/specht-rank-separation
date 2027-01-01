module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0181
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0033

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationCandidateRows

/-! # Stable rows for the candidate population of one physical pack

Every candidate reads the same active cable rows. Only the sampled motion
changes between candidates. The deck posttranslation in these histograms
is the identity, supplied by two shared Boolean literals in each row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Wires of the stable cable table belonging to one pack. -/
structure CandidatePins (T U σ : Type*) (q deep w : ℕ) where
  /-- Active charged segment. -/
  live : U → σ
  /-- Binary cable width. -/
  width : U → Fin w → σ
  /-- One-hot catalog type of the oriented segment. -/
  kind : U → T → σ
  /-- Product tile of the source endpoint. -/
  source : U → ProductSlots q deep → σ

variable {D q d n w copies : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {U σ : Type*} (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w)
    {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites) (i : Fin copies)
    (slot : (input i).layout.Edge ↪ U) (x : σ → Bool)

/-- Occupied rows retain the original charge, width, type and source. -/
structure CandidateReads (hd : 1 ≤ d) : Prop where
  /-- The physical charge bit of a named old edge. -/
  live : ∀ e, x (a.live (slot e)) = active i e
  /-- Reserved names without edges are inactive. -/
  empty : ∀ u, u ∉ Set.range slot → x (a.live u) = false
  /-- Width words of the active old edges. -/
  widths : ∀ e, active i e → value (x ∘ a.width (slot e)) = (input i).layout.width e
  /-- The oriented catalog type assigned by the endpoint join. -/
  kinds : ∀ e (he : active i e), x ∘ a.kind (slot e) = fun t => decide (t=L.kind ⟨i,e,he⟩)
  /-- Tile of the source site in the deep cover. -/
  sources : ∀ e, active i e → x ∘ a.source (slot e) = productWires _ (fun j =>
    addressAt _ (by omega) ((sites i ((input i).layout.src e)) (enum j)))

private noncomputable def rowOperands [Fintype σ] (u : U) :
    Frame σ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))) :=
  let literals : Frame σ Bool := (Frame.initial (id : σ → σ)).step fun b => .const b
  literals.withInput.select (Sum.elim (.inl ∘ a.kind u) (Sum.elim
    (.inr ∘ productWires _ (1 : Fin q → Deck (d+2*n))) (.inl ∘ a.source u)))

private theorem rowOperands_size [Fintype σ] (u : U) : (rowOperands B a u).size ≤ 2 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (fun b : Bool => .const b) 1
    (fun _ => le_rfl)
  simpa [rowOperands] using h

private theorem rowOperands_eval [Fintype σ] {hd : 1 ≤ d}
    (reads : CandidateReads B enum a input active sites L i slot x hd) (e) (he : active i e) :
    (rowOperands B a (slot e)).eval x = rowInput (L.kind ⟨i,e,he⟩) ((1 : Cube D → Deck (d+2*n)) ∘ enum)
      (fun j => addressAt _ (by omega) ((sites i ((input i).layout.src e)) (enum j))) := by
  funext v
  rcases v with v | (v | v)
  · simpa [rowOperands,rowInput] using congrFun (reads.kinds e he) v
  · simp only [rowOperands,Frame.select_eval,Sum.elim_inr,Sum.elim_inl,Function.comp_apply,
      Frame.withInput_eval_inr,Frame.step_eval,rowInput]
    rfl
  · simpa [rowOperands,rowInput] using congrFun (reads.sources e he) v

/-- Geometric tag of the old pack for a fixed candidate before any deck translation. -/
noncomputable def candidateTag (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    (input i).layout.Edge → Option ((Cube D → Deck (d+2*n)) × B.Bin) :=
  B.tag input active L.kind L.lift i (p,word,1)

set_option maxHeartbeats 1500000 in
/-- One candidate histogram with its literal integral widths. The emitted circuit depends
only on the stable physical table dimensions and pin names. -/
theorem candidateRow_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w),
        (let v := Fintype.card U + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ 1 + Fintype.card U*(C*(d+1)^k) + (Fintype.card U*r*(2*Fintype.card B.Bin+1) +
           2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)) ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (i : Fin copies)
          (slot : (input i).layout.Edge ↪ U) (x : σ → Bool),
          CandidateReads B enum a input active sites L i slot x hd →
          let bin := candidateTag B input active sites L i p word
          (∀ b, SeedIntervals.count (input i).layout bin b < 2^w) → ∀ b,
            value (fun j => f.eval x (b,j)) = SeedIntervals.count (input i).layout bin b := by
  obtain ⟨C,k,rows⟩ := PublicMovedBin.activeMovedBin_frames B enum p word
  refine ⟨2+C,k,?_⟩
  intro d hd w U σ instU instσ a
  obtain ⟨g,hg,sem⟩ := rows d hd
  let row (u : U) := g.subst (rowOperands B a u)
  refine ⟨namedRows enum row (binCode B.Bin) a.live a.width, ?_, ?_⟩
  · have hsize := namedRows_size enum row (binCode B.Bin) a.live a.width
    have hrow (u : U) : (row u).size ≤ (2+C)*(d+1)^k := by
      have h1 : 1 ≤ (d+1)^k := Nat.one_le_pow _ _ (by omega)
      simp only [row, Frame.subst_size,Nat.add_mul]
      exact Nat.add_le_add ((rowOperands_size B a u).trans (Nat.le_mul_of_pos_right _ h1)) hg
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hrow u)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at sum
    exact hsize.trans (Nat.add_le_add_right (Nat.add_le_add_left sum 1) _)
  · intro copies P bits K input active sites L i slot x reads bin fits b
    have mask (e) : (bin e).isSome = active i e := sampledBin_mask _ _ _ _ _ _ _ _ _
    apply namedRows_count (input i).layout enum row (binCode B.Bin) a.live a.width bin slot x
      (fun e => (reads.live e).trans (mask e).symm) reads.empty _ _ fits b
    · intro e b hb
      have he : active i e := by rw [←mask e,hb]; rfl
      obtain ⟨z,hz,hval⟩ := sem input active sites L ⟨i,e,he⟩ 1
      have ez : z = b := Option.some.inj (hz.symm.trans hb)
      subst b
      funext j
      rw [show row (slot e) = g.subst (rowOperands B a (slot e)) from rfl,
        Frame.subst_eval,rowOperands_eval B enum a input active sites L i slot x reads e he,hval]
      cases j with
      | inl j => rfl
      | inr b =>
        by_cases h : b = z.2 <;> simp [PublicMovedBin.binWires,h]
    · intro e b hb
      apply reads.widths
      rw [←mask e,hb]
      rfl

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewFourSlot

/-! # Inverse addresses in the four-slot exterior directory

An occupied interval selects one of the two probes in the low team's
site block and one of the two possible blocks at the high team. Reading
that address recovers its physical team, processor, field rank, remote
block, starting offset and width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

open scoped Classical

variable {R r literal stride link g : ℕ}
private abbrev C := Pieces (fieldStart (R := R) (r := r) literal stride link) g link

/-- The first probe owns a repeated local field. -/
def rightProbe (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : Bool :=
  let A := fieldStart literal stride link c.1 false
  decide (¬(A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link))

/-- The first block at the partner is measured from the local clipped field start. -/
def remoteBase (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : ℕ :=
  let A := fieldStart literal stride link c.1 false
  let B := fieldStart literal stride link c.1 true
  (B+(c.2.val.1*g-A))/g

/-- The other selector distinguishes the two possible blocks at the partner. -/
def nextBlock (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : Bool :=
  decide (c.2.val.2 ≠ remoteBase c)

/-- Addresses are allocated at the low team and at the initial block of that end. -/
def index (V : ℕ) (hg : 0 < g) (fit : literal+R*link ≤ stride) (room : r*stride ≤ V*g)
    (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) :
    Fin (R+1) × Fin V × (Bool × Bool) :=
  (c.1.1.val.1,⟨c.2.val.1,fieldBlock_lt _ _ _ _ V hg fit room c false⟩,rightProbe c,nextBlock c)

private theorem lowRanks (b : Routing.Block (R+1)) :
    b.val.1.val ≤ (fieldRank b false).val ∧
      (fieldRank b false).val+1 = b.val.2.val ∧ (fieldRank b true).val = b.val.1.val := by
  have h : b.val.1.val < b.val.2.val := b.property
  change b.val.1.val ≤ (if b.val.2.val < b.val.1.val then b.val.2.val else b.val.2.val-1) ∧
    (if b.val.2.val < b.val.1.val then b.val.2.val else b.val.2.val-1)+1 = b.val.2.val ∧
    (if b.val.1.val < b.val.2.val then b.val.1.val else b.val.1.val-1) = b.val.1.val
  rw [ite_eq_right (not_lt_of_gt h),ite_eq_left h]
  omega

variable (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g))

/-- Reading the inverse address gives exactly the nonempty, ordered physical
cable interval, including its two actual endpoint names. -/
theorem row_index (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride) :
    row R r literal stride link g c.1.1.val.1.val c.2.val.1 (rightProbe c) (nextBlock c) =
      ⟨true,c.1.2.val,(fieldRank c.1.1 false).val,c.1.1.val.2.val,c.2.val.2,
        (pieceBounds _ _ c).1,pieceWidth _ _ c⟩ := by
  let A := fieldStart literal stride link c.1 false
  let B := fieldStart literal stride link c.1 true
  let i := pieceOffset _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  have h := pieceOffset_blocks _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  change (A+i.val)/g = c.2.val.1 at hl
  change (B+i.val)/g = c.2.val.2 at hr
  let x := c.2.val.1*g + if rightProbe c then g-1 else 0
  have hm : A ≤ x ∧ x < A+link := probe_mem hg small i.isLt hl
  have hd := decode_probe c.1.2 (fieldRank c.1.1 false) x (hg.trans_le small) fit hm
  have ho := remote_eq (B := B) hg hl
  rw [hr] at ho
  change c.2.val.2 = remoteBase c ∨ c.2.val.2 = remoteBase c+1 at ho
  have hnext : remoteBase c+(nextBlock c).toNat = c.2.val.2 := by
    rcases ho with h | h
    · simp [nextBlock,h]
    · simp [nextBlock,h]
  obtain ⟨hu,hpartner,hother⟩ := lowRanks c.1.1
  have hA : c.1.2.val*stride+literal+(fieldRank c.1.1 false).val*link = A := rfl
  have hB : c.1.2.val*stride+literal+c.1.1.val.1.val*link = B := by
    change _ = c.1.2.val*stride+literal+(fieldRank c.1.1 true).val*link
    rw [hother]
  have dup : rightProbe c = false ∨ ¬(A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link) := by
    by_cases hit : A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link
    · exact Or.inl (decide_eq_false (not_not_intro hit))
    · exact Or.inr hit
  have hremote : (B+(c.2.val.1*g-A))/g + (nextBlock c).toNat = c.2.val.2 := hnext
  have hcut := bounds_piece c
  change bounds A B g link c.2.val.1 c.2.val.2 = pieceBounds _ _ c at hcut
  have hwidth := pieceWidth_eq_bounds _ _ hg c
  have hpos := pieceWidth_pos _ _ c
  have hlt : (pieceBounds _ _ c).1 < (pieceBounds _ _ c).2 := by omega
  dsimp only [x] at hd
  dsimp only [row]
  simp only [hd.1,hd.2.2,hA,hB,hremote,hcut,hd.2.1,hu,dup,hlt,c.1.2.isLt,(fieldRank c.1.1 false).isLt,
    hpartner,← hwidth,true_and,decide_true]

/-- Two live intervals cannot occupy the same address, even when some of the
four padded candidates are empty. -/
theorem index_injective (V : ℕ) (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) :
    Function.Injective (index (R := R) (r := r) V hg fit room) := by
  intro a b h
  have ht := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) => x.1) h
  have hs := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) => x.2.1.val) h
  have he := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) =>
    row R r literal stride link g x.1.val x.2.1.val x.2.2.1 x.2.2.2) h
  change row _ _ _ _ _ _ a.1.1.val.1.val a.2.val.1 (rightProbe a) (nextBlock a) =
    row _ _ _ _ _ _ b.1.1.val.1.val b.2.val.1 (rightProbe b) (nextBlock b) at he
  rw [row_index a hg small fit,row_index b hg small fit] at he
  have hproc := congrArg Row.proc he
  have hpartner := congrArg Row.partner he
  have hremote := congrArg Row.remote he
  rcases a with ⟨⟨⟨⟨u,v⟩,hu⟩,i⟩,⟨⟨s,t⟩,h₁⟩⟩
  rcases b with ⟨⟨⟨⟨u',v'⟩,hv⟩,j⟩,⟨⟨s',t'⟩,h₂⟩⟩
  change u = u' at ht
  change s = s' at hs
  change t = t' at hremote
  change v.val = v'.val at hpartner
  change i.val = j.val at hproc
  obtain rfl := Fin.ext hpartner
  obtain rfl := Fin.ext hproc
  subst u'; subst s'; subst t'
  rfl

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankLocationBounds

/-! # Bounds on every installed physical address

A local wire start never exceeds the cell's complete canonical, auxiliary
and supplied slab length, including zero-width wires. A merged box prefix
never exceeds the total number of box entries in that cell. These bounds
apply to every location pin consumed by the public packet program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses
open scoped Classical

private theorem start_le {A : Type*} [Fintype A] (row : A ↪ ℕ) (width : A → ℕ) (a : A) :
    CellSlabs.start row width a ≤ ∑ t, width t :=
  (Nat.le_add_right _ _).trans (CellSlabs.end_le_capacity row width a)

/-- Upper bound on a site's local start of a physical cable, even when the cable is empty. -/
theorem wireBase_le {D k p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin k) (portID : P ↪ Fin p)
    (aux : N.Site → ℕ) (v : {v : N.Site // cell v = c})
    (z : {z : N.Edge // N.src z = v.val ∨ N.dst z = v.val}) :
    wireBase N cell c edgeID portID aux v z ≤ guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
  unfold wireBase
  split
  · apply (start_le _ _ _).trans
    change guessedSize N cell c ≤ _
    omega
  · exact Nat.add_le_add_left (start_le _ _ _) _

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev N := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
variable (seed : S ↪ Fin n) (portID : P ↪ Fin u)
variable (cell : (N e p bin perm positive first q).Site → Fin C)
variable (aux : (N e p bin perm positive first q).Site → ℕ)
variable {τ : Type*} [Fintype τ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w τ)
variable (boxCount : Fin (siteCapacity e s n) → Fin w → τ)
variable (countPin : S × Option (Fin e.count) × Fin w → τ)
variable {x : τ → Bool} (rep : Represents (N e p bin perm positive first q) cell aux
  (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed) portID F x)

include rep in
set_option maxHeartbeats 600000 in
/-- All non-count packet pins are bounded by the maximum of the actual local bit
capacity and the actual number of merged boxes. No positivity of an individual
site or wire width is needed. -/
theorem raw_location_le (U : ℕ) (hw : U < 2^w)
    (cells : ∀ c, let L := N e p bin perm positive first q
      guessedSize L cell c + siteSize L cell c aux + suppliedSize L cell c ≤ U)
    (boxes : ∀ owner, (∑ i : Fin (siteCapacity e s n),
      if value (x ∘ F.owner i) = owner then value (x ∘ boxCount i) else 0) ≤ U)
    (a : S) (z : Σ v : TemplateSite e, Location e v) :
    directoryRaw e seed s k F boxCount countPin x a (.inr z) ≤ U := by
  let L := N e p bin perm positive first q
  let ids := directoryIDs e s k F boxCount
  let counts := Frame.initial countPin
  have fit c := (cells c).trans_lt hw
  have he (r : Raw e) :
      directoryRaw e seed s k F boxCount countPin x a r =
      value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,r,j)) :=
    (install_value e seed s k counts _ ids x a r).symm
  rcases z with ⟨v,(_ | _ | r)⟩
  · rw [he,installed_site_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit]
    let t : L.Site := .inr ⟨a,v⟩
    have hs := siteBase_fits L cell (cell t) (siteRows e p oldSite seed) aux ⟨t,rfl⟩
    have hc := cells (cell t)
    dsimp only at hc
    exact ((Nat.le_add_right _ _).trans hs).trans ((Nat.le_add_right _ _).trans hc)
  · let i := siteSlot e s (seed a) v
    let raw (b : BankBoxOrdinal.Input (siteCapacity e s n) h w) : Bool :=
      b.2.elim (x ∘ F.owner b.1) (x ∘ boxCount b.1)
    have ho (j) : BankBoxOrdinal.ownerWord raw j = value (x ∘ F.owner j) := rfl
    have hc (j) : BankBoxOrdinal.countWord raw j = value (x ∘ boxCount j) := rfl
    have hroom c : (∑ j, if BankBoxOrdinal.ownerWord raw j = c then BankBoxOrdinal.countWord raw j else 0) < 2^w := (boxes c).trans_lt hw
    have hi : value (fun b => ids.eval x (i,b)) = value (fun b => (BankBoxOrdinal.frame _ _ _).eval raw (i,b)) := by
      apply congrArg value
      funext b
      rw [show ids.eval x (i,b) = _ from Frame.subst_eval _ _ _ _]
      congr 1
      funext j
      cases j with
      | mk j tag => cases tag <;> simp [raw,Function.comp_def] <;> rfl
    change value (fun b => ids.eval x (i,b)) ≤ U
    rw [hi,BankBoxOrdinal.frame_value raw hroom]
    refine (Finset.sum_le_sum (s := Finset.univ) (f := fun j =>
      if BankBoxOrdinal.ownerWord raw j = BankBoxOrdinal.ownerWord raw i ∧ j < i then BankBoxOrdinal.countWord raw j else 0)
      (g := fun j => if BankBoxOrdinal.ownerWord raw j = BankBoxOrdinal.ownerWord raw i then BankBoxOrdinal.countWord raw j else 0)
      (fun j _ => by split_ifs <;> omega)).trans (boxes _)
  · cases hr : reference e v r with
    | none =>
      change rawWord e seed s k counts (CellAddressViews.frame F) ids x a (.inr ⟨v,some (some r)⟩) ≤ U
      simp [rawWord,hr]
    | some z =>
      rcases z with ⟨u,side⟩
      rw [he,installed_endpoint_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit a v r u side hr]
      cases side <;> exact (wireBase_le L cell _ _ _ aux _ _).trans (cells _)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end
