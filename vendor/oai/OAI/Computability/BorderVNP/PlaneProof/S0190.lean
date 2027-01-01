module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0145
public import OAI.Computability.BorderVNP.PlaneProof.S0181
public import OAI.Computability.BorderVNP.PlaneProof.S0180

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalAssignments

/-!
# Actual fully assigned terms of the packed substituted row

A passing path fixes the public pack history, one private assignment per
bottom copy, and the surviving cell, singleton and cube bits. The final
subtype only checks zero-one factors and padding. A chosen scalar table
position with field value zero is retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial BorderVNP.Cube BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 900

variable {D n d b h K s exp : ℕ} {Team Param Gadget E : Type}
    [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
    {P : Type} {bits : P → ℕ}

/-- Public layout for the cube packets of one attained history. -/
structure PacketPlacement (Team : Type) (n d b h K : ℕ) (N : Network D P bits) where
  /-- Cell names on the final site cover. -/
  Cell : Type
  [finiteCell : Fintype Cell]
  [decCell : DecidableEq Cell]
  /-- Assignment of every true host vertex to its cell. -/
  cell : N.Site → Cell
  /-- Number of padded cube blocks per label pair. -/
  blocks : ℕ
  /-- The occupied crossing-bit positions. -/
  slot : LiveBit N cell ↪ Slot n d blocks (h*b)
  /-- Actual cell labels from the chosen public scan. -/
  label : Cell → Label (n+1) d
  /-- Team assigned to each symbol after the declared selector and crossing
  lengths fix the group weights. -/
  team : (Packet n d blocks → Selector n K h) → Fin d → Team

attribute [instance] PacketPlacement.finiteCell PacketPlacement.decCell

namespace PacketPlacement

/-- Select the true packed intervals using the deterministic conditional
mean label algorithm executed by the native public scan. -/
noncomputable def ofMean {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
    (N : Network D P bits) (cell : N.Site → Cell)
    (recv : A → Cell) (dataWidth : A → ℕ) {m : ℕ} (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hn : cs.Nodup) (hc : cs.toFinset = Finset.univ)
    (hd : 0 < d) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (team : (Packet n d (blocksFor W (h*b) (d^(n+1))) → Selector n K h) → Fin d → Team) :
    PacketPlacement Team n d b h K N :=
  ⟨Cell,cell,blocksFor W (h*b) (d^(n+1)),
    meanPackedEmbedding N cell recv dataWidth ord cs hn hc n d hd hb budget,
    meanPackedLabel N cell recv dataWidth cs n d hd,team⟩

variable {N : Network D P bits} (packet : PacketPlacement Team n d b h K N)
    (t : Tracked Team Param Gadget exp N) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget)

/-- A complete assignment with its actual zero-one and padding checks. -/
abbrev Passing := {a : Physical.Path N packet.cell n d packet.blocks b h K s //
  pathTag N packet.cell packet.slot t.tags x (fun _ => pos) a ≠ 0}

/-- Enumerate the exact subset of assigned bits that pass the local tests. -/
@[instance_reducible] noncomputable def passingFintype : Fintype (packet.Passing t x pos) := by
  unfold Passing
  infer_instance

/-- Exactly the exponents and selected table multiplicities read on this path. -/
noncomputable def tally (a : packet.Passing t x pos) : Tally Team Param Gadget exp :=
  pathTally packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team a.val.2.2.2.1) a.val

/-- Conditional on the public history and private bottom choices, the final
network value is the sum of the monomials read on its passing cube paths. -/
theorem value_eq_passing (values : Gadget → E) (valid : ValidTables (values ∘ pos)) :
    (t.valued values).tensor x =
      ∑ a : packet.Passing t x pos, monomial (packet.tally t x pos a).exponents
        ((packet.tally t x pos a).coefficient values) := by
  let tag := pathTag N packet.cell packet.slot t.tags x (fun _ => pos)
  refine (value_eq_physical_paths N packet.cell packet.slot t.tags x (fun _ => pos) values
    (fun _ => valid)).trans ?_
  trans ∑ a ∈ Finset.univ.filter (fun a => tag a ≠ 0), interpret values (tag a)
  · apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro a _ ha
    have hz : tag a = 0 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    change interpret values (tag a) = 0
    rw [hz, map_zero]
  rw [Finset.sum_subtype (p := fun a => tag a ≠ 0) (Finset.univ.filter (fun a => tag a ≠ 0))
    (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  exact Finset.sum_congr rfl fun a _ => interpret_path_tally packet.slot t.tags x (fun _ => pos)
    t.words packet.label (packet.team a.val.2.2.2.1) values a.val a.property

end PacketPlacement

namespace Assigned

variable {History Hidden Pin : Type} [Fintype History] [Fintype Hidden]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team Param Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)

/-- The index of one monomial occurrence in a complete substituted row.
Distinct paths remain distinct even when their gadget values coincide. -/
abbrev Path (i : Pin) := Σ q : History, Σ z : Hidden, (packet q).Passing (tags q z) (pin i q) pos

noncomputable instance pathFintype (i : Pin) : Fintype (Path N packet tags pin pos i) := by
  letI (q : History) (z : Hidden) : Fintype ((packet q).Passing (tags q z) (pin i q) pos) :=
    (packet q).passingFintype (tags q z) (pin i q) pos
  unfold Path
  infer_instance

/-- Read this actual row's term, still on the original parameter names. -/
noncomputable def term (i : Pin) (a : Path N packet tags pin pos i) : Tally Team Param Gadget exp :=
  (packet a.1).tally (tags a.1 a.2.1) (pin i a.1) pos a.2.2

/-- Actual terminal layouts, hidden choices and all passing bits form the
single finite path sum needed by the coefficient reader. -/
theorem sum_terms (values : Gadget → E) (valid : ValidTables (values ∘ pos)) (i : Pin) :
    (∑ q, ∑ z, ((tags q z).valued values).tensor (pin i q)) =
      ∑ a : Path N packet tags pin pos i, monomial (term N packet tags pin pos i a).exponents
        ((term N packet tags pin pos i a).coefficient values) := by
  let (q : History) (z : Hidden) : Fintype ((packet q).Passing (tags q z) (pin i q) pos) :=
    (packet q).passingFintype (tags q z) (pin i q) pos
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun z _ => (packet q).value_eq_passing (tags q z) (pin i q) pos values valid

end Assigned
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoundProfiles

/-! # Matched-size and guessed-histogram words for a physical combining round

The same population used to cut the cables supplies the block number for every seed.
All other words come from the fixed guessed bits. The Boolean count checks and the tensor
summands therefore use exactly the same profile, including at seeds with zero blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- All input words of the paid-bank computation, evaluated on the real profile bits. -/
theorem histogram_frames (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A)
      (guess : A → Fin e.count → Fin w → σ),
      ∃ f : Frame σ (A × Option (Fin e.count) × Fin w),
        f.size ≤ (PublicPopulation.frame p code).size + 2 + Fintype.card A * (C*(w+1)^E) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          let j := blocks (Names.denseLayout N slot) (CutCircuit.denseBin N slot bin) perm m
          (∀ a, value (fun i => f.eval x (a,none,i)) = j a) ∧
          (∀ a t i, f.eval x (a,some t,i) = x (guess a t i)) := by
  obtain ⟨C,E,hdir⟩ := PoolCircuit.directory_frames D m hm
  refine ⟨C,E,fun M k w A σ _ _ p code perm guess => ?_⟩
  obtain ⟨dir,hs,he⟩ := hdir w perm
  let pop := PublicPopulation.frame p code
  let result := parallelFrame (Frame.initial (id : σ → σ)) (dir.subst pop)
  let read (z : A × Option (Fin e.count) × Fin w) : σ ⊕ (A × PoolCircuit.LocalWord D × Fin w) :=
    z.2.1.elim (.inr (z.1,.inl 2,z.2.2)) (fun t => .inl (guess z.1 t z.2.2))
  refine ⟨result.select read,?_,?_⟩
  · simp only [Frame.select_size,result,parallelFrame_size,Frame.initial_size,zero_add,Frame.subst_size]
    exact (Nat.add_le_add_left hs _).trans_eq (by dsimp [pop]; omega)
  · intro P bits N bin slot x hx fit j
    let L := Names.denseLayout N slot
    let labels := CutCircuit.denseBin N slot bin
    have hp := PublicPopulation.frame_count p L labels (CutCircuit.denseRows N slot) code x
      (CutCircuit.dense_represents N slot bin p code x hx)
      (fun a => (CutCircuit.dense_count N slot bin a).trans_lt (fit a))
    constructor
    · intro a
      simpa [read,result,Frame.subst_eval,PoolCircuit.localWord,j,L,labels] using
        he L labels (pop.eval x) hp a (.inl 2)
    · intro a t i
      simp [read,result]

/-- A fixed multiplier bounds the word widths of every seed-bank cable at an accepted profile. -/
noncomputable def widthMultiplier : ℕ := 1 + ∑ u : TemplateEdge e, (BankCircuit.operand e u).2

/-- Every seed profile has at most as many blocks as the total incoming width of one of its bins. -/
theorem blocks_le_count {P : Type*} {bits : P → ℕ} (N : Network D P bits) {A : Type}
    (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (a : A) :
    blocks N bin perm m a ≤ count N bin (perm 0 a) := by
  let f := fun i : Fin D => count N bin (perm i a) / D
  have hmin : Epoch.leastCount f ≤ f 0 := Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ 0))
  exact (Nat.div_le_self _ _).trans (hmin.trans (Nat.div_le_self _ _))

/-- The physical cable widths of the successor fit a word if the fixed bank multiplier times
each input population fits. This bound is independent of the history's actual histogram. -/
theorem physical_width_fits {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) {nSites nEdges nSeeds w : ℕ}
    (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (room : ∀ a, widthMultiplier e * count p.layout bin a < 2^w) (a : A) (u : TemplateEdge e) :
    BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width < 2^w := by
  let j := blocks p.layout bin perm m a
  have hterm (t : Fin e.count) : (q a).val t ≤ j :=
    (Finset.single_le_sum (f := (q a).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans_eq
      (profileCounts_total e _ q a)
  let mul := (BankCircuit.operand e u).2
  have hm : mul ≤ widthMultiplier e :=
    (Finset.single_le_sum (f := fun z => (BankCircuit.operand e z).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)).trans (Nat.le_add_left _ _)
  have hwidth : BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width ≤ mul*j := by
    rw [← BankCircuit.read_physical e p bin perm positive first q oldSite old seed a u .width]
    rcases u with u | ⟨t,v⟩ | ⟨t,z⟩
    · exact (Nat.mul_comm _ _).le
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
  exact hwidth.trans_lt ((Nat.mul_le_mul hm (blocks_le_count p.layout bin perm a)).trans_lt (room _))

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationAddresses

/-! # Numeric moved-bin words at stable old cable names

The original input is retained, so active, occupied, sign, endpoint and width
fields can be read by the prefix allocator. The finite relative tag is encoded
once per row and appended to its canonical tile wires by pure reindexing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchLookup ParseBatchSort PackedHistogram
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {U σ : Type*} {I B : Type} {q l r w D : ℕ}
    (enum : Fin q ≃ I) (code : B ↪ Fin (2^r))

/-- The canonical sparse numerical address of an allocator bin in the original factor order. -/
noncomputable def addressCode : ((I → Deck l) × B) ↪ Fin (2^(r+keyWidth q l)) :=
  (indexBins enum).toEmbedding.trans (tileBinCode q l code)

variable [Fintype U] [Fintype B] [Fintype σ] (rows : Frame σ (U × (ProductSlots q l ⊕ B)))

private noncomputable def encodeRows : Frame σ ((σ ⊕ (U × (ProductSlots q l ⊕ B))) ⊕ U × Fin r) :=
  ((ordinals (fun u b => Sum.inr (u,Sum.inr b)) code).withInput).subst rows.withInput

/-- Append the relative ordinal to the moved tile key and retain all original inputs. -/
noncomputable def addressFrame : Frame σ (σ ⊕ U × Fin (r+keyWidth q l)) :=
  (encodeRows code rows).select (Sum.elim (Sum.inl ∘ Sum.inl) (fun uj =>
    prepend (fun b => Sum.inl (Sum.inr (uj.1,Sum.inl ((keySlots q l).symm b))))
      (fun j => Sum.inr (uj.1,j)) uj.2))

/-- The only additional gates encode the finite relative-bin alphabet. -/
theorem addressFrame_size : (addressFrame code rows).size ≤ rows.size + Fintype.card U*r*(2*Fintype.card B+1) := by
  simp only [addressFrame,Frame.select_size,encodeRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add_left (ordinals_size _ _) _

/-- Original input fields retain their wire values. -/
theorem addressFrame_input (x : σ → Bool) (i : σ) : (addressFrame code rows).eval x (.inl i) = x i := by
  simp [addressFrame,encodeRows]

/-- The numerical key emitted at a valid cable's stable name is the canonical
encoding of its geometric bin. Other rows may contain arbitrary metadata. -/
theorem addressFrame_key (x : σ → Bool) (u : U) (a : (I → Deck l) × B)
    (ht : ∀ j, rows.eval x (u,Sum.inl j) = productWires l (a.1 ∘ enum) j)
    (hb : ∀ b, rows.eval x (u,Sum.inr b) = true ↔ b = a.2) :
    value (fun j => (addressFrame code rows).eval x (.inr (u,j))) = (addressCode enum code a).val := by
  let E := (encodeRows code rows).eval x
  have hrel (j : Fin r) : E (.inr (u,j)) = (numberWords r).symm (code a.2) j := by
    dsimp only [E,encodeRows]
    rw [Frame.subst_eval,Frame.withInput_eval_inr]
    apply ordinals_eval
    simpa only [Frame.withInput_eval_inr] using hb
  have htile (j : Fin (keyWidth q l)) : E (.inl (.inr (u,.inl ((keySlots q l).symm j)))) =
      keyWord q l (a.1 ∘ enum) j := by
    simp only [E,encodeRows,Frame.subst_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr]
    exact ht _
  change value _ = value (prepend _ _)
  apply congrArg value
  funext j
  simp only [addressFrame,Frame.select_eval,Sum.elim_inr]
  let Mid := (σ ⊕ U × (ProductSlots q l ⊕ B)) ⊕ U × Fin r
  let high : Fin (keyWidth q l) → Mid := fun t => Sum.inl (Sum.inr (u,Sum.inl ((keySlots q l).symm t)))
  let low : Fin r → Mid := fun t => Sum.inr (u,t)
  change E (prepend high low j) = _
  exact (congrFun (prepend_map E high low) j).trans (by
    rw [show E ∘ high = keyWord q l (a.1 ∘ enum) from funext htile,
      show E ∘ low = (numberWords r).symm (code a.2) from funext hrel]
    rfl)

/-- Active, numeric address and width pins directly consumable by the sparse prefix directory. -/
def addressedPins {k : ℕ} (active : U → σ) (width : U → Fin w → σ) : Pins U (σ ⊕ U × Fin k) k w where
  active := Sum.inl ∘ active
  key u j := .inr (u,j)
  width u := Sum.inl ∘ width u

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (width : U → Fin w → σ) (x : σ → Bool)

/-- The old interval directory's full representation relation, including
absence of unoccupied rows and true old widths on every charged cable. -/
theorem addressFrame_represents
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (classifies : ∀ e a, bin e = some a →
      (∀ j, rows.eval x (slot e,Sum.inl j) = productWires l (a.1 ∘ enum) j) ∧
        ∀ b, rows.eval x (slot e,Sum.inr b) = true ↔ b = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e) :
    Represents (addressedPins active width) N bin slot (addressCode enum code) ((addressFrame code rows).eval x) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [addressedPins,Function.comp_apply,addressFrame_input] using enabled
  · simpa only [addressedPins,Function.comp_apply,addressFrame_input] using empty
  · intro e a he
    exact addressFrame_key enum code rows x (slot e) a (classifies e a he).1 (classifies e a he).2
  · simpa only [addressedPins,Function.comp_def,addressFrame_input] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPacketLocality

/-! # Locality of the complete native profile packets

The origin and terminal acceptance proofs reduce the record list to its
allocated auxiliary slab and physical cable lanes. Consequently two bank
assignments that agree on precisely these addresses give the same verdict.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Crossing.Profile Crossing.Profile.Cell BankCircuit CellSparse
open scoped Classical

variable {D A : ℕ} (b j : ℕ) (p : Fin A → ℕ) (x : SiteInput D A → ℕ)
variable (hx : localHeader x = headerWord b (fun i => i.elim j p)) (boxes : List (List Factor)) (f g : ℕ → Bool)

private theorem stages_congr {R : Type*} [Fintype R] (L : BankLayout R) (data : L.Data)
    (off : ℕ) (h : ∀ k : Fin (Fintype.card R * L.stride), f (off+k.val) = g (off+k.val)) :
    Stages L (fun k => f (off+k)) data ↔ Stages L (fun k => g (off+k)) data :=
  forall_congr' fun k => by dsimp only; rw [h k]

include hx in
/-- All possible origin checks agree when the auxiliary slab and source spokes agree. -/
theorem origin_congr (first : Fin D × Bool)
    (slab : ∀ k : Fin (Fintype.card (Fin D × Bool)*(originLayout (Fin D × Bool) j A).stride),
      f (x none+k.val) = g (x none+k.val))
    (cables : ∀ t (i : Fin j) (k : Fin (Nat.clog 2 A)),
      f ((physicalPort b x (.inl t)).atBit i k) = g ((physicalPort b x (.inl t)).atBit i k)) :
    (∀ r ∈ (origin (A := A) b first).map (RecordCode.read x),r.Valid boxes f) ↔
      ∀ r ∈ (origin (A := A) b first).map (RecordCode.read x),r.Valid boxes g := by
  apply (origin_accept_iff b j p x hx boxes f first).trans
  apply Iff.trans _ (origin_accept_iff b j p x hx boxes g first).symm
  let L := originLayout (Fin D × Bool) j A
  let bits (bank : ℕ → Bool) : L.Data := fun t i k => bank ((physicalPort b x (.inl t)).atBit i k)
  let s (bank : ℕ → Bool) := fun t => selector (A := A) (j := j) bank (physicalPort b x (.inl t))
  have hbits : bits f = bits g := funext fun t => funext fun i => funext (cables t i)
  have hs : s f = s g := funext fun t => funext fun i => funext fun k => congrArg finTwoEquiv.symm (cables t i k)
  change Stages L _ (bits f) ∧ originTest first p (s f) ↔ Stages L _ (bits g) ∧ originTest first p (s g)
  rw [hbits,hs]
  exact and_congr_left' (stages_congr f g L (bits g) (x none) slab)

/-- A linear bit of the staged original terminal word is inside its allocated slab. -/
theorem inputBit_lt (k : Fin (j*b)) :
    let L := terminalLayout j b p
    (L.port (.inr (.inl ()))).atBit 0 k.val < Fintype.card (Unit ⊕ Unit ⊕ Fin A)*L.stride := by
  intro L
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [← input_address b j p i l]
  exact L.atBit_lt (.inr (.inl ())) i l

include hx in
/-- Terminal packet validity depends only on the allocated slab, the physical
selector and the compact feeders. Its staged input can be arbitrary. -/
theorem terminal_congr (hp : ∑ a,p a = j)
    (slab : ∀ k : Fin (Fintype.card (Unit ⊕ Unit ⊕ Fin A)*(terminalLayout j b p).stride),
      f (x none+k.val) = g (x none+k.val))
    (spoke : ∀ (i : Fin j) (k : Fin (Nat.clog 2 A)),
      f ((physicalPort b x (.inr (.inl ()))).atBit i k) = g ((physicalPort b x (.inr (.inl ()))).atBit i k))
    (feed : ∀ a (i : Fin (p a)) (k : Fin b), f ((physicalPort b x (.inr (.inr (.inr a)))).atBit i k) =
      g ((physicalPort b x (.inr (.inr (.inr a)))).atBit i k)) :
    (∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x),r.Valid boxes f) ↔
      ∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x),r.Valid boxes g := by
  let L := terminalLayout j b p
  let t := ((L.port (.inr (.inl ()))).shift (x none))
  let orig := fun k : Fin (j*b) => f (t.atBit 0 k)
  have hf (k : Fin (j*b)) : f (t.atBit 0 k) = orig k := rfl
  have hg (k : Fin (j*b)) : g (t.atBit 0 k) = orig k := by
    dsimp only [orig,t]
    rw [Port.atBit_shift]
    exact (slab ⟨_,inputBit_lt b j p k⟩).symm
  have htF := terminal_accept_iff b j p x hx boxes f hp orig
  have htG := terminal_accept_iff b j p x hx boxes g hp orig
  dsimp only at htF htG
  rw [and_iff_left hf] at htF
  rw [and_iff_left hg] at htG
  rw [htF,htG]
  let s (bank : ℕ → Bool) := selector (j := j) (A := A) bank (physicalPort b x (.inr (.inl ())))
  let y (bank : ℕ → Bool) := feeders (b := b) p bank (fun a => physicalPort b x (.inr (.inr (.inr a))))
  have hs : s f = s g := funext fun i => funext fun k => congrArg finTwoEquiv.symm (spoke i k)
  have hy : y f = y g := funext fun a => funext fun i => funext (feed a i)
  change Stages L _ (terminalData p (s f) (y f) orig) ∧ terminalTest p (s f) (y f) orig ↔
    Stages L _ (terminalData p (s g) (y g) orig) ∧ terminalTest p (s g) (y g) orig
  rw [hs,hy]
  exact and_congr_left' (stages_congr f g L _ (x none) slab)

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end
