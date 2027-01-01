module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0274
public import OAI.Computability.BorderVNP.PlaneProof.S0365
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0346
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0366
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0373
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0372
public import OAI.Computability.BorderVNP.PlaneProof.S0301
public import OAI.Computability.BorderVNP.PlaneProof.S0361
public import OAI.Computability.BorderVNP.PlaneProof.S0364

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostSource

/-! # Packed ordinal and source addresses of an owned host-scatter row

A positive-width cable with distinct endpoints has a unique location among the
physical crossings, even when the cable table has holes. Its last occupied slot
bounds the entire copied interval. Every individual source lies in the packet
or singleton allocation below the first vertex triple.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical Physical.Owned NativeIntervals Tally
open HostAddress RoutingISA VPVNP.MotifBase
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0253 (key_lt)

variable (a : CubeArena.Layout)
variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {l : HostScatter.Layout}
variable {il : NativeIntervals.Layout} {before dir mem : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {cells : Cell ↪ ℕ} {label : Cell → Label (a.n+1) a.header.d}
variable {hz : a.header.d^(a.n+1) = il.alphabet}
variable (data : HostScatter.ResidentRows l il before dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il before ord row cells label (productCode a.n a.header.d il.alphabet hz))
variable (img : il.Image before il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows in
private theorem owned_crossing {i : ℕ} (hi : i < l.count) {side : Bool} (own : l.Owned mem i side) :
    ∃ e : N.CrossingEdge cell, (row (ord e)).val = i ∧ l.width mem i = N.width e.val := by
  let r : Fin il.count := ⟨i,data.count ▸ hi⟩
  obtain ⟨src,dst,width⟩ := data.endpoints r
  have active : ¬ (il.src before r = il.dst before r ∨ il.width before r = 0) :=
    fun h => h.elim (fun same => own.2.1 (src.trans (same.trans dst.symm)))
      (fun zero => own.1 (width.trans zero))
  have present : r ∈ Set.range row := by
    by_contra missing
    exact active (rows.holes r missing)
  obtain ⟨k,hk⟩ := present
  have columns := rows.cable k
  rw [hk] at columns
  refine ⟨ord.symm k,?_,width.trans ((columns.resolve_right (fun empty => active empty.1)).2.2)⟩
  rw [ord.apply_symm_apply, hk]

include data rows img cap in
/-- The last bit of each positive-width owned crossing is in its padded label-pair interval. -/
theorem host_ordinal (i : ℕ) (hi : i < l.count) (side : Bool) (own : l.Owned mem i side) :
    mem (l.ordinals+i)+l.width mem i ≤ l.blocks*l.bc := by
  obtain ⟨e,atRow,width⟩ := owned_crossing a data rows hi own
  have live : N.width e.val ≠ 0 := width ▸ own.1
  let last : Fin (N.width e.val) := ⟨N.width e.val-1,by omega⟩
  let slot := packedSlotEmbedding N cell ord label a.header.blocks (a.h*a.b) cap ⟨e,last⟩
  have off : slot.2.val = dir (il.ordinals+(row (ord e)).val)+last.val :=
    (rows.packedSlot img _ _ cap e last).2
  have word := data.ordinals (row (ord e))
  rw [atRow] at off word
  have lim := slot.2.isLt
  change slot.2.val < a.header.blocks*(a.h*a.b) at lim
  rw [data.bankShape.1,data.bankShape.2.1,width,word]
  dsimp only [last] at off
  omega

/-- Each packed endpoint address is strictly below the vertex-triple directory. -/
theorem host_address_lt (u v : Label (a.n+1) a.header.d)
    (j : Fin (a.header.blocks*(a.h*a.b))) (side : Bool) :
    address a.header.d (a.n+1) a.header.blocks (a.h*a.b) a.header.packetBase
      (bankWidth a.n a.b a.h a.K a.s) (selectorWidth a.n a.K a.h)
      a.singleBank (code u) (code v) j.val side < a.vertexBase := by
  rw [address_eq_split]
  cases splitSlot a.n a.header.d a.header.blocks (a.h*a.b) ((u,v),j) with
  | inr single =>
    have lim := Nat.mul_le_mul_right (a.header.blocks*(a.h*a.b))
      (key_lt single.1.val.1 single.1.val.2)
    rw [Nat.succ_mul] at lim
    have within := single.2.isLt
    simp only [CubeArena.Layout.vertexBase,CubeArena.Layout.alphabet,pow_two]
    omega
  | inl z =>
    obtain ⟨p,x,k⟩ := z
    have lim := Nat.mul_le_mul_right (bankWidth a.n a.b a.h a.K a.s) (LocalRow.index_lt p)
    rw [Nat.succ_mul] at lim
    have slot := (demandOffset_range (K := a.K) (x,side) k).2
    have within : demandOffset a.n a.b a.h a.K (x,side) k < bankWidth a.n a.b a.h a.K a.s := by
      unfold bankWidth
      omega
    have past : a.packetEnd ≤ a.vertexBase := by
      have gap := a.separated
      omega
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop at past
    simp only
    omega

include data rows img cap in
/-- Every source bit of the native host copy lies strictly below the first vertex triple. -/
theorem host_source (packet : l.packets = a.header.packetBase) (single : l.singles = a.singleBank)
    (i : ℕ) (hi : i < l.count) (side : Bool) (own : l.Owned mem i side)
    (j : ℕ) (hj : j < l.width mem i) : l.source mem i side j < a.vertexBase := by
  obtain ⟨e,atRow,width⟩ := owned_crossing a data rows hi own
  let bit : Fin (N.width e.val) := ⟨j,width ▸ hj⟩
  have src := data.source_eq rows img cap e bit side
  dsimp only at src
  rw [atRow,packet,single] at src
  exact src.trans_lt (host_address_lt a _ _ _ side)

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkOuter

/-! # Physical readback along the complete selected outer history

Each local guess is the canonical inner histogram word of the actual epoch.
The outer circuit applies its step to the previously evaluated child banks.
Its terminal private programs are the recursively installed programs on this
very pack-history term, with all subdivisions and dense saves included.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PublicCapacity
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
variable {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
variable {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
variable {deep : S.floor+1+S.drop*T ≤ start} (M : Machine.{0,u} deep good V w)

variable (bottom : Admissible good 0)

variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] (steps : Steps (fan S) T Z (Guess S start w))
variable (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
variable (read : ∀ n (a : Admissible good n), Site.Programs a.val.pack.layout → (Z n → Bool) → Prop)

/-- On the canonical history bits, the actual compiled outer tree satisfies
the same readback property of the real private programs proved by its
subdivision, inner tree and terminal placement at each active epoch. -/
theorem private_pack_output {σ : Type} [Fintype σ] (f : Frame σ (Z 0)) (x : σ → Bool)
    (base : Site.Programs bottom.val.pack.layout) (leaf : read 0 bottom base (f.eval x))
    (next : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ i, Site.Programs (c i).val.pack.layout) (y : Fin (fan S) → Z n → Bool),
      (∀ i, read n (c i) (old i) (y i)) → ∀ q : (M.epoch n c).Index,
      read (n+1) ((M.epoch n c).term q) (M.stepPrivatePrograms rows number hn c old q)
        (fun z => (steps n hn).eval (Sum.elim (fun j => y j.1 j.2) (M.epochBits hn c q)) (.inl z)))
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    read n ((packHistory bottom M.epoch n).term q) (M.historyPrivatePrograms rows number bottom base n hn q)
      (output steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q)) := by
  induction n with
  | zero =>
    have hz := output_zero steps f x (M.packBits bottom 0 hn q)
    exact hz.symm ▸ leaf
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let old (i : Fin (fan S)) := M.historyPrivatePrograms rows number bottom base n h.le (q.1 i)
    let y (i : Fin (fan S)) := output steps n h.le (repeatLeaf (fan S) f n) x (M.packBits bottom n h.le (q.1 i))
    have localRead (i : Fin (fan S)) : read n (c i) (old i) (y i) := ih h.le (q.1 i)
    have he : output steps (n+1) hn (repeatLeaf (fan S) f (n+1)) x (M.packBits bottom (n+1) hn q) =
        fun z => (steps n h).eval (Sum.elim (fun j => y j.1 j.2) (M.epochBits h c q.2)) (.inl z) :=
      funext (output_succ steps n hn (repeatLeaf (fan S) f (n+1)) x (M.packBits bottom (n+1) hn q))
    rw [he]
    exact next n h c old y localRead q.2

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSignedHosts

/-! # Signed exterior block hosts on the actual native history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped Classical BorderVNP.Epoch.Cube
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies)

/-- The block endpoints in the wire export are exactly the retained original
grid hosts used by the signed terminal contraction. -/
theorem enrichedBlockHosts_attached (q : (packHistory bottom M.epoch T).Index) :
    let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    GridHosts.attachedHosts G Fintype.card_pos count L = enrichedBlockHosts G axes gridDepth order position count M bottom installed q := by
  intro L
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans (enrichedOuterHosts M bottom q)
  have hosts := fun z : Fin (R+1) × ℕ => GridHosts.attached_eq_retained G count order position L retained z.1 z.2
  change ∀ z, (GridHosts.attachedHosts G Fintype.card_pos count L).host z =
    (enrichedBlockHosts G axes gridDepth order position count M bottom installed q).host z at hosts
  cases h₁ : GridHosts.attachedHosts G Fintype.card_pos count L with
  | mk first ok =>
    cases h₂ : enrichedBlockHosts G axes gridDepth order position count M bottom installed q with
    | mk second ok₂ =>
      rw [h₁,h₂] at hosts
      cases funext hosts
      rfl

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSewnHistory

/-! # Sewn geometry arrays on the native accepted histogram

The row-major count broadcast, the current routed network and the native
array outputs all refer to one history. The edge rows include the stable
four-slot exterior intervals as well as the old compressed cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TerminalCells Inherited.WorkWords
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {tiles pw start T w C b : ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {iw : ℕ → ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start}
variable (M : Machine deep (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w)
    (bits:=fun _ : Fin tiles => pw) budget) V iw)
    (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w)
      (bits:=fun _ : Fin tiles => pw) budget) 0)
    {X : Type} [Fintype X] (bottom : VerifierNetwork.Frame X (Boundary.Pins S start shape w 0))
    (x : X → Bool) (base : bottom.eval x = leaf.val.words)
    {active reserve J o native : ℕ}
local notation "guessType" => Slot (fan S) (Guess S start iw) T
local notation "tree" => repeatLeaf (fan S) bottom T
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "Γ" => (X ⊕ Fin reserve) ⊕ Boundary.Pins S start shape w T
local notation "Z" => TerminalCells.Wires (allowedMoves (Cube D) S.budget) (Fintype.card (Cube D))
    (depth S start T) (Shape.sites (shape T)) (Shape.edges (shape T)) w b

include base in
/-- Exact correspondence of the mathematical sewn network with the physical
cable, delivery placement and cell-offset words at the end of the signed
processor's geometry phase. Its raw profile is the one read from the
reserved broadcast, including the canonical tail checked by the interpreter. -/
theorem checked_sewn_image (number : (Cube D → Deck (depth S start T+1)) ≃ Fin C)
    (vf : (shape T).sites ≤ 2^w) (cf : C ≤ 2^b) (width : pw < 2^w) (hb : b ≤ w) (hw : w ≤ native)
    (ord : guessType ≃ Fin active) (fit : active ≤ reserve) (word : Fin reserve → Bool)
    (offs : Fin ((fan S)^T) → ℕ) (aux : VerifierNetwork.Frame Γ (Fin (shape T).sites × Fin w))
    (q : (M.system.histories T le_rfl leaves).Index)
    (selected : readProfile ord fit word = encode M.codec T le_rfl leaves q)
    (p : Params) (hp : p.Valid) (gWidth : p.g < 2^w)
    {P : Type} (lane : P ↪ Σ _ : Fin ((fan S)^T) × Fin tiles, Fin pw)
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (name : ℕ → ℕ → ℕ) (original : Fin J → Fin (shape T).sites)
    (rest : VerifierNetwork.Frame (Z ⊕ Bool) (Outputs o w))
    {pub : Arg → Word native} {mac : TeamOpcode.Macros native 8} {bank after : Bank native} {mem result : Memory native}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event native)} :
    let s := (state (S:=M.system) T le_rfl leaves q).val
    let N := (flattenPack T s.pack).layout
    let raw := Sum.elim x word
    let g := readProfile ord fit word
    let y := Sum.elim raw (output M.steps T le_rfl tree x g)
    let F := TerminalCells.fields (Move:=allowedMoves (Cube D) S.budget) (q:=Fintype.card (Cube D))
      (d:=depth S start T) (E:=(shape T).edges) vf cf (groupRow (tiles:=tiles) offs) (fun _ => pw)
    let source := boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux
    let B := FieldExport.fields F p name
    let newSource := withSewnFields source
    let emit := terminalEmitter B hb original id rest newSource
    let hist := compile M.steps T le_rfl tree
    (∀ z : Fin ((fan S)^T) × Fin tiles, offs z.1+z.2.val = (s.rows.site (N.attach z)).val) →
    ∀ (size : N.Site → ℕ), Covers s.rows.site size aux y →
    ∀ h : BlockHosts (FineView.layout N lane) phys p.g,
    (∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (s.rows.site (h.host (u,i)))).val) →
    GeometryReturn pub mac bank mem fresh dest clock (emittedWords hist ord fit emit x word) es after result →
      Packing.CellAddressPhysical.Represents (finalLayout p h)
        (fun v => number (reduceMove (depth S start T) (s.route.origin v))) size
        s.rows.site (mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding B (newSource.eval y) ∧
      RoutingISA.Runs pub mac GeometryAdvice.reconstruct bank mem es after result ∧ traceCost es ≤ clock ∧
      RoutingOutputs.Image B original id (newSource.eval y) dest (readings result) ∧
      (∀ i : Fin o, result (dest+((shape T).edges+p.slots)*3+
        RoutingOutputs.count ((shape T).edges+p.slots) C J ((p.R+1)*p.sites)+i.val) =
        DiagonalResidueRAM.word native (ParseBatchSort.value fun j => rest.eval (newSource.eval y) (.inl (i,j)))) ∧
      ∀ a < fresh, result a = mem a := by
  intro s N raw g y F source B newSource emit hist originalNames size covered hosts hostNames run
  have checked := checked_fields M leaf bottom x base number vf cf width offs raw aux q g selected originalNames size covered
  have sewn := frame_represents p hp N lane hosts _ size s.rows.site s.rows.edge finProdFinEquiv.toEmbedding
    F source y checked.2 name hostNames gWidth
  exact ⟨sewn,GeometryReturn.routing_image hist ord fit B hb hw original id rest newSource x word run⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalCellSparseClock

/-! # The private RLE clock on the final owned, sorted cell and its real wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales DiagonalTallyCellReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0343 (load)

set_option maxHeartbeats 1800000

/-- Choose the stretching exponent before every public geometry, local sparse
source list and exterior assignment. The physically fetched RLE packet recovers
the sorted cell's exact signed contraction within both private machine limits. -/
theorem eventually_sparse_cell_with_wiring (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (field : SparseExterior.Field),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → field.width+field.tail.length ≤ E → SparseExterior.Ordered field.width 0 field.spans →
      (∀ span ∈ field.spans, 0 < span.bits.length) →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ extra : List Record, extra.length ≤ 2*(M+1) →
      (∀ rec ∈ extra, BottomReports.Wiring rec) → (∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) →
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values) extra
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)
      words.length ≤ TeamScales.width order (1/2) ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 ∧
        ∑ o ∈ choices SparseExterior.driver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hcell⟩ := SparseExterior.eventually_private_cell 3076 T (B+10) (j+1) H R k
  refine ⟨ω,hω,?_⟩
  filter_upwards [hcell,eventually_ge_atTop 1] with order hclock hn
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits hext horder hpos hscalar hrows htables hfactors
    extra hlen hextra hfields
  let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values) extra
  have format := wiring_clock_format hn hr hH hM hE hhigh hz N cell siteID edgeID portID owner state c gadgets
    digits field.values howner hin hschema hpub hexp hg hd hdigits hscalar hrows htables hfactors extra hlen hextra hfields
  have result := hclock r M E w input.privateWires _ hr hrω hM hE hw hwn input.directory field hext horder hpos
    format.static format.compact format.records format.reports format.mass format.raw format.rawDigits
    format.format format.tables format.digits
  exact ⟨result.1,result.2,SparseExterior.cell_value input.directory input.privateWires field hw format.widths result.2⟩

open BottomReports

/-- The genuine source bundles determine the copied row count, the count/use
tail and the final sparse packet. The physically fetched word cap and full
signed private clock follow from the original factors and cell loads. -/
theorem eventually_sparse_supplemented_cell (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (field : SparseExterior.Field),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k →
      SparseExterior.Ordered field.width 0 field.spans → (∀ span ∈ field.spans, 0 < span.bits.length) →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ bundles : List Bundle, (bundles.map (fun x => count x.factors)).sum + bundles.length ≤ 2*(M+1) →
      field.width = suppliedSize N cell c → field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum →
      field.width+field.tail.length ≤ E →
      (∀ x ∈ bundles, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) →
      let start := countBase N cell state c + gadgets*digits
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
        (supplements start bundles)
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)
      words.length ≤ TeamScales.width order (1/2) ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 ∧
        ∑ o ∈ choices SparseExterior.driver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,valid⟩ := eventually_sparse_cell_with_wiring T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [valid] with order bound
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits ord pos hscalar hrows htables hfactors
    bundles hsum supplied tail extent hboxes
  have total : suppliedSize N cell c+gadgets*digits+(bundles.map Bundle.useBits).sum ≤ E := by omega
  have checks := supplement_resources N state cell hin hexp bundles hsum total hboxes
  exact bound r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits extent ord pos hscalar hrows htables hfactors
    (supplements (countBase N cell state c+gadgets*digits) bundles) checks.1 checks.2.1 checks.2.2

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomInstalledFine

/-! # Fine wire reads in an installed, retained original box

Reading the beginning of a physically completed copy recovers the exact
concatenation of its hidden fine wires and its supplied fine ports. The later
site-prefix installation and the compact report suffix preserve this read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

/-- Each true fine address is below the original copy stride. -/
theorem Slab.fine_room (s : Slab) (k : Fin (s.guessed+s.supplied)) : k.val < s.stride :=
  k.isLt.trans_le (s.fineFits.trans (by simp only [Slab.stride,Slab.orig,bottomStride]; omega))

/-- At an original fine-wire address the full copy completion reads the true
guessed or supplied bit, independent of its other padding and reports. -/
theorem Slab.complete_fine (s : Slab) (guess : Fin s.guessed → Bool) (supplied : Fin s.supplied → Bool)
    (input : Fin s.incoming → Bool) (report : Fin s.used → Bool) (k : Fin (s.guessed+s.supplied)) :
    s.complete guess supplied input report ⟨k.val,s.fine_room k⟩ = (finSumFinEquiv.symm k).elim guess supplied := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective k
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change s.complete guess supplied input report ⟨j.val,_⟩ = guess j
    simp only [Slab.complete,dite_eq_left j.isLt]
  | inr j =>
    change s.complete guess supplied input report ⟨s.guessed+j.val,_⟩ = supplied j
    have h : ¬ s.guessed+j.val < s.guessed := by omega
    simp only [Slab.complete,dite_eq_right h,dite_eq_left (Nat.add_lt_add_left j.isLt s.guessed),
      Nat.add_sub_cancel_left]

end Packing.BottomReports

namespace Packing.Inherited.Placement

open Crossing CellSparse CellAddresses BottomReports GridBoxes CellMacro
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {ext : P → ℕ} (N : Network D P ext)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site) (hs : ∀ v,(state v).incoming = incoming N v)
    (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (work : Work N cell c state)

local notation "aux₀" => Site.size ∘ state
local notation "installed₀" => install N cell c siteID edgeID portID state hs g x work
local notation "bank₀" => bank N cell c aux₀ g installed₀ x

/-- Reading a fine wire in a real installed cell equals the hidden/supplied
value from the canonical original copy, at the row-major absolute address. -/
theorem installed_fine_at (v : {v : N.Site // cell v = c}) {a : Site} (p : a.Retention (state v.val))
    (s : Slab) (copies : ℕ) (size : a.work = copies*s.stride) (birth : Fin a.work → Bool)
    (termInput : Fin (state v.val).incoming → Bool) (complete : work v = p.complete termInput birth)
    (guess : Fin copies → Fin s.guessed → Bool) (supplied : Fin copies → Fin s.supplied → Bool)
    (inputs : Fin copies → Fin s.incoming → Bool) (reports : Fin copies → Fin s.used → Bool)
    (image : ∀ i k, birth ((finProdFinEquiv (i,k)).cast size.symm) =
      s.complete (guess i) (supplied i) (inputs i) (reports i) k)
    (i : Fin copies) (k : Fin (s.guessed+s.supplied)) (tail : List Bool) :
    lookup (bank₀++tail) (siteBase N cell c siteID aux₀ v+i.val*s.stride+k.val) =
      (finSumFinEquiv.symm k).elim (guess i) (supplied i) := by
  let lane : Fin s.stride := ⟨k.val,s.fine_room k⟩
  let j : Fin a.work := (finProdFinEquiv (i,lane)).cast size.symm
  have hj : j.val = i.val*s.stride+k.val := by change k.val+s.stride*i.val = _; ac_rfl
  rw [Nat.add_assoc,← hj]
  apply (installed_birth_at N cell c siteID edgeID portID state hs g x work v p termInput birth complete j tail).trans
  exact (image i lane).trans (s.complete_fine (guess i) (supplied i) (inputs i) (reports i) k)

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenSort

/-! # The marked bundle sort in the signed joint geometry return

The signed emitter first publishes routing and private placement views, then
the 37 task controls. Its remaining geometry can place further words before
and after the two marked bundle banks. The positions and six original words
of each retained header are identified from that one physical profile and the
actual placement and receiving-cell memory images.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding ParseBatchSort
open Packing BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open CellAddressPhysical CellPacketGeometry Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z] {s edges n d k w W J A b q o D : ℕ}
variable (banks : CellBanks.Layout) (F : Fields s edges n banks.cells d k w (S ⊕ Bool)) (hk : k ≤ w)
variable (old : Fin J → Fin s) (ports : Fin A → Fin n) (desc gap : ℕ) (shape : Fin J → Shape)
variable (valid : Frame (S ⊕ Bool) Unit) (first : Frame (S ⊕ Bool) (Fin q × Fin w))
variable (rest : Frame (S ⊕ Bool) (Outputs o w)) (sewn : Frame Z S)
variable (primary : Fin 28 → Fin (2^w)) (extra : Fin 9 → Fin (2^w)) (input : Z → Bool)
variable (origin : ℕ) (profile : Memory W) (width : w ≤ W)
include width

/-- A word-addressed portion of the signed profile output contains the two
sort banks of the six original bundle scalars, after all 37 controls and
the preceding geometry words. The routing image is from the same output. -/
theorem profile_headerBanks :
    let headers := withHeaderBanks banks F b old desc gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old ports (withControls extra suffix) sewn primary
    let dest := controlsBase origin edges banks.cells J A+37+q
    let x := (withSewnFields sewn).eval input
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      Image F old ports x origin (readings profile) ∧
      ∀ i : Fin (2^b+2^b), readings profile (dest+i.val)=value (fun j => (geometry (source banks.cells b up)).eval x (.inl (i,j))) := by
  intro headers suffix emit dest x up words
  obtain ⟨image,_,_⟩ := profile_controls F hk old ports (withControls extra suffix) sewn primary input origin profile width words
  obtain ⟨_,_,tail⟩ := sparse_argument_controls F hk old ports suffix sewn primary extra input origin profile width words
  refine ⟨image,fun i => ?_⟩
  have raw := tail (Fin.natAdd q (i.castAdd o))
  simpa only [suffix,headers,withHeaderBanks,GeometryOutput.prepend_rest,GeometryOutput.prepend_first,
    Fin.val_natAdd,Fin.val_castAdd,headerBanks,Frame.select_eval,Nat.add_assoc,dest,up,x] using raw

variable {P : Type} [Fintype P] {bits : P → ℕ} {N M : Network D P bits}
variable (retain : Retains N M) (cell : M.Site → Fin banks.cells) (aux : M.Site → ℕ)
variable (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin edges) (portID : P ↪ Fin n)
variable (original : Fin J → N.Site) (live : Fin A → P)

/-- The actual signed profile output, native private-prefix image, and native
cell-bank directory determine the marker ranks and the ordered six-word header
groups. The absolute header slot fits by the real cell's reserved input width. -/
theorem profile_header_sections (frame : ℕ) (placed mid : ℕ → ℕ)
    (rect : banks.cells+6*J+banks.cells ≤ 2^b) (keysFit : banks.cells < 2^k)
    (positionsFit : 2^b ≤ 2^w) (fitBanks : banks.Fits w)
    (descFit : desc < 2^w) (scanFit : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w)
    (codes : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w) :
    let x := (withSewnFields sewn).eval input
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := privateLayout frame origin edges banks.cells J desc gap
    let after := banks.written mid banks.cells
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after banks.dest original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let headers := withHeaderBanks banks F b old desc gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old (portID ∘ live) (withControls extra suffix) sewn primary
    let dest := controlsBase origin edges banks.cells J A+37+q
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    l.Image (readings profile) J placed → l.Fits w (readings profile) →
    (∀ i : Fin J, mid (l.raw+2*i.val)=placed (l.raw+2*i.val) ∧ mid (l.raw+2*i.val+1)=placed (l.raw+2*i.val+1)) →
    (l.raw+2*J ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw) →
    (∀ c : Fin banks.cells, readings profile (l.supplied+c.val)+gap+
      PrivatePlacement.prefixCounts (l.owner (readings profile)) desc J c.val ≤ banks.stride) →
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      SectionSpec rect (cell ∘ host) hs (readings profile) dest := by
  intro x host old l after hs headers suffix emit dest net place fit keep apart capacity words
  obtain ⟨image,sort⟩ := profile_headerBanks banks F hk old (portID ∘ live) desc gap shape valid first rest sewn
    primary extra input origin profile width words
  apply SectionSpec.of_cellBanks retain banks cell aux siteID edgeID portID F net codes room frame origin desc gap original
    live valid shape (readings profile) placed mid (readings profile) dest rect keysFit positionsFit
    (fun c => bankConfig_fits banks fitBanks gap (by have h := capacity c; omega) c) descFit scanFit copies stride image place fit keep apart _ sort
  intro i
  exact bankHeader_fits banks l fitBanks (readings profile) placed mid fit rfl place keep apart capacity i _ _ _ _ _

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentChronology

/-! # The stable live-delivery subsequence in each final supplied slab -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory
open scoped Classical

variable {D C m R r w link V g entries desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (pp lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (supplied base : ℕ → ℕ) (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
local notation "dir" => freeDirectory R r w link V g entries desc

private theorem start_transport {a : FreeBlock R V} {c c' : Fin C} (h : c=c')
    (h₁ : cell (N.attach a) = c) (h₂ : cell (N.attach a) = c') :
    portStart N cell edgeID c a h₁ = portStart N cell edgeID c' a h₂ := by subst c'; rfl

private theorem separate_ports {a b : FreeBlock R V} (hc : cell (N.attach a) = cell (N.attach b))
    (ho : (finProdFinEquiv a).val < (finProdFinEquiv b).val) :
    portStart N cell edgeID _ a rfl+g ≤ portStart N cell edgeID _ b rfl :=
  (start_transport N cell edgeID hc rfl hc ▸ port_before N cell edgeID hc rfl ho)

private theorem tile_ordinal_before {a a' : Fin (R+1)} {i i' : Fin V} (h : a < a' ∨ a = a' ∧ i < i') :
    (finProdFinEquiv (a,i)).val < (finProdFinEquiv (a',i')).val := by
  change i.val+V*a.val < i'.val+V*a'.val
  rcases h with h | ⟨rfl,hi⟩
  · have hb := Nat.mul_le_mul_left V (show a.val+1 ≤ a'.val from h)
    rw [Nat.mul_succ] at hb
    have := i.isLt
    omega
  · exact Nat.add_lt_add_right hi _

include placement privateAfter hg room in
/-- A positive later live candidate in the same cell begins only after
the entire preceding interval, in the physical ordering of the directory. -/
theorem candidate_ordered {i j : Fin (dir).candidates} {x y : Quad}
    (lt : i < j) (hx : live supplied base ((dir).row pp lp i) = some x)
    (hy : live supplied base ((dir).row pp lp j) = some y) (same : x.cell = y.cell) :
    x.start+x.width ≤ y.start := by
  obtain ⟨a,p,f,k,xi,xr⟩ := retained_live_candidate (dir) pp lp supplied base privateAfter i hx
  obtain ⟨a',p',f',k',yi,yr⟩ := retained_live_candidate (dir) pp lp supplied base privateAfter j hy
  rw [xr] at hx
  rw [yr] at hy
  obtain ⟨t,tx,cx,sx,wx,px,cap⟩ := located_live N cell edgeID lp placement hg room supplied base a p f k hx
  obtain ⟨u,ty,cy,sy,_,py,_⟩ := located_live N cell edgeID lp placement hg room supplied base a' p' f' k' hy
  let l := slice (fieldStart r w R link p f) w g k
  let l' := slice (fieldStart r w R link p' f') w g k'
  change t.val = l.1/g at tx
  change u.val = l'.1/g at ty
  change x.start = portStart N cell edgeID _ (a,t) rfl + l.1%g at sx
  change y.start = portStart N cell edgeID _ (a',u) rfl + l'.1%g at sy
  change x.width = l.2 at wx
  change l.1%g+l.2 ≤ g at cap
  have hc : cell (N.attach (a,t)) = cell (N.attach (a',u)) := Fin.ext (cx.symm.trans (same.trans cy))
  have idx := (show (dir).liveIndex a p f k < (dir).liveIndex a' p' f' k' from xi ▸ yi ▸ lt)
  have before := live_slice_order idx px py
  change a < a' ∨ a = a' ∧ l.1+l.2 ≤ l'.1 at before
  rw [sx,wx,sy]
  have apart (h : a < a' ∨ a = a' ∧ t < u) :
      portStart N cell edgeID _ (a,t) rfl+l.1%g+l.2 ≤ portStart N cell edgeID _ (a',u) rfl+l'.1%g := by
    have ord := separate_ports N cell edgeID hc (tile_ordinal_before h)
    omega
  rcases before with h | ⟨rfl,h⟩
  · exact apart (.inl h)
  · have du : t.val ≤ u.val := tx.trans_le ((Nat.div_le_div_right (show l.1 ≤ l'.1 by omega)).trans_eq ty.symm)
    rcases lt_or_eq_of_le du with du | du
    · exact apart (.inr ⟨rfl,du⟩)
    · obtain rfl := Fin.ext du
      have d₁ := Nat.mod_add_div l.1 g
      have d₂ := Nat.mod_add_div l'.1 g
      rw [← tx] at d₁
      rw [← ty] at d₂
      omega

include placement privateAfter hg room in
/-- The actual compact seven-word table retains this order after the private
slots and empty rows have been discarded. -/
theorem livePass_ordered (c : ℕ) : (liveQuads (dir) pp lp supplied base).Pairwise
    (fun x y => x.cell = c → y.cell = c → x.start+x.width ≤ y.start) := by
  unfold liveQuads
  rw [Layout.directory_eq_populated,List.filterMap_map]
  apply List.pairwise_filterMap.mpr
  have increasing : ((dir).populated pp lp).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  apply List.Pairwise.imp_of_mem _ increasing
  intro i j hi hj hlt x hx y hy cx cy
  have bi := List.mem_range.mp (List.mem_filter.mp hi).1
  have bj := List.mem_range.mp (List.mem_filter.mp hj).1
  exact candidate_ordered N cell edgeID pp lp placement supplied base privateAfter hg room
    (i := ⟨i,bi⟩) (j := ⟨j,bj⟩) hlt hx hy (cx.trans cy.symm)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
