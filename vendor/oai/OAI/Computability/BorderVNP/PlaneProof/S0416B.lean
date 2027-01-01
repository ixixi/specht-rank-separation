module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0409
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0353
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0407B
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0406
public import Mathlib.Data.List.OfFn
public import OAI.Computability.BorderVNP.PlaneProof.S0210
public import OAI.Computability.BorderVNP.PlaneProof.S0408B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTieBinding

/-! # Absolute binding words consumed by the final sparse-cell template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ) (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)
variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
    (inc : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

include rep fit inc one live used in
/-- The ordinary terminal-site codebook and its recovered work fields yield exactly
the natural-cell directory's binding rows for every real host. The records already
contain absolute cell-local starts, so their native fields are read with offset zero. -/
theorem terminal_bindings (ordinal : ∀ i, (F.sites i).val = i.val) :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have h := terminal_id_section F occupied portUsed N rows ports cell state x rep fit inc one live used ordinal
  exact ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked)
    (binding_nat N cell rows.site rows.edge ports state v).symm)⟩

include rep fit inc one live used in
/-- An arbitrary injective physical site codebook can also feed the same natural-cell
template. The public key translation restores the raw site ID before extraction. -/
theorem index_bindings (work : Fin s.sites → Fin w → σ)
    (workRead : ∀ v, value (x ∘ work (rows.site v)) = (state v).work) :
    (tieSchema s.edges np w).Section ((indexTape F work occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have h := indexTape_section F work occupied portUsed one N rows ports cell state rep fit inc workRead live used
  exact ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked)
    (binding_nat N cell rows.site rows.edge ports state v).symm)⟩

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnPhysicalOperands

/-! # The full physical source frame of the exterior-sewn verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew

/-- Identical named old-port rows induce the same complete pulled-back source map after
changing the presentation of their finite capacity. -/
theorem sewnRead_ports {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {bits : A → ℕ} (N : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (free : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (free f).1 = B.layout.attach f)
    {ae ap aq be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (before : A ↪ Fin ap) (other : A ↪ Fin aq)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (capacity : ap=aq)
    (same : ∀ z, (before z).val=(other z).val) (v : N.Site) :
    sewnRead N lane B gw free owner aligned oldEdge before edge port v =
      sewnRead N lane B gw free owner aligned oldEdge other edge port v := by
  subst aq
  obtain rfl : before=other := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.SewnField

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0335 (tile_room)
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type} [Fintype σ] {s C k w : ℕ} (F : Fields s old (groups*V) C w k w σ)
    (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
local notation "B" => FieldExport.fields F params name
local notation "tileRows" => Fragment.Tile.slot count old hg small room
local notation "cables" => WireFragments.sewnFrame F params name present
local notation "tiles" => Fragment.Tile.physicalFrame F B Sum.inl id le_rfl (Sum.inr false) tileRows

/-- The actual two-pass raw operand source on the common old and sewn field pins. Its
shape depends on the public geometry and copy counts, before any slot valuation. -/
noncomputable def physicalOperands : Frame (σ ⊕ Bool) (Fragment.Pin (2*old + 6*(R+1)*V) w) :=
  Fragment.joinFrame cables tiles

local notation "raw" => physicalOperands G hV count hg small F name present
variable (siteID : N.Site ↪ Fin s) (x : σ ⊕ Bool → Bool)
local notation "key" => fun v => (F.sites (siteID v)).val
local notation "read₀" => sewnRead N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port

/-- The literal joined operand frame covers the true sewn partial map at every old host.
Every original lane has exactly one row occurrence, and every emitted row has a real
host. Both source passes read the same actual old and post-sew directory fields. -/
theorem physicalOperands_image (zero : x (.inr false) = false)
    (rowMajor : ∀ p, oldPort p=finProdFinEquiv p)
    (before : Views.EndpointData N F siteID oldEdge oldPort (x ∘ Sum.inl))
    (after : Views.EndpointData out B siteID edge port x)
    (occupied : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming out v < 2^w) :
    let xs := Fragment.list ((raw).eval x)
    (∀ p ∈ xs, ∃ v, p.site=(key) v) ∧ ∀ v, Covers (Fragment.siteRuns ((key) v) xs) (read₀ v) ∧
      Fragment.UniqueCover (incoming N v) (Fragment.siteRuns ((key) v) xs) := by
  intro xs
  let valid : (params).Valid := ⟨hg,small,room⟩
  have fields := TileColumns.of_physical G hV count N h hg small oldEdge oldPort F B Sum.inl id le_rfl (.inr false)
    x siteID siteID zero rowMajor before after oldFit newFit
  constructor
  · apply Fragment.joinFrame_owners cables tiles x key
    · exact WireFragments.owners_of_sewn N siteID oldEdge F params name present valid lane h x after
    · rw [physicalFrame_eval F B Sum.inl id le_rfl (.inr false) tileRows x]
      exact tile_owners G hV count N h hg small oldEdge oldPort _ _ key fields oldFit newFit
  · intro v
    apply joined_source_image G hV count N h hg oldEdge oldPort edge port v small cables tiles x ((key) v)
    · have wires := WireFragments.sewn_siteRuns N siteID oldEdge oldPort F params name present valid lane h x before after
        oldFit newFit occupied v Finset.univ.toList Finset.univ.nodup_toList (by simp)
      rw [List.filter_map]
      exact wires
    · exact physicalTile_siteRuns G hV count N h hg small oldEdge oldPort F B Sum.inl id le_rfl (.inr false)
        x siteID siteID zero rowMajor before after oldFit newFit v

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOpaqueSlots

/-! # Original description addresses from public terminal geometry

Each original row contributes one description width to a segmented scan keyed by
its terminal site. Two terminal markers delimit the supplied bank in each cell.
The sparse lookup reads that cell's absolute receive base and the final word adder
places the description after all preceding descriptions owned by the same cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited.FrozenTape CellAddressCircuit CellAddresses
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0050 (formula eval_formula formula_size)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0082 (prefix_univ)

variable {J C k w : ℕ} {σ A : Type*} [Fintype σ] [Fintype A]

private noncomputable def arithmetic (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ) : Frame σ (A × Fin w) :=
  (Frame.initial id).step fun ij => plugExpr (arg ij.1) (formula w op ij.2)

private theorem arithmetic_value (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ)
    (x : σ → Bool) (i : A) (a b : ℕ)
    (left : wordValue x (arg i ∘ Sum.inl) = a) (right : wordValue x (arg i ∘ Sum.inr) = b)
    (room : op.apply a b < 2^w) : value (fun j => (arithmetic op arg).eval x (i,j)) = op.apply a b := by
  let v := fun t => (arg i t).eval x
  have ha : value (v ∘ Sum.inl) = a := left
  have hb : value (v ∘ Sum.inr) = b := right
  simp only [arithmetic,Frame.step_eval,show (Frame.initial (id : σ → σ)).eval x = x from funext (Frame.initial_eval id x),plugExpr_eval]
  exact (eval_formula w op v (by rwa [ha,hb])).trans (by rw [ha,hb])

private theorem arithmetic_size (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ)
    (tiny : ∀ i j, (arg i j).size ≤ 1) : (arithmetic op arg).size ≤ Fintype.card A*w*(100*(w+1)) := by
  unfold arithmetic
  have size (ij : A × Fin w) := (plugExpr_size (arg ij.1) (formula w op ij.2) le_rfl (tiny ij.1)).trans
    (by simpa only [mul_one] using formula_size w op ij.2)
  simpa only [Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add] using Frame.step_size_le (Frame.initial (id : σ → σ)) _ _ size

/-- Raw terminal key per original entry and the two public region markers per cell. -/
abbrev Input (J C k w : ℕ) := (Fin J × Fin k) ⊕ (Fin C × Bool × Fin w)

private def marker (c : Fin C) : Fin w ⊕ Fin w → Expr (Input J C k w)
  | .inl j => .input (.inr (c,true,j))
  | .inr j => .input (.inr (c,false,j))

private noncomputable def cellArg (base : Fin C → ℕ) (c : Fin C) : Fin w ⊕ Fin w → Expr (Fin C × Fin w)
  | .inl j => fixed (Fin.ofNat (2^w) (base c)) j
  | .inr j => .input (c,j)

private noncomputable def starts (base : Fin C → ℕ) : Frame (Input J C k w) (Fin C × Fin w) :=
  (arithmetic .add (cellArg base)).subst (arithmetic .sub marker)

private noncomputable def weights (desc : ℕ) : Frame (Input J C k w) (BankBoxOrdinal.Input J k w) :=
  (Frame.initial id).step fun ij => ij.2.elim (fun j => .input (.inl (ij.1,j))) (fixed (Fin.ofNat (2^w) desc))

private noncomputable def rank (desc : ℕ) : Frame (Input J C k w) (Fin J × Fin w) :=
  (BankBoxOrdinal.frame J k w).subst (weights desc)

private abbrev Pins (J C k w : ℕ) := Input J C k w ⊕ (Fin C × Fin w)

private def request (i : Fin J) (j : Fin k) : Expr (Pins J C k w) := .input (.inl (.inl (i,j)))
private def payload (c : Fin C) (j : Fin w) : Expr (Pins J C k w) := .input (.inr (c,j))

private noncomputable def fetch (codes : Fin C ↪ Fin (2^k)) : Frame (Pins J C k w) (Fin J × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (Fin J)) codes payload request

private def lastArg (i : Fin J) : Fin w ⊕ Fin w → Expr ((Fin J × Fin w) ⊕ (Fin J × Fin w))
  | .inl j => .input (.inl (i,j))
  | .inr j => .input (.inr (i,j))

/-- Batched absolute opaque-pointer column. The cell bases include the fixed gap. -/
noncomputable def frame (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc : ℕ) :
    Frame (Input J C k w) (Fin J × Fin w) :=
  (arithmetic .add lastArg).subst (parallelFrame ((fetch codes).subst (starts base).withInput) (rank desc))

private def key (x : Input J C k w → Bool) (i : Fin J) := value (fun j => x (.inl (i,j)))
/-- Width between the supplied start and external end markers of the terminal cell. -/
def extent (x : Input J C k w → Bool) (c : Fin C) :=
  value (fun j => x (.inr (c,true,j))) - value (fun j => x (.inr (c,false,j)))

private theorem starts_value (base : Fin C → ℕ) (x : Input J C k w → Bool) (c : Fin C)
    (fit : base c+extent x c < 2^w) : value (fun j => (starts base).eval x (c,j)) = base c+extent x c := by
  have extentFit : extent x c < 2^w := by omega
  have diff := arithmetic_value .sub (marker (J:=J) (C:=C) (k:=k) (w:=w)) x c _ _ rfl rfl extentFit
  let y := (arithmetic .sub marker).eval x
  have a : wordValue y (cellArg base c ∘ Sum.inl) = base c :=
    (fixed_value y (Fin.ofNat (2^w) (base c))).trans (Nat.mod_eq_of_lt (by omega))
  have b : wordValue y (cellArg base c ∘ Sum.inr) = extent x c := diff
  simpa only [starts,y,Word.Op.apply,Frame.subst_eval] using arithmetic_value .add (cellArg base) y c _ _ a b fit

private theorem rank_value (x : Input J C k w → Bool) (desc : ℕ) (hd : desc < 2^w)
    (room : ∀ c : ℕ, (∑ i, if key x i=c then desc else 0) < 2^w) (i : Fin J) :
    value (fun j => (rank desc).eval x (i,j)) = BankBoxOrdinal.base (key x) (fun _ => desc) i := by
  let z := (weights desc).eval x
  have ho (j : Fin J) : BankBoxOrdinal.ownerWord z j = key x j := by
    simp only [z,weights,BankBoxOrdinal.ownerWord,key,Frame.step_eval,Sum.elim_inl,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq]
  have hw (j : Fin J) : BankBoxOrdinal.countWord z j = desc := by
    simp only [z,weights,BankBoxOrdinal.countWord,Frame.step_eval,Sum.elim_inr,fixed,StatementCircuit.Expr.eval,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt hd]
  have fits (c : ℕ) : (∑ j, if BankBoxOrdinal.ownerWord z j=c then BankBoxOrdinal.countWord z j else 0) < 2^w := by
    simpa only [ho,hw] using room c
  simpa only [rank,Frame.subst_eval,z,funext ho,funext hw] using BankBoxOrdinal.frame_value z fits i

/-- Real decoded cells determine each original row's native ordered prefix even
if the terminal circuit uses nonconsecutive binary keys for the cell names. -/
theorem value_at (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc : ℕ) (x : Input J C k w → Bool)
    (cell : Fin J → Fin C) (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell i).val)
    (physical : ∀ i, value (fun j => x (.inl (i,j))) = (codes (cell i)).val)
    (hd : desc < 2^w) (room : ∀ c : Fin C, (∑ i : Fin J, if cell i=c then desc else 0) < 2^w)
    (i : Fin J) (fits : base (cell i)+extent x (cell i)+PrivatePlacement.prefixCounts old desc i.val (cell i).val < 2^w) :
    value (fun j => (frame codes base desc).eval x (i,j)) =
      base (cell i)+extent x (cell i)+PrivatePlacement.prefixCounts old desc i.val (cell i).val := by
  have bucket (c : ℕ) : (∑ j, if key x j=c then desc else 0) < 2^w := by
    by_cases used : ∃ u, (codes u).val=c
    · obtain ⟨u,rfl⟩ := used
      simpa only [key,physical,Fin.val_inj,codes.injective.eq_iff] using room u
    · have miss (j : Fin J) : key x j ≠ c := fun h => used ⟨cell j,(physical j).symm.trans h⟩
      simp [miss]
  have agree : BankBoxOrdinal.base (key x) (fun _ => desc) i = PrivatePlacement.prefixCounts old desc i.val (cell i).val := by
    rw [BankBoxOrdinal.base,PrivatePlacement.prefixCounts,prefix_univ i.isLt]
    apply Finset.sum_congr rfl
    intro j _
    rw [owners j]
    simp only [key,physical,Fin.val_inj,codes.injective.eq_iff]
    by_cases h : j < i <;> simp [h,show (j.val < i.val) ↔ j < i from Iff.rfl]
  let y := (starts base).withInput.eval x
  have addr : wordValue y (request i) = (codes (cell i)).val := by
    simpa only [wordValue,request,y,StatementCircuit.Expr.eval,Frame.withInput_eval_inl] using physical i
  have read := PackedLookup.lookup_value (layout (Fin C) (Fin J)) codes payload request y i (cell i) addr
  let up := parallelFrame ((fetch (J:=J) (w:=w) codes).subst (starts base).withInput) (rank desc)
  have a : wordValue (up.eval x) (lastArg i ∘ Sum.inl) = base (cell i)+extent x (cell i) := by
    simp only [wordValue,lastArg,Function.comp_apply,StatementCircuit.Expr.eval,up,parallelFrame_eval_inl,Frame.subst_eval,fetch]
    exact read.trans (by simpa only [wordValue,y,payload,StatementCircuit.Expr.eval,Frame.withInput_eval_inr] using starts_value base x (cell i) (by omega))
  have b : wordValue (up.eval x) (lastArg i ∘ Sum.inr) = PrivatePlacement.prefixCounts old desc i.val (cell i).val := by
    simpa only [wordValue,lastArg,Function.comp_apply,StatementCircuit.Expr.eval,up,parallelFrame_eval_inr] using (rank_value x desc hd bucket i).trans agree
  simpa only [frame,up,Word.Op.apply,Frame.subst_eval] using arithmetic_value .add lastArg (up.eval x) i _ _ a b fits


/-- Total Boolean gates for the scan, lookup and three word operations. The
description length affects the values of fixed pins and contributes zero additional gates. -/
theorem frame_cubic (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc R W : ℕ)
    (rows : C+J+1 ≤ R) (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame (J:=J) (w:=w) codes base desc).size ≤ 2500*R*(W+1)^3 := by
  obtain ⟨hk,hw,hlog⟩ := widths
  let u := R*(W+1)^3
  have common : w*(100*(w+1)) ≤ 100*(W+1)^3 := by
    calc
      _ ≤ W*(100*(W+1)) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have scaled (r : ℕ) (hr : r≤R) : r*w*(100*(w+1)) ≤ 100*u := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul hr common).trans_eq (by unfold u; ring)
  have s₁ := arithmetic_size .sub (marker (J:=J) (C:=C) (k:=k) (w:=w)) (fun _ t => by cases t <;> rfl)
  have s₂ := arithmetic_size .add (cellArg (w:=w) base) (fun _ t => by cases t <;> rfl)
  have s₃ := arithmetic_size .add (lastArg (J:=J) (w:=w)) (fun _ t => by cases t <;> rfl)
  simp only [Fintype.card_fin] at s₁ s₂ s₃
  have sc := scaled C (by omega)
  have sj := scaled J (by omega)
  have raw := Frame.step_size_le (Frame.initial (id : Input J C k w → _))
    (fun ij : BankBoxOrdinal.Input J k w => ij.2.elim (fun j => .input (.inl (ij.1,j))) (fixed (Fin.ofNat (2^w) desc))) 1
    (fun ⟨_,t⟩ => by cases t <;> rfl)
  have weight : (weights (J:=J) (C:=C) (k:=k) (w:=w) desc).size ≤ J*(k+w) := by
    simpa only [weights,Frame.initial_size,zero_add,BankBoxOrdinal.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one] using raw
  have small := (Nat.mul_le_mul (show J≤R by omega) (show k+w≤2*(W+1)^3 by nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)])).trans_eq
    (show R*(2*(W+1)^3) = 2*u by unfold u; ring)
  have hl := (Nat.clog_mono_right 2 (by omega : J≤R)).trans hlog
  have lane : BankBoxOrdinal.laneCost (Nat.clog 2 J) k w ≤ 500*(W+1)^3 := by
    unfold BankBoxOrdinal.laneCost
    calc
      _ ≤ ((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+40*W+63)+W^2*(24*(W+W)+1) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have scaledLane := (Nat.mul_le_mul (show 2*(J+1)≤2*R by omega) lane).trans_eq
    (show 2*R*(500*(W+1)^3) = 1000*u by unfold u; ring)
  have scan := BankBoxOrdinal.frame_size J k w
  have query := queries_size (layout (Fin C) (Fin J)) (fun c => fixed (σ:=Pins J C k w) (codes c)) payload request
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have get : (fetch (J:=J) (w:=w) codes).size ≤ lookupCost C J k w := by
    simpa only [fetch,PackedLookup.lookup,lookupCost,Fintype.card_fin,mul_one] using query
  have lookup := (lookupCost_cubic C J k w W ((Nat.clog_mono_right 2 (by omega : C+J≤R)).trans hlog) hk hw).trans
    (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 1000 rows))
  have pos : 1 ≤ u := Nat.mul_le_mul (by omega : 1≤R) (Nat.one_le_pow 3 (W+1) (by omega))
  simp only [frame,Frame.subst_size,parallelFrame_size,Frame.withInput_size,starts,rank]
  change _ ≤ 2500*R*(W+1)^3
  rw [show 2500*R*(W+1)^3 = 2500*u by unfold u; ring]
  rw [show 1000*R*(W+1)^3 = 1000*u by unfold u; ring] at lookup
  omega

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportChoices

/-! # Coordinates for the complete native stream of checked cell reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Consecutive bits of an arbitrary native guess tape. -/
def reportSlice (a : ℕ → Bool) (p n : ℕ) := List.ofFn fun i : Fin n => a (p+i.val)

private theorem slice_append (a : ℕ → Bool) (p n m : ℕ) :
    reportSlice a p n ++ reportSlice a (p+n) m=reportSlice a p (n+m) := by
  simp [reportSlice,List.ofFn_add,Nat.add_assoc]

/-- Replace only the guessed use bits of an immutable bottom site. -/
def ReportBundle.withTape (b : ReportBundle) (a : ℕ → Bool) (p : ℕ) : ReportBundle :=
  {b with uses := fun i => a (p+i.val)}

/-- Copy every site header and one-copy payload, assigning its actual expanded number
of consecutive native choice bits. -/
def tapeBundles (a : ℕ → Bool) : ℕ → List ReportBundle → List ReportBundle
  | _,[] => []
  | p,b::bs => b.withTape a p :: tapeBundles a (p+b.useCount) bs

@[simp] theorem tapeBundles_length (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).length=bs.length := by
  induction bs generalizing p <;> simp [tapeBundles, *]

@[simp] theorem tapeBundles_useCount (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).map ReportBundle.useCount=bs.map ReportBundle.useCount := by
  induction bs generalizing p <;> simp [tapeBundles,ReportBundle.withTape,ReportBundle.useCount, *]

theorem tapeBundles_bits (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).flatMap (fun b => List.ofFn b.uses)=
      reportSlice a p (bs.map ReportBundle.useCount).sum := by
  induction bs generalizing p with
  | nil => simp [tapeBundles,reportSlice]
  | cons b bs ih =>
    simp only [tapeBundles,List.flatMap_cons,ih,List.map_cons,List.sum_cons]
    exact slice_append ..

/-- Row-major gadget fields, followed by the true retained sites' expanded flags. -/
def ReportCell.withTape {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) : ReportCell l :=
  {c with counts := fun g j => a (p+(g.val*l.countWidth+j.val)),
          bundles := tapeBundles a (p+l.gadgets*l.countWidth) c.bundles}

@[simp] theorem ReportCell.withTape_tailWidth {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).tailWidth=c.tailWidth := by simp [tailWidth,withTape]

@[simp] theorem ReportCell.withTape_headerWords {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).headerWords=c.headerWords := by simp [headerWords,withTape]

theorem ReportCell.withTape_bits {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).bits=reportSlice a p c.tailWidth := by
  simp only [bits,withTape,tapeBundles_bits,tailWidth]
  rw [← slice_append]
  exact congrArg (fun xs => xs++_) (List.ofFn_mul (fun i : Fin (l.gadgets*l.countWidth) => a (p+i.val))).symm

/-- Decode the complete native choice tape against the true ordered physical cells. -/
def tapeCells {l : ReportLayout} (a : ℕ → Bool) : ℕ → List (ReportCell l) → List (ReportCell l)
  | _,[] => []
  | p,c::cs => c.withTape a p :: tapeCells a (p+c.tailWidth) cs

@[simp] theorem tapeCells_length {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) :
    (tapeCells a p cs).length=cs.length := by
  induction cs generalizing p <;> simp [tapeCells, *]

theorem tapeCells_bits {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) :
    reportBits (tapeCells a p cs)=reportSlice a p (reportBits cs).length := by
  induction cs generalizing p with
  | nil => simp [reportBits,tapeCells,reportSlice]
  | cons c cs ih =>
    change (c.withTape a p).bits++reportBits (tapeCells a (p+c.tailWidth) cs)=_
    rw [c.withTape_bits,ih]
    simp only [reportBits,List.flatMap_cons,List.length_append,c.bits_length]
    exact slice_append ..

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowLabelArena

/-! # The label and interval passes in the pinned cube arena

The incoming sparse tables determine the actual cable, delivery and cell counts.
The arena supplies the remaining nine words of the chooser and interval frame
through the jointly overlaid processor literal. A single high-water bound covers
all of these words and both scratch spans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM CubeHeaderInstall

/-- The chooser's contiguous scratch chain ends below the power table. -/
private theorem label_arena_order (a : CubeArena.Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.heads ≤ a.nodes ∧
    a.nodes ≤ a.demands ∧ a.demands ≤ a.cableMean ∧ a.cableMean ≤ a.dataMean ∧
    a.dataMean ≤ a.widthBase ∧ a.alphabet ≤ a.widthBase ∧ a.widthBase ≤ a.ordinalBase ∧
    a.ordinalBase ≤ a.powerBase := by
  have first := (arenaExtents a).1
  unfold Inputs.packetBase at first
  dsimp only [CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase,CubeArena.Layout.singleBank,
    CubeArena.Layout.heads,CubeArena.Layout.nodes,CubeArena.Layout.demands,CubeArena.Layout.cableMean,
    CubeArena.Layout.dataMean,CubeArena.Layout.widthBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.powerBase]
  omega

/-- Recover the chooser and directed-interval room from the physical pin vector
and the counts in the published sparse frame. The only content-dependent bounds
are on the incoming sparse row names and their total encoded width. -/
theorem BootPins.labelPrefixFits {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame}
    {bits : List Bool} {m : Memory w} (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m) :
    let base := (pub 0).val
    let before := readings m
    let t := LabelIndex.layout base before
    LabelIndex.Endpoints t before → t.cableCount = a.cables → t.cells = a.cells →
    t.cables+t.cableCount*3 ≤ a.publicBase → t.deliveries+t.deliveryCount*7 ≤ a.publicBase →
    base+58 < a.header.header → 0 < a.header.d → a.stop < 2^w →
    LabelIndex.wordEnvelope a.alphabet (LabelIndex.inputWidth t before) < 2^w →
    LabelPrefixFits base w before := by
  intro base before t ep count cells cab del frame positive top env
  obtain ⟨header,labels,heads,nodes,demand,cable,data,alphabet,widths,ordinals⟩ := label_arena_order a
  have endPower := (arenaExtents a).2.2
  have field (k v : ℕ) (eq : a.operand k = some v) (le : v ≤ a.powerBase) : before (base+k) = v :=
    pins.arenaOperand a old fresh profile gates outputs width off ell eq (by omega)
  have p48 := field 48 _ (show a.operand 48 = some a.publicBase from rfl) (by omega)
  have p49 : t.heads = a.heads := field 49 _ rfl (by omega)
  have p50 : t.nodes = a.nodes := field 50 _ rfl (by omega)
  have p51 : t.data = a.demands := field 51 _ rfl (by omega)
  have p52 : t.cableMean = a.cableMean := field 52 _ rfl (by omega)
  have p53 : t.dataMean = a.dataMean := field 53 _ rfl (by omega)
  have p56 : t.labels = a.alphabet := field 56 _ rfl (by omega)
  have p57 : before (base+57) = a.widthBase := field 57 _ rfl (by omega)
  have p58 : before (base+58) = a.ordinalBase := field 58 _ rfl (by omega)
  have alloc : LabelIndex.Allocated t := by
    refine ⟨by omega,by omega,?_,?_,?_,?_⟩
    · rw [p49,cells,p50]; rfl
    · rw [p50,count,p51,Nat.mul_comm a.cables 8]; rfl
    · rw [p51,cells,p52]; rfl
    · rw [p52,p56,p53,← pow_two]; rfl
  refine ⟨ep,alloc,p56 ▸ pow_pos positive _,?_,?_,?_,?_,by change LabelIndex.wordEnvelope t.labels _ < _; rwa [p56],?_,?_,?_⟩
  · rwa [p48]
  · rw [p48]; omega
  · change before (base+48)+t.cells ≤ t.heads
    rw [p48,cells,p49]; rfl
  · change t.dataMean+t.labels ≤ 2^w
    rw [p53,p56]; exact (show a.widthBase ≤ 2^w by omega)
  · change before (base+48)+t.cells ≤ before (base+57)
    rw [p48,p57,cells]; exact (show a.heads ≤ a.widthBase by omega)
  · change before (base+57)+t.labels^2 ≤ before (base+58)
    rw [p57,p56,p58]; rfl
  · change before (base+58)+t.cableCount ≤ 2^w
    rw [p58,count]; exact (show a.powerBase ≤ 2^w by omega)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end
