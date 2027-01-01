module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0353
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0401
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0393
public import OAI.Computability.BorderVNP.PlaneProof.S0402
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0344
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0378
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part05
public import OAI.Computability.BorderVNP.PlaneProof.S0370

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryFits

/-! # Native arithmetic fits on the real final rows and the skipped history pieces -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening Packing CellSparse CellSparse.Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0187 (record_fields)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0377 (readScalar)

variable {a C cap d t w : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem scalar_small {A Q : Type} {d' : ℕ} (F : Schema A Q) (v : Pins A Q d' → Bool) (r : A)
    (width : F.width r ≤ w) (j : ℕ) : readScalar F v r j < 2^w := by
  unfold readScalar
  split
  · exact (ParseBatchSort.value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width)
  · exact Nat.two_pow_pos _

private theorem frozen_member (r : R) (hr : r ∈ S.rows) (j : Fin a) (active : name a x r=some j) :
    ((S.typed x r).shift (off j)).rebaseBox (box j) ∈ (G₀).cellRecords (cells j).castSucc := by
  rw [cell_rows S L boxes sh lh priv rep args x y cells off box]
  refine List.mem_flatMap.mpr ⟨j,by simp [owned],?_⟩
  rw [rows_at_anchor S L boxes sh lh priv rep args x y cells off box]
  apply List.mem_append_left
  apply List.mem_map.mpr
  have h := (name_eq x r j).mp active
  exact ⟨r,by simp [Schema.selected,hr,h.1,h.2],rfl⟩

private theorem historical_word (r : R) (hr : r ∈ S.rows) (width : S.width r≤w)
    (len : cap < 2^w) (three : 3<2^w)
    (small : ∀ c : Fin C, ∀ row ∈ (G₀).cellRecords c.castSucc, ∀ n ∈ record row, n<2^w) :
    let g := scalarArgs (cap := cap) S L x y off box (.inr (some (.inl r)) : Slot a R U)
    let code := (Stored.fromTags (S.tags r) (pin _ (sh r))).placed
      (.field (.inl false : Field cap)) (.field (.inl true))
    ∀ e ∈ code.words, e.Fits w g := by
  intro g code e he
  have inputs (j : Fin (S.tags r).length) : g (pin _ (sh r) j) < 2^w :=
    scalar_small S x r width j.val
  cases active : name a x r with
  | none =>
    apply Stored.placed_zero_fits _ _ (.inl false) (.inl true) g _ _ inputs three ((sh r).trans_lt len) e he
    · simp [g,scalarArgs,siteOf,active]
    · simp [g,scalarArgs,siteOf,active]
  | some j =>
    apply Stored.placed_word_fits _ _ (.inl false) (.inl true) g e he
    apply small (cells j) _ (frozen_member S L boxes sh lh priv rep args x y cells off box r hr j active)
    have read : code.read g = ((S.typed x r).shift (off j)).rebaseBox (box j) := by
      simpa only [format,rowRecords,active,Option.elim_some,List.map_cons,List.map_nil,List.cons.injEq,and_true,
        code,g] using format_read S L sh lh x y off box (.inr (some (.inl r)))
    rw [←read,←code.words_eval g]
    exact List.mem_map_of_mem he

/-- All intermediate arithmetic of every canonical native row-word expression
fits the machine. Active relocated rows use their genuine output values in the
final cells. Ignored history rows use zero offsets and arbitrary bounded input bits. -/
theorem rowPin_fits (widthS : ∀ r, S.width r≤w) (widthL : ∀ r, L.width r≤w)
    (len : cap<2^w) (three : 3<2^w)
    (small : ∀ c : Fin C, ∀ row ∈ (G₀).cellRecords c.castSucc, ∀ n ∈ record row, n<2^w)
    (z : (T₀).RowPin) :
    ((tape ((T₀).format z.1))[z.2.val]).Fits w
      (scalarArgs S L x y off box ((roster a S L).get z.1)) := by
  let v := (roster a S L).get z.1
  let g := scalarArgs (cap := cap) S L x y off box v
  have hm : v ∈ roster a S L := List.get_mem ..
  have all : ∀ e ∈ tape (format S L sh lh v), e.Fits w g := by
    intro e he
    rcases eqn : v with i | _ | r | u
    · simp [eqn,format,tape] at he
      subst e
      exact Nat.two_pow_pos _
    · simp [eqn,format,tape] at he
      subst e
      exact Nat.two_pow_pos _
    · rw [eqn] at hm he
      have hr : r∈S.rows := by simpa [roster] using hm
      simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
      rcases he with rfl | he
      · change 1<2^w; omega
      · change e.Fits w (scalarArgs S L x y off box v)
        rw [eqn]
        exact historical_word S L boxes sh lh priv rep args x y cells off box r hr (widthS r) len three small e he
    · rw [eqn] at he
      simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
      rcases he with rfl | he
      · change 1<2^w; omega
      · change e.Fits w (scalarArgs S L x y off box v)
        rw [eqn]
        exact Stored.fromTags_word_fits (L.tags u) (pin _ (lh u))
          (scalarArgs S L x y off box (.inr (some (.inr u)))) (fun j => scalar_small L y u (widthL u) j.val)
          three ((lh u).trans_lt len) e he
  exact all _ (List.getElem_mem z.2.isLt)

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- Bounds on the fields of the genuine final network directory imply the actual
intermediate-fit obligations of the native history emitter, including all skipped
pieces. Site and final binding sections identify each real cell's physical records. -/
theorem rowPin_fits_final (fs : Orig → List Factor)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (widthS : ∀ r, S.width r≤w) (widthL : ∀ r, L.width r≤w) (len : cap<2^w)
    (three : 3<2^w) (limit : Fin C → ℕ) (room : ∀ c, limit c<2^w)
    (bounded : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID
      portID state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (z : (T₀).RowPin) :
    ((tape ((T₀).format z.1))[z.2.val]).Fits w
      (scalarArgs S L x y off box ((roster a S L).get z.1)) := by
  apply rowPin_fits S L boxes sh lh priv rep args x y cells off box widthS widthL len three _ z
  intro c r hr b hb
  have eqn := congrArg CellSparse.Directory.records
    (placed_directory S L boxes sh lh priv rep args x y cells off box N cell siteID edgeID portID state c
      0 (fun _ => 0) fs 0 0 0 0 0 [] historical final resolved bitBase boxBase)
  change (directory S L boxes sh lh priv rep args x y cells off box).cellRecords c.castSucc =
    (FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val ((G₀).reports c.castSucc)).records at eqn
  exact (record_fields r (bounded c r (eqn ▸ hr)) b hb).trans_lt (max_lt three (room c))

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTieTerminal

/-! # Uniform final binding tape on the original terminal output pins

The shared field frame supplies the complete final site and cable geometry,
including work extents. Recovery and all sparse commands run before the
specific accepted history is chosen. On the terminal ordinal codebook the
native frozen rows already carry the sparse site IDs expected by the packet
template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ)
    (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)

/-- Work is recovered directly from the already exported full staging extent. -/
noncomputable def workFrame := Classical.choose (recover F)

/-- The newly exposed endpoint work words lie immediately alongside the original geometry. -/
def recoveredPins (i : Fin s.sites) (j : Fin w) : σ ⊕ (Fin s.sites × Fin w) := .inr (i,j)

/-- Uniform final sparse binding tape computed from the actual terminal geometry. -/
noncomputable def terminalTape :=
  (codeTape (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).subst (workFrame F).withInput

/-- Work recovery, shared allocation scans, and the one sparse equality per incident word. -/
theorem terminalTape_size : (terminalTape F occupied portUsed).size ≤
    (Views.frame F).size + 1 + s.sites*3*(100*(w+1)^2) +
    ((inputs (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).size + 1 +
      (2*s.edges+np)*(4500*(w+1)^2)) := by
  have emitCost := (Classical.choose_spec (Layer.emit d w
    (inputs (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed))).1
  rw [terminalTape,Frame.subst_size,Frame.withInput_size,codeTape,NineWords.adapt_size,numeric]
  apply Nat.add_le_add (Classical.choose_spec (recover F)).1
  simpa only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.mul_comm s.edges 2] using emitCost

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

include rep fit hin one live used in
/-- Exact native row sequence of absolute final ties at every site, including all
true zero-width incidences, using only the geometry output and true occupancy. -/
theorem terminal_section :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      ((rows.site.trans F.sites).trans Fin.valEmbedding)
      (fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩) := by
  let wf := workFrame F
  let y := wf.withInput.eval x
  have cover := recover_value F N cell state rows.site rows.edge ports rep hin wf
    ((Classical.choose_spec (recover F)).2 x)
  have workRead (v : N.Site) : value (y ∘ recoveredPins (σ := σ) (rows.site v)) = (state v).work := by
    simpa only [y,recoveredPins,Function.comp_def,Frame.withInput_eval_inr] using cover.live v
  have present (i : Fin s.edges) : y ((Sum.inl ∘ occupied) i) = true ↔ i ∈ Set.range rows.edge := by
    simpa only [y,Function.comp_apply,Frame.withInput_eval_inl] using live i
  have image := codeTape_section (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed one
    N rows ports cell state (retained_rep F N cell (fun u => (state u).size) rows.site rows.edge ports wf x rep)
    fit hin workRead present used
  have eqn : (terminalTape F occupied portUsed).eval x =
      (codeTape (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).eval y :=
    funext fun j => Frame.subst_eval _ _ _ _
  rw [eqn]; exact image

include rep fit hin one live used in
/-- With the terminal routing codebook, these true owner keys are exactly the ordinary row IDs. -/
theorem terminal_id_section (ordinal : ∀ i, (F.sites i).val = i.val) :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩) := by
  have eqn : ((rows.site.trans F.sites).trans Fin.valEmbedding) = (rows.site.trans Fin.valEmbedding) :=
    Function.Embedding.ext (fun v => ordinal (rows.site v))
  exact eqn ▸ terminal_section F occupied portUsed N rows ports cell state x rep fit hin one live used

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTileImage

/-! # Exact positive fragment list of each old physical port directory

The emitted tile frame reindexes real row-major team and tile slots into
the attached original ports at the requested site. Each copy retains all
its genuine affine ranges and omits its unused reservations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0335 (tile_room)
local notation "room" => tile_room G hV
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h))
  (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner
    (N := FineView.layout N (groupedLane G V hV groups copies count)) (V := V) h)

variable {σ : Type*} [Fintype σ] {w : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) w)
    (x : σ → Bool) (owner : N.Site ↪ ℕ)
local notation "copiesAt" => copyRoster G hV count N h hg oldEdge oldPort edge port
local notation "y" => (frame f (slot count old hg small room)).eval x

/-- On the real endpoint columns, the active rows at each physical site
are precisely its old grouped-port intervals after both ordinal shifts. -/
theorem tileFrame_siteRuns (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (oldRoom : ∀ v, incoming N v < 2^w) (newRoom : ∀ v, incoming out v < 2^w) (v : N.Site) :
    (Fragment.siteRuns (owner v) (Fragment.list y)).Perm
      ((Finset.univ.toList.flatMap (fun a : Attached N v =>
        (copyIntervals copies g (copiesAt v small a)).map (atOffset (portStart N oldEdge oldPort v a)))).filter
          (fun z => decide (0<z.width))) := by
  let emit (a : Attached N v) (i : Fin copies) :=
    (((copiesAt v small a i).map (atOffset (i.val*g))).map (atOffset (portStart N oldEdge oldPort v a))).filter
      (fun z => decide (0<z.width))
  rw [siteRuns_eq_pick]
  have same (a : Attached N v) (i : Fin copies) :
      (List.finRange 6).filterMap (fun j =>
        pick y (owner v) (ordinal R V ((tm).symm (a.val.1,i),a.val.2,j))) = emit a i := by
    have fits q pos := tileItem_fits G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
      (oldRoom v) (newRoom v)
    have got := tile_picks G hV count N h hg small oldEdge oldPort f x owner cols v a i fits (owner v)
    simpa only [ite_true,emit,copyRoster,List.map_map,Function.comp_def] using got
  have each (p : Fin groups × Fin V) (i : Fin copies) :
      (List.finRange 6).filterMap (fun j =>
        pick y (owner v) (ordinal R V ((tm).symm (p.1,i),p.2,j))) =
        if hh : N.attach p=v then emit ⟨p,hh⟩ i else [] := by
    split
    next eq => exact same ⟨p,eq⟩ i
    next diff =>
      let a : Attached N (N.attach p) := ⟨p,rfl⟩
      have fits q pos := tileItem_fits G hV count N h hg small oldEdge oldPort f x owner _ a i cols q pos
        (oldRoom _) (newRoom _)
      have got := tile_picks G hV count N h hg small oldEdge oldPort f x owner cols _ a i fits (owner v)
      have ne : owner (N.attach p)≠owner v := fun eq => diff (owner.injective eq)
      simpa only [ite_eq_right ne] using got
  have rows := selected_slot_image count N v (pick y (owner v)) emit each
  simpa only [emit,copyIntervals,List.map_flatMap,List.filter_flatMap] using rows

variable {γ τ : Type*} [Fintype γ] [Fintype τ] {s C C' d d' k k' : ℕ}
    (F : Fields s old (groups*V) C d k w σ)
    (B : Fields s (old+4*(R+1)*V) ((R+1)*V) C' d' k' w τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d ≤ w) (zero : γ) (word : γ → Bool)
    (oldName : N.Site ↪ Fin s) (newName : N.Site ↪ Fin s)

/-- The actual combined Boolean frame returns the mathematical positive port
roster at every original site, including ports with coincident endpoints. -/
theorem physicalTile_siteRuns (hz : word zero=false)
    (rowMajor : ∀ p, oldPort p=finProdFinEquiv p)
    (before : Views.EndpointData N F oldName oldEdge oldPort (word ∘ oldPin))
    (after : Views.EndpointData out B newName edge port (word ∘ newPin))
    (oldRoom : ∀ v, incoming N v < 2^w) (newRoom : ∀ v, incoming out v < 2^w) (v : N.Site) :
    (Fragment.siteRuns (F.sites (oldName v)).val
      (Fragment.list ((physicalFrame F B oldPin newPin hd zero (slot count old hg small room)).eval word))).Perm
      ((Finset.univ.toList.flatMap (fun a : Attached N v =>
        (copyIntervals copies g (copiesAt v small a)).map (atOffset (portStart N oldEdge oldPort v a)))).filter
          (fun z => decide (0<z.width))) := by
  let name : N.Site ↪ ℕ := (oldName.trans F.sites).trans Fin.valEmbedding
  have col := TileColumns.of_physical G hV count N h hg small oldEdge oldPort F B oldPin newPin hd zero word
    oldName newName hz rowMajor before after oldRoom newRoom
  rw [physicalFrame_eval]
  exact tileFrame_siteRuns G hV count N h hg small oldEdge oldPort _ _ name col oldRoom newRoom v

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPrivateScalarHistory

/-! # Scalar fields on every attained outer site program

A fixed cover-neighborhood bound controls the old bin population even on empty
hooks. Every birth fits the current expanded tile budget and every retention
fits its site's new extent. The site extent is also charged to the expanded
tile of the actual returned route.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.SeedIntervals Packing Packing.Inherited
  InheritedProfile InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The number of nearby tile names needed by any one inner stage, fixed by the schedule. -/
noncomputable def SiteSchedule.populationFactor : ℕ :=
  ∑ i : Fin S.rounds, (measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose

private theorem programFactor_pos : 0 < S.publicProgramFactor := by
  unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor
  positivity

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w)

/-- The geometry certificate on the installed crossing stages of an enriched epoch. -/
abbrev Measures : Prop := ∀ i c, Nonempty ((E.F.stage i c).Measurements S.positiveFanIn S.saving S.tolerance
  (S.source.pattern i).mean (S.source.pattern i).motion)

variable (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- All records in the actual program returned by this epoch meet the scalar invariant.
The bound L covers the full expanded epoch starting from the supplied child cap. -/
theorem privatePrograms_scalarBound (hm : 0 < m) (measured : E.Measures) (B L U : ℕ)
    (large : S.publicProgramFactor*B ≤ L) (limit : birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hchild : ∀ j, SiteCap (c j).val.route (old j).bankFields true B)
    (hscalar : ∀ j v, let s := (old j v).program
      s.ScalarBound (max U (max 1 s.size))) (q : E.F.Hist (E.run c).flat) :
    ∀ v, let s := (E.privatePrograms rows c old number q v).program
         s.ScalarBound (max U (max 1 s.size)) := by
  let run := E.run c
  let leaf := E.installedPrivatePrograms rows c old
  let data := fun i => (leaf i).bankFields
  let subdiv := 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
  let init := 1040*subdiv*B
  let C := fun i => (S.source.pattern i).record
  let stages := (1+∑ i, loadMultiplier e*C i*S.fanIn)^S.rounds
  let f := stages*init
  have fanPos : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0<1) _).trans_le (hchild ⟨0,fanPos⟩ 1)
  have hi : 0 < init := by dsimp [init,subdiv]; positivity
  have eq : (1+S.finalCap)*f = S.publicProgramFactor*B := by
    change (1+S.finalCap)*(stages*(1040*subdiv*B)) = 1040*((1+S.finalCap)*stages*subdiv)*B
    ring
  have hbig : f ≤ L := ((Nat.le_mul_of_pos_left f (show 0 < 1+S.finalCap by omega)).trans_eq eq).trans large
  have leafCap := E.installedPrivatePrograms_bank_within rows c old true B hchild
  have initial := nestedPrivatePrograms_forall (fun x => (E.view 0 x).pack) (fun s => s.ScalarBound (max U (max 1 s.size)))
    _ run.flat leaf (E.installedPrivatePrograms_scalarBound rows c old U hscalar)
  apply E.F.replayPrivatePrograms_scalarBound E.saveNames rows number hm C E.records init hi L S.populationFactor U hbig
    ?_ limit S.rounds le_rfl run.flat data leafCap _ initial q
  intro i states hist prior payload s cap a
  have N := measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving
  have found := N.choose_spec S.positiveFanIn (fun j => E.view i.val (states j)) s (measured i states).some hist prior payload L cap a
  have card : N.choose ≤ S.populationFactor := Finset.single_le_sum
    (f := fun j => (measured_population_cap (I := Cube D) (B := (S.source.pattern j).bins.Bin) e S.saving).choose)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact found.trans (Nat.mul_le_mul_right L card)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

private theorem step_scalarBound (hm : 0 < m) {n : ℕ} (hn : n<T) (measured : (M n hn).Measures)
    (c : Fin (fan S) → Admissible good n) (old : ∀ j, Site.Programs (c j).val.pack.layout) (B L U : ℕ)
    (large : S.publicProgramFactor*B ≤ L) (limit : birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hchild : ∀ j, SiteCap (c j).val.route (old j).bankFields true B)
    (hscalar : ∀ j v, let s := (old j v).program
      s.ScalarBound (max U (max 1 s.size))) (q : (M.epoch n c).Index) :
    ∀ v, let s := (M.stepPrivatePrograms rows number hn c old q v).program
         s.ScalarBound (max U (max 1 s.size)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let Q := fun s : Site => s.ScalarBound (max U (max 1 s.size))
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y) (h : ∀ j v, Q (f j v).program) :
      ∀ j : z.Index, ∀ v, Q (((Eq.mpr (congrArg family he) f) j) v).program := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    ((M n hn).privatePrograms_scalarBound (rows n hn) number c old hm measured B L U large limit hchild hscalar) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Uniform raw scalar bound through every attained outer epoch. The sole numerical
growth in the tile budget is the schedule's fixed exponential factor. -/
theorem historyPrivatePrograms_scalarBound (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B)
    (limit : let L := S.publicProgramFactor^T*B
      birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U (max 1 s.size))) (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, let s := (M.historyPrivatePrograms rows number bottom base n hn q v).program
         s.ScalarBound (max U (max 1 s.size)) := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
    let hn' := Nat.le_of_succ_le hn
    let child := fun j => (packHistory bottom M.epoch n).term (q.1 j)
    let old := fun j => M.historyPrivatePrograms rows number bottom base n hn' (q.1 j)
    have large : S.publicProgramFactor*(S.publicProgramFactor^n*B) ≤ S.publicProgramFactor^T*B := by
      rw [←Nat.mul_assoc,←pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (programFactor_pos S) hn)
    exact M.step_scalarBound rows number hm (Nat.lt_of_succ_le hn) (measured _ _) child old (S.publicProgramFactor^n*B)
      (S.publicProgramFactor^T*B) U large limit
      (fun j => M.historyPrivatePrograms_bankCap rows number bottom base true B hcap n hn' (q.1 j)) (fun j => ih hn' (q.1 j)) q.2

/-- Every numerical word actually printed by a terminal program fits the maximum
of the scalar limit and its final expanded tile budget, before final cell relocation. -/
theorem terminalPrivatePrograms_scalarBound (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B)
    (limit : let L := S.publicProgramFactor^T*B
      birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U (max 1 s.size))) (q : (packHistory bottom M.epoch T).Index) (v) :
    (M.terminalPrivatePrograms rows number bottom base q v).program.ScalarBound (max U (S.publicProgramFactor^T*B)) := by
  let state := ((packHistory bottom M.epoch T).term q).val
  let pr := M.historyPrivatePrograms rows number bottom base T le_rfl q
  let tile := fun u => reduceMove (depth S start T) (state.route.origin u)
  have h := M.historyPrivatePrograms_scalarBound rows number bottom base hm measured B U hcap limit hbase T le_rfl q v
  have cap := M.historyPrivatePrograms_bankCap rows number bottom base true B hcap T le_rfl q (tile v)
  have loaded := payload_incoming_le state.pack.layout pr.bankFields.prior pr.bankFields.payload v (fun u => tile u = tile v) rfl
  have extent : (pr v).program.size ≤ pr.bankFields.payload v+incoming state.pack.layout v :=
    Nat.add_le_add (Nat.le_add_right _ _) (pr v).size.le
  have bound : max 1 (pr v).program.size ≤ S.publicProgramFactor^T*B :=
    max_le ((Nat.le_add_right 1 _).trans cap) (extent.trans (loaded.trans ((Nat.le_add_left _ 1).trans cap)))
  exact fun a ha => (h a ha).trans (max_le_max_left _ bound)

/-- A closed local scalar limit from the physical bottom word limit and the routed
expanded budget. Its coefficient is fixed before the number of outer epochs. -/
theorem terminalPrivatePrograms_localScalars_of_extent (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size)))
    (q : (packHistory bottom M.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let C := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (M.terminalPrivatePrograms rows number bottom base q v).program.ScalarBound (max U₀ (C*(L+1))) := by
  intro L C
  let U := max U₀ (C*(L+1))
  have budget : L+S.populationFactor*L+1 ≤ (S.populationFactor+2)*(L+1) := by ring_nf; omega
  have scaled : birthScalarLimit e L (S.populationFactor*L) ≤ C*(L+1) :=
    (birthScalarLimit_le e L (S.populationFactor*L)).trans
      ((Nat.mul_le_mul_left _ budget).trans_eq (by dsimp [C]; ring))
  have bound : L ≤ C*(L+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by dsimp [C]; positivity))
  have h := M.terminalPrivatePrograms_scalarBound rows number bottom base hm measured B U hcap
    (scaled.trans (le_max_right ..)) (fun v a ha => (hbase v a ha).trans (max_le_max_right _ (le_max_left ..))) q v
  exact fun a ha => (h a ha).trans (max_le le_rfl (bound.trans (le_max_right ..)))

/-- A uniform scalar bound on the bottom itself suffices for the same terminal word limit. -/
theorem terminalPrivatePrograms_localScalars (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, (base v).program.ScalarBound U₀)
    (q : (packHistory bottom M.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let C := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (M.terminalPrivatePrograms rows number bottom base q v).program.ScalarBound (max U₀ (C*(L+1))) :=
  M.terminalPrivatePrograms_localScalars_of_extent rows number bottom base hm measured B U₀ hcap
    (fun v a ha => (hbase v a ha).trans (le_max_left ..)) q v

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end
