module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0384
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0334
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0265
public import OAI.Computability.BorderVNP.PlaneProof.S0320
public import Mathlib.Data.Nat.Choose.Bounds
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0374
public import OAI.Computability.BorderVNP.PlaneProof.S0382
public import OAI.Computability.BorderVNP.PlaneProof.S0286
public import OAI.Computability.BorderVNP.PlaneProof.S0341

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenScheduledRange

/-! # Address and sorting widths of the immutable writer on selected geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Cover Cover.AddressCircuit Epoch Crossing Shortening Shortening.StaticRows Shortening.PublicDenseReceipt
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule PublicCapacity TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Fixed address-width multiplier for interval, histogram, and site-local writer passes. -/
noncomputable def writerWidth :=
  140 + Nat.clog 2 (bins S) + 90*Fintype.card (Cube D)*66 + Nat.clog 2 (e.count+1)

/-- The immutable writer's lookup keys, cut and count pass widths, and actual
successor rectangle sorting width all fit the same fixed multiple of the public word. -/
theorem writer_ranges {r n start t : ℕ} {i : Fin S.rounds} {den cut : ℕ}
    (ready : Ranges S r n start t i den cut) (hn : 1≤n) (hr : 1≤r) :
    let lev := stageLevel S start t (i.val+1)
    let M := S.fanIn*(before S start t i).edges
    let A := seedCount S start t i
    let w := 60*logWidth r n
    let L := writerWidth S*logWidth r n
    let next := before S start t (i.val+1)
    1≤L ∧ w≤L ∧ Nat.clog 2 (A+M)+operandBits D (S.source.pattern i).bins.Bin lev+w+1 ≤ L ∧
      w+Nat.clog 2 (e.count+1)+1 ≤ L ∧ Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ L := by
  intro lev M A w L next
  let l := logWidth r n
  have hl : 1≤l := by
    rw [show l=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  let T := 2^w
  obtain ⟨_,_,_,_,rows,seeds,sites,edges,_,_,logs⟩ := ready.words
  change M ≤ T at rows
  change A ≤ T at seeds
  change next.sites ≤ T at sites
  change next.edges ≤ T at edges
  have sort : Nat.clog 2 (A+M) ≤ w+1 := Nat.clog_le_of_le_pow (by rw [pow_succ]; change A+M ≤ T*2; omega)
  have hT : 1 ≤ T := Nat.one_le_two_pow
  have high : Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ w+6 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change 12*(next.sites+next.edges+1) ≤ T*64
    omega
  let vol := CoverScale.sites (Cube D) lev
  change Nat.clog 2 (T+vol+2)+1 ≤ 63*l at logs
  have v := Nat.clog_mono_right 2 (show vol ≤ T+vol+2 by omega)
  have depth := PublicPopulation.depth_le_clog_tiles (Cube D) (lev+1)
  change lev+1 ≤ Nat.clog 2 vol+2 at depth
  have dl : lev+2 ≤ 66*l := by omega
  let B := Nat.clog 2 (bins S)
  let q := Fintype.card (Cube D)
  have bin : Nat.clog 2 (Fintype.card (S.source.pattern i).bins.Bin) ≤ B :=
    Nat.clog_mono_right 2 (Finset.le_sup (f := fun j => Fintype.card (S.source.pattern j).bins.Bin) (Finset.mem_univ i))
  have key : operandBits D (S.source.pattern i).bins.Bin lev ≤ (B+90*q*66)*l := by
    change Nat.clog 2 (Fintype.card (S.source.pattern i).bins.Bin)+q*(30*((lev+1)+1)*3) ≤ _
    nlinarith only [bin,Nat.le_mul_of_pos_right B hl,Nat.mul_le_mul_left (90*q) dl]
  have total : (140+B+90*q*66+Nat.clog 2 (e.count+1))*l = L := rfl
  have term := Nat.le_mul_of_pos_right (Nat.clog 2 (e.count+1)) hl
  have word : w=60*l := rfl
  rw [←total]
  constructor
  · nlinarith only [hl]
  constructor
  · nlinarith only [word]
  constructor
  · nlinarith only [sort,key,word,hl]
  constructor
  · nlinarith only [word,hl,term]
  · nlinarith only [high,word,hl]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCompleteStageCharges

/-! # Complete physical charge masks in a measured stable-order stage -/

namespace OAI
namespace Computability
namespace BorderVNP

open Cover Crossing Epoch Epoch.Round Shortening Packing Shortening.PreparedBins
open Shortening.Framed PackedHistoryCircuit.Normalized Shortening.Adaptive
open scoped Classical BorderVNP.Epoch.Cube

variable {D m k d old : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} [Field K]
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

omit [NeZero D] [Field K] in
/-- Sorting occupied cable names preserves the charge and both physical endpoint sites. -/
theorem Shortening.PlacedPack.CoversCrossings.dense {I : Type} [Fintype I] {rows : ℕ}
    {p : PlacedPack D P bits K I d} (complete : p.CoversCrossings) (slot : p.pack.layout.Edge ↪ Fin rows) :
    (p.dense slot).CoversCrossings := by
  intro c
  obtain ⟨a,rfl⟩ := (Names.denseSlot p.pack.layout slot).surjective c
  rw [(p.dense_endpoints slot a).1,(p.dense_endpoints slot a).2,(p.dense_marks slot a).1]
  exact complete a

/-- Hooks and inserted cables are charged. Each retained band uses the bin of its own
original sorted cable, whose moved endpoints coincide whenever that bin is absent. -/
theorem PackedHistoryCircuit.Normalized.Stage.coversCrossings_result {I B : Type} [Fintype I] [Fintype B]
    {child : Fin k → PlacedPack D P bits K I old} (s : Stage m B d child)
    (labeled : ∀ c, s.placed.old (s.input.layout.src c) ≠ s.placed.old (s.input.layout.dst c) → (s.label c).isSome)
    (q : s.Index e) : (s.result e q).CoversCrossings := by
  intro c hn
  rcases c with c | (c | c)
  · rfl
  · exact labeled c.val.1 hn
  · rfl

/-- The physical receipt covers each crossing in the installed sorted input. If two old
endpoints coincide, applying their child's single sampled motion keeps them together. -/
theorem PackedHistoryCircuit.Normalized.SourceTemplate.receiptAt_coversCrossings (src : SourceTemplate e h H ν S)
    {he : old = d+2*src.word} {child : Fin k → PlacedPack D P bits K (Cube D) old} {hk : 0 < k}
    {sel : src.SelectionAt he child hk} {dir : CableSlots (raw child)} {s : Stage m src.bins.Bin d child}
    (receipt : src.ReceiptAt he child hk sel dir s) (complete : ∀ i, (child i).CoversCrossings)
    (q : s.Index e) : (s.result e q).CoversCrossings := by
  subst old
  obtain ⟨r⟩ := receipt
  apply s.coversCrossings_result
  intro c
  obtain ⟨z,rfl⟩ := (Names.denseSlot (raw child).layout s.slot).surjective c
  have hs : s.input.layout.src (Names.denseSlot (raw child).layout s.slot z) = (raw child).layout.src z :=
    Names.src_slot _ _ _ z
  have hd : s.input.layout.dst (Names.denseSlot (raw child).layout s.slot z) = (raw child).layout.dst z :=
    Names.dst_slot _ _ _ z
  rw [hs,hd]
  have label : s.label (Names.denseSlot (raw child).layout s.slot z) = s.bin z :=
    congrArg s.bin ((Names.denseSlot (raw child).layout s.slot).symm_apply_apply z)
  rw [label]
  obtain ⟨i,a⟩ := z
  let pick : src.Selection child hk := sel
  have moved : s.placed.old = movedOld (fun i => (child i).pack) pick.sample (childSites child) := by
    rw [r.trace.realizes]
    exact r.trace.moved
  have bin : s.bin = src.bins.publicBin child pick.labels pick.sample := by rw [r.trace.realizes]; rfl
  rw [moved,bin]
  intro ne
  have distinct : (child i).site ((child i).pack.layout.src a) ≠ (child i).site ((child i).pack.layout.dst a) := by
    intro eq
    exact ne (congrArg (fun z => sampleMove (pick.sample i) (levelCast (Nat.add_right_comm d (2*src.word) 1) z)) eq)
  have ha := ((child i).active_iff a).mpr ⟨complete i a distinct,distinct⟩
  change (if ht : (child i).active a then some _ else none).isSome = true
  rw [dite_eq_left ha]
  rfl

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTieFrozen

/-! # Complete final binding sections on the actual sparse site IDs

The final binding rectangle includes every true cable or port row, including width
zero. A batched key lookup translates the physical site's directory code to its
stable site ID. The fields already use the final owning cell's absolute addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Shortening.PublicCapacity
open FrozenTape Subdivision VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : CellAddressCircuit.Fields s.sites s.edges np C d k w σ) (work : Fin s.sites → Fin w → σ)
variable (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool) (one : 1 < 2^w)

/-- The same stable rectangular row order used in the final native geometry template. -/
def tieSchema (m np w : ℕ) := NineWords.schema (staticRows m np) w

/-- The uniform numeric emitter of absolute binding records. -/
noncomputable def numeric :=
  Classical.choose (Layer.emit d w (inputs F work occupied portUsed))

local notation3 "f" => numeric F work occupied portUsed

/-- Wiring all numeric outputs into an immutable nine-field tape. -/
noncomputable def codeTape := NineWords.adapt (f)

/-- The ordinal site code fits the width already allocated for the injective public codebook. -/
def ordinalCode : Fin s.sites ↪ Fin (2^d) :=
  Fin.castLEEmb (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ F.sites.injective)

/-- Restore the actual sparse site ID in every active row, including IDs with leading zeros. -/
noncomputable def indexTape :=
  (FrozenTape.rekey F.sites (ordinalCode F)).subst (codeTape F work occupied portUsed)

private theorem numeric_flag (x : σ → Bool) (r : Row s.edges np) :
    (f).eval x (r,.inl ()) = true ↔ enabled F occupied portUsed x r = true := by
  rw [numeric,(Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.1 x r,input_flag]
  rcases r with ⟨i,side⟩ | p <;> simp [enabled]

private theorem numeric_owner (x : σ → Bool) (r : Row s.edges np) :
    value (fun j => (f).eval x (r,.inr (.inl j))) = FinalTies.owner F x r := by
  simp only [numeric,(Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.2.1]
  exact input_owner F work occupied portUsed x r

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {x : σ → Bool} (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun u => (state u).size)+suppliedSize N cell c < 2^w)
variable (size : ∀ v, (state v).incoming = incoming N v)
variable (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (live : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)
local notation3 "ties" => fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩

include one rep fit size hw used live in
/-- Physical key fields and nine numeric words realize all of the true final bindings,
in stable cable-then-port order. Every enabled row names an attained real site. -/
theorem codeTape_section :
    (tieSchema s.edges np w).Section ((codeTape F work occupied portUsed).eval x)
      ((rows.site.trans F.sites).trans Fin.valEmbedding) ties := by
  let key := fun v => (F.sites (rows.site v)).val
  have data := Views.EndpointData.of_rep N F rows.site rows.edge ports rep
  constructor
  · intro t _ alive
    simp only [codeTape,NineWords.adapt,Frame.select_eval,NineWords.pin] at alive
    obtain ⟨v,r,rfl⟩ := (enabled_iff F occupied portUsed rows ports data used live t).mp
      ((numeric_flag F work occupied portUsed x t).mp alive)
    refine ⟨v,?_⟩
    simp only [FrozenTape.owner,codeTape,NineWords.adapt,Frame.select_eval,NineWords.pin,numeric_owner]
    exact incidence_owner F rows ports data v r
  · intro v
    rw [tieSchema,codeTape,NineWords.atSite]
    let keep := fun r => (f).eval x (r,.inl ()) && decide
      (value (fun j => (f).eval x (r,.inr (.inl j))) = key v)
    have correct (r) : keep r = true ↔ ∃ a, Gates.nameOld rows ports v a = r := by
      simp only [keep,Bool.and_eq_true,decide_eq_true_eq,numeric_flag,numeric_owner]
      simpa only [atKey,Bool.and_eq_true,decide_eq_true_eq,key] using atKey_iff F occupied portUsed rows ports data used live v r
    change ((staticRows s.edges np).filter keep).map _ = _
    rw [selected_names rows ports v keep correct]
    simp only [Placement.ties,List.map_map]
    apply List.map_congr_left
    intro r _
    have room := address_room rows ports cell state F work occupied portUsed rep fit size hw v r
    have cmd := command_eq rows ports cell state F work occupied portUsed rep fit size hw v r
    exact ((Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.2.2
      x (Gates.nameOld rows ports v r) one room.1 room.2).trans (congrArg marked cmd)


include one rep fit size hw used live in
/-- The final template can read the complete owner and absolute-binding image directly
by the site's ordinary sparse ID, independently of its source codebook. -/
theorem indexTape_section :
    (tieSchema s.edges np w).Section ((indexTape F work occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding) ties := by
  let S := tieSchema s.edges np w
  let old := codeTape F work occupied portUsed
  have physical := codeTape_section F work occupied portUsed one N rows ports cell state rep fit size hw used live
  have prior : S.Block (old.eval x) (fun v => (F.sites (rows.site v)).val) (fun v => (ties v).map marked) := physical
  have transferred := prior.rekey S F.sites (ordinalCode F)
  let tr := FrozenTape.rekey (R:=Row s.edges np) (B:=Row s.edges np × Fin 9 × Fin w) F.sites (ordinalCode F)
  have ev : (tr.subst old).eval x = tr.eval (old.eval x) := funext fun i => Frame.subst_eval _ _ _ _
  change S.Section ((tr.subst old).eval x) _ _
  rw [ev]
  exact transferred

/-- The complete index tape charges only the physical tie encoder and one batched
lookup of the sparse original site IDs. -/
theorem indexTape_size :
    (indexTape F work occupied portUsed).size ≤
      (inputs F work occupied portUsed).size + 1 + (2*s.edges+np)*(4500*(w+1)^2) +
        FrozenTape.lookupCost s.sites (Fintype.card (Row s.edges np)) d d := by
  have emitCost := (Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).1
  have lookup := FrozenTape.rekey_size (R:=Row s.edges np) (B:=Row s.edges np × Fin 9 × Fin w) F.sites (ordinalCode F)
  simp only [indexTape,Frame.subst_size,codeTape,NineWords.adapt_size,numeric]
  exact Nat.add_le_add (by simpa only [Row,Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.mul_comm s.edges 2] using emitCost) lookup

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedOuterBoxRoster

/-! # A fixed public box directory throughout the enriched outer history

The whole epoch's physical serializer realizes the same reserved body list at
each attained profile, including unoccupied row numbers. Recursing over the
actual histogram tuple then realizes the same list on each complete history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1400000
universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (known : ∀ n, Fin (shape n).sites → List (List CellSparse.Factor))

/-- Carry the branch-independent physical site roster through the true outer profile
index and its returned directory, preserving both occupied rows and holes. -/
theorem stepPrivatePrograms_roster {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (step : ∀ q, BoxRoster.Realizes (((M n hn).term c q).val.rows.site)
      (fun v => ((M n hn).privatePrograms (rows n hn) c old number q v).program.boxes) (known (n+1)))
    (q : (M.epoch n c).Index) :
    BoxRoster.Realizes ((M.epoch n c).term q).val.rows.site
      (fun v => (M.stepPrivatePrograms rows number hn c old q v).program.boxes) (known (n+1)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z=y) (f : family y)
      (h : ∀ j : y.Index, BoxRoster.Realizes (y.term j).val.rows.site (fun v => (f j v).program.boxes) (known (n+1))) :
      ∀ j : z.Index, BoxRoster.Realizes (z.term j).val.rows.site
        (fun v => ((Eq.mpr (congrArg family he) f) j v).program.boxes) (known (n+1)) := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number) step q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- A roster chosen independently of the outer histogram is realized at every actual
stored row, following the incoming child tuple of that very profile. -/
theorem historyPrivatePrograms_roster
    (initial : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) (known 0))
    (step : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ j, Site.Programs (c j).val.pack.layout),
      (∀ j, BoxRoster.Realizes (c j).val.rows.site (fun v => (old j v).program.boxes) (known n)) →
      ∀ q, BoxRoster.Realizes (((M n hn).term c q).val.rows.site)
        (fun v => ((M n hn).privatePrograms (rows n hn) c old number q v).program.boxes) (known (n+1)))
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    BoxRoster.Realizes ((packHistory bottom M.epoch n).term q).val.rows.site
      (fun v => (M.historyPrivatePrograms rows number bottom base n hn q v).program.boxes) (known n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let c := fun j : Fin (fan S) => (packHistory bottom M.epoch n).term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    exact M.stepPrivatePrograms_roster rows number known hl c old (step n hl c old (fun j => ih hl.le (q.1 j))) q.2

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOriginalRoster

/-! # One original opaque source entry at each genuine retained site host -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords

variable {a C cap d t entries : ℕ} {R B U V E : Type}

/-- An original site receives its immutable one-copy description. All other
anchors contain only public one-copy factor tables in their prescribed order. -/
noncomputable def originalBoxes (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
    (i : Fin a) : List (Source.Box (Fin entries)) :=
  (Function.partialInv entry i).elim ((known i).map Sum.inl) fun j => [.inr j]

/-- Exactly the host in the original transmission schedule has this opaque box. -/
theorem originalBoxes_at (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor)) (j : Fin entries) :
    originalBoxes entry known (entry j) = [.inr j] := by simp [originalBoxes,Function.partialInv_left entry.injective]

/-- Erasing public one-copy factors leaves precisely the inverse host lookup. -/
theorem originalBoxes_private (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor)) (i : Fin a) :
    (originalBoxes entry known i).filterMap Sum.getRight? = (Function.partialInv entry i).toList := by
  cases h : Function.partialInv entry i <;> simp [originalBoxes,h,List.filterMap_map]

variable (S : Schema R B) (L : Schema U V) (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "G₀" => directory S L (originalBoxes entry known) sh lh priv rep args x y cells off box

/-- The full selected box roster in the actual final geometry contains precisely
the original transmission IDs in increasing host order. No birth, retention,
subdivision or final-binding row slot carries an additional private box. -/
theorem original_roster :
    (G₀).originalRows.map Prod.snd = (List.finRange a).filterMap (Function.partialInv entry) := by
  let G := G₀
  let keys (z : Slot a R U) := z.elim (fun i => (Function.partialInv entry i).toList) (fun _ => [])
  have each (i : Fin (roster a S L).length) :
      (((G.boxes i).filterMap Sum.getRight?).map (Prod.mk (G.owner i))).map Prod.snd =
        keys ((roster a S L).get i) := by
    change (((((roster a S L).get i).elim (originalBoxes entry known) (fun _ => [])).filterMap Sum.getRight?).map (Prod.mk (G.owner i))).map Prod.snd = _
    cases h : (roster a S L).get i <;> simp [keys,originalBoxes_private,List.map_map,Function.comp_def]
  change (G.originalRows.map Prod.snd) = _
  rw [Directory.originalRows,List.map_flatMap]
  change (List.finRange (roster a S L).length).flatMap _ = _
  refine (List.flatMap_congr (fun i _ => each i)).trans ?_
  have eqn := congrArg (List.flatMap keys) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at eqn
  rw [eqn]
  simp [roster,List.flatMap_map,keys,List.filterMap_eq_flatMap_toList]

/-- In particular the source of every selected opaque box is an injectively
named entry of the actual distributed original-input directory. -/
theorem original_once : ((G₀).originalRows.map Prod.snd).Nodup := by
  rw [original_roster]
  apply List.Nodup.filterMap _ (List.nodup_finRange a)
  intro i j u left right
  exact ((entry.injective.isPartialInv u i).mp left).symm.trans ((entry.injective.isPartialInv u j).mp right)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryCells

/-! # Removing inactive and non-anchor slots from a real cell's grouped source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0386 (filter_flat)

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

private theorem truncate {A : Type*} {n : ℕ} (room : a≤n) (f : Fin n → List A) (g : Fin a → List A)
    (small : ∀ i : Fin a, f (i.castLE room)=g i) (large : ∀ i : Fin n, (a ≤ i.val) → f i=[]) :
    (List.finRange n).flatMap f = (List.finRange a).flatMap g := by
  obtain ⟨tail,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [List.flatMap_def,List.flatMap_def,← List.ofFn_eq_map,← List.ofFn_eq_map,List.ofFn_add,List.flatten_append]
  have head : (fun i : Fin a => f (i.castLE room)) = g := funext small
  have rest : (fun i : Fin tail => f (Fin.natAdd a i)) = fun _ => [] := by
    funext i
    apply large
    simp
  rw [head,rest]
  simp

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem anchor_owner (j : Fin a) : (G₀).owner (anchorSlot S L j) = (cells j).castSucc := by
  change (siteOf x y ((roster a S L).get (anchorSlot S L j))).elim _ _ = _
  rw [anchorSlot_get]
  rfl

private theorem hole_owner : (G₀).owner (holeSlot a S L) = Fin.last C := by
  change (siteOf x y ((roster a S L).get (holeSlot a S L))).elim _ _ = _
  rw [holeSlot_get]
  rfl

private theorem rows_beyond (i : Fin (roster a S L).length) (hi : a < i.val) : (G₀).rows i=[] := by
  change ((List.finRange _).filter _).flatMap _ = _
  have empty : ((List.finRange (roster a S L).length).filter fun z => decide (anchor S L x y z=i))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _ eqn
    have h := congrArg Fin.val (of_decide_eq_true eqn)
    unfold anchor at h
    cases key : siteOf x y ((roster a S L).get z) with
    | none => simp only [key,Option.elim_none,holeSlot] at h; omega
    | some j => simp only [key,Option.elim_some,anchorSlot] at h; omega
  rw [empty,List.flatMap_nil]

/-- At a real cell only anchor rows contribute, in exactly the original
physical site-ID order. All dynamically assigned chronological piece slots
have been emptied by regrouping. -/
theorem cell_rows (c : Fin C) :
    (G₀).cellRecords c.castSucc =
      (owned c cells (List.finRange a)).flatMap (fun j => (G₀).rows (anchorSlot S L j)) := by
  let G := G₀
  change ((List.finRange (roster a S L).length).filter (fun i => decide (G.owner i=c.castSucc))).flatMap G.rows =
    ((List.finRange a).filter (fun i => decide (cells i=c))).flatMap _
  rw [filter_flat,filter_flat]
  have room : a ≤ (roster a S L).length := by simp [roster]
  apply truncate room
  · intro j
    change (if decide (G.owner (anchorSlot S L j)=c.castSucc) then _ else []) = _
    rw [anchor_owner]
    simp only [Fin.castSucc_inj,decide_eq_true_eq]
    rfl
  · intro i hi
    by_cases hole : i.val=a
    · have eqn : i=holeSlot a S L := Fin.ext hole
      rw [eqn,hole_owner]
      have ne : Fin.last C ≠ c.castSucc := by intro h; have h' := congrArg Fin.val h; simp at h'; omega
      simp [ne]
    · have past : a < i.val := by omega
      rw [rows_beyond S L boxes sh lh priv rep args x y cells off box i past]
      simp

/-- Real cells retain exactly the anchor box tables. Opaque original keys and
known paid factors therefore use the same ordinal prefix as the final network. -/
theorem cell_boxes (c : Fin C) :
    (G₀).cellBoxes c.castSucc = (owned c cells (List.finRange a)).flatMap boxes := by
  let G := G₀
  change ((List.finRange (roster a S L).length).filter (fun i => decide (G.owner i=c.castSucc))).flatMap G.boxes = _
  rw [filter_flat]
  let feed (z : Slot a R U) : List (Source.Box Orig) :=
    if (siteOf x y z).elim (Fin.last C) (fun j => (cells j).castSucc) = c.castSucc
    then z.elim boxes (fun _ => []) else []
  change (List.finRange (roster a S L).length).flatMap (fun i => if decide _ then _ else []) = _
  have same (i : Fin (roster a S L).length) :
      (if decide (G.owner i=c.castSucc) then G.boxes i else []) = feed ((roster a S L).get i) := by
    change (if decide _ then _ else []) = if _ then _ else []
    simp only [decide_eq_true_eq]
    rfl
  refine (List.flatMap_congr (fun i _ => same i)).trans ?_
  have he := congrArg (List.flatMap feed) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at he
  rw [he]
  have skip (z : Option (R ⊕ U)) : feed (.inr z) = [] := by simp [feed]
  have take (j : Fin a) : feed (.inl j) = if cells j=c then boxes j else [] := by simp [feed,siteOf]
  simp [roster,List.flatMap_map,skip,take,owned,filter_flat]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowImage

/-! # Row setup words from the actual power-table and public-header returns

The program installs powers first and then writes the secondary header, its
decoded coordinate, the dense row words and the column totals. All these
writes have known addresses in the concrete cube arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally CubeHeaderInstall

/-- The shared-memory image of the actual secondary-header write and declaration decoding. -/
def headerImage (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ) : ℕ → ℕ :=
  (stat.decoder saved).finalImage (stat.image n width old)

/-- Every address before the header or from the packet bank onward survives
both header phases. -/
theorem headerImage_outside (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ)
    (x : ℕ) (outside : x < stat.header ∨ stat.packetBase ≤ x) :
    headerImage stat n width saved old x = old x := by
  let l := stat.decoder saved
  have cnt : l.entries = stat.entries := rfl
  have endBank : stat.packetBase = stat.header+13+2*stat.entries+stat.a := rfl
  have high : stat.header+13 ≤ stat.packetBase := by omega
  have dense : l.dense = stat.header+13+stat.entries := rfl
  have sums : l.totals = stat.header+13+2*stat.entries := rfl
  have ah : l.a = stat.a := rfl
  change l.finalImage _ x = old x
  rw [l.finalOutside _ (by change x ≠ stat.header+5; omega) (by omega) (by omega)]
  simp [Inputs.image,show ¬(stat.header ≤ x ∧ x < stat.header+13) by omega]

/-- Static secondary fields other than the decoded grouping coordinate retain
the exact contents written by the native initializer. -/
theorem headerImage_field (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ)
    (k : ℕ) (hk : k < 13) (hk5 : k ≠ 5) :
    headerImage stat n width saved old (stat.header+k) = stat.value n width k := by
  let l := stat.decoder saved
  change l.finalImage _ _ = _
  rw [l.finalOutside _ (by change stat.header+k ≠ stat.header+5; omega)
    (.inl (by change stat.header+k < stat.header+13+stat.entries; omega))
    (.inl (by change stat.header+k < stat.header+13+2*stat.entries; omega))]
  simp [Inputs.image,hk]

/-- Compose the exact native power installation and the header return in their
actual order in the fixed public scheduling program. -/
def powerHeaderImage (a : CubeArena.Layout) (saved : ℕ) (old : ℕ → ℕ) :=
  headerImage a.header a.n (selectorWidth a.n a.K a.h) saved
    (CubePowers.image a.header.d a.powerBase (a.n+1) old)

/-- Every primary frame read, secondary header word and positional divisor of
local row setup is supplied by the two real installed images. The primary
metadata comes from the pinned physical frame before the power program. -/
theorem loaded_of_powerHeader (a : CubeArena.Layout) (pub : Arg → ℕ) (saved : ℕ) (old : ℕ → ℕ)
    (stat : a.header.Loaded pub old) (axes : a.header.a = a.n+1)
    (bc : frameField pub old 61 = a.h*a.b) (p62 : frameField pub old 62 = a.powerBase)
    (before : pub 0+112 ≤ a.header.header) :
    let l := rowLayout a.header a.b a.h a.powerBase
    let m := powerHeaderImage a saved old
    l.Loaded a.n pub m ∧ m a.header.header = a.header.header+13 ∧
      m (a.header.header+1) = a.header.header+13+a.header.entries := by
  intro l m
  let pw := CubePowers.image a.header.d a.powerBase (a.n+1) old
  have sep := arenaExtents a
  have ep : a.header.packetBase ≤ a.powerBase := by
    have := sep.1
    have := sep.2.1
    change a.packetEnd+8+a.h ≤ a.powerBase at this
    omega
  have hp : a.header.header+13 ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have primary (k : ℕ) (hk : k < 112) : frameField pub m k = frameField pub old k := by
    change headerImage a.header a.n (selectorWidth a.n a.K a.h) saved pw (pub 0+k) = old (pub 0+k)
    rw [headerImage_outside _ _ _ _ _ _ (.inl (by omega))]
    simp only [pw,CubePowers.image,ite_eq_right (show ¬(a.powerBase ≤ pub 0+k ∧ pub 0+k-a.powerBase < a.n+1) by omega)]
  have field (k : ℕ) (hk : k < 13) (hk5 : k ≠ 5) :
      m (a.header.header+k) = a.header.value a.n (selectorWidth a.n a.K a.h) k :=
    headerImage_field _ _ _ _ _ _ hk hk5
  have power (j : ℕ) (hj : j ≤ a.n) : m (a.powerBase+j) = a.header.d^j := by
    change headerImage a.header a.n (selectorWidth a.n a.K a.h) saved pw (a.powerBase+j) = _
    rw [headerImage_outside _ _ _ _ _ _ (.inr (by omega))]
    simp [pw,CubePowers.image,hj]
  exact ⟨⟨(primary 59 (by decide)).trans stat.d,(primary 60 (by decide)).trans (stat.a.trans axes),
    (primary 61 (by decide)).trans bc,(primary 62 (by decide)).trans p62,
    (primary 63 (by decide)).trans stat.header,field 7 (by decide) (by decide),
    field 8 (by decide) (by decide),power⟩,field 0 (by decide) (by decide),field 1 (by decide) (by decide)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowDecoderRoom

/-! # Word and address bounds of the native declaration decoder

The last compact cursor is determined by the length of the declaration in the
copied common spelling. The two dense tables begin after the whole copy. The
reservation for all ordered pair views bounds even the sum of arbitrary legal
claims, prior to the comparison with physical row lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical CubeHeaderInstall TeamContraction.JointHeader

/-- The decoder stops after the coordinate and the genuine upper-triangle
fields, exactly at the end of the declaration portion of the common header. -/
theorem decoderEnd_eq (stat : Inputs) (n saved : ℕ) (decl : Broadcast n stat.d stat.cap)
    (axes : stat.a = n+1) :
    (stat.decoder saved).start (stat.decoder saved).entries =
      saved+1+stat.profile+(DeclarationBits.spelling decl).length := by
  simp [HeaderDecode.Layout.start,HeaderDecode.Layout.entries,Inputs.decoder,
    DeclarationBits.fieldStart,axes,DeclarationBits.fieldsBefore_last,DeclarationBits.spelling_length,
    DeclarationBits.length,Nat.add_assoc]

/-- Static installation and the addressed extent of the common copy supply
every decoder width, counter, and disjointness condition. -/
theorem decoderFits_of_copy (stat : Inputs) (w n bits frame saved : ℕ)
    (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast n stat.d stat.cap)
    (axes : stat.a = n+1) (profile : stat.profile = geometry.length)
    (extent : saved+(padded (TeamContraction.JointHeader.spelling
      (geometry++DeclarationBits.spelling decl) claims) pad).length ≤ stat.header)
    (fit : stat.Fits w n bits frame) : HeaderDecode.Fits (stat.decoder saved) w := by
  have finish : (stat.decoder saved).start (stat.decoder saved).entries ≤ stat.header := by
    rw [decoderEnd_eq stat n saved decl axes,profile]
    simp [TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling] at extent
    omega
  have bank := fit.bank
  change stat.header+13+2*stat.entries+stat.a < 2^w at bank
  refine ⟨by omega,fit.cap,Nat.clog_le_of_le_pow (by change stat.a ≤ 2^w; omega),
    Nat.clog_le_of_le_pow fit.cap.le,by change 0 < stat.a; omega,?_,?_,?_,?_,?_,?_,?_⟩
  · change stat.entries < 2^w
    omega
  · change stat.header+13+stat.entries+stat.entries ≤ 2^w
    omega
  · change stat.header+5 < 2^w
    omega
  · omega
  · left
    change stat.header+5 < stat.header+13+stat.entries
    omega
  · left
    change _ ≤ stat.header+13+stat.entries
    omega
  · right
    change _ ≤ stat.header+5
    omega

/-- An arbitrary column of legal claims fits before the native checker knows
whether those claims agree with the selectors. Each ordered pair view reserves
at least the declaration cap in the actual arena. -/
theorem columnSum_room (a : CubeArena.Layout) (w : ℕ) (high : a.stop < 2^w) :
    a.header.d*a.header.d*a.header.cap < 2^w := by
  have width : a.header.cap ≤ a.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have h := Nat.mul_le_mul_left (a.header.d^2) width
  have ⟨_,_,_,_,eq,le⟩ := a.separated
  rw [pow_two] at h eq
  omega

/-- The packet bank covers all partial packet counts, even when a genuine
two-symbol choice is impossible. Ordered pair reservations cover the complete
selector prefix and exclusive declaration bound. -/
theorem staticFits_of_arena (a : CubeArena.Layout) (w frame : ℕ)
    (primary : frame+112 ≤ a.header.header) (alphabet : 0 < a.header.d)
    (stride : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s) (high : a.stop < 2^w) :
    a.header.Fits w a.n (Cube.Tally.selectorWidth a.n a.K a.h) frame := by
  let sq := a.header.d*a.header.d
  have sqpos : 0 < sq := Nat.mul_pos alphabet alphabet
  have ⟨_,_,_,_,views,cell⟩ := a.separated
  rw [pow_two] at views
  have viewsFit : sq*a.pairStride < 2^w := by dsimp [sq]; omega
  have pairPos : 0 < a.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have pairFit : a.pairStride < 2^w :=
    (Nat.le_mul_of_pos_left a.pairStride sqpos).trans_lt viewsFit
  have ⟨bank,space,powers⟩ := arenaExtents a
  have stopFit : a.packetEnd < 2^w := by
    change a.packetEnd+8+a.h ≤ a.powerBase at space
    omega
  have bankFit := bank.trans_lt stopFit
  refine ⟨?_,bankFit,(Nat.le_mul_of_pos_right sq pairPos).trans_lt viewsFit,?_,?_,?_⟩
  · unfold Inputs.packetBase at bankFit
    omega
  · have ch : a.header.d.choose 2 ≤ sq := by
      simpa only [sq,pow_two] using Nat.choose_le_pow a.header.d 2
    have power := (Nat.pow_le_pow_left ch a.n).trans (Nat.pow_le_pow_right sqpos (Nat.le_succ a.n))
    have cap : max 1 ((a.header.d.choose 2)^a.n) ≤ sq^(a.n+1) :=
      max_le (pow_pos sqpos _) power
    have room := (Nat.mul_le_mul_left (2*a.header.blocks) cap).trans
      (Nat.le_mul_of_pos_right _ stride)
    have endEq : a.packetEnd = a.header.packetBase+
        (2*a.header.blocks*sq^(a.n+1))*Cube.Tally.bankWidth a.n a.b a.h a.K a.s := by
      unfold CubeArena.Layout.packetEnd bankStop
      dsimp only [sq]
      ring
    omega
  · unfold CubeArena.Layout.pairStride at pairFit
    omega
  · unfold CubeArena.Layout.pairStride at pairFit
    omega

/-- The singleton bank bounds the physical block width and the public mean
array reserves one entry per product label. Thus both scalar operands of the
power/header boot fit whenever the actual arena fits. -/
theorem bootScalars_of_arena (a : CubeArena.Layout) (w : ℕ)
    (alphabet : 0 < a.header.d) (blocks : 0 < a.header.blocks) (high : a.stop < 2^w) :
    a.h*a.b < 2^w ∧ a.header.d^(a.n+1) < 2^w := by
  have labels : 0 < a.alphabet := pow_pos alphabet _
  have payload := (Nat.le_mul_of_pos_left (a.h*a.b) blocks).trans
    (Nat.le_mul_of_pos_left _ (pow_pos labels 2))
  have ⟨_,_,vertex,publicLe,views,cells⟩ := a.separated
  have single : a.alphabet^2*(a.header.blocks*(a.h*a.b)) ≤ a.vertexBase :=
    Nat.le_add_left _ _
  have counts := (arenaExtents a).2.2
  have table : a.alphabet ≤ a.powerBase := by
    unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
    omega
  change _ ∧ a.alphabet < 2^w
  omega

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanks

/-! # Routed finite-field paths in the native packet banks

A chronological team tape, a common strict-row word, and an owned table
lookup all use the same distributed assignment. The selector and incident
wires of the lookup are read from the path reconstructed by the finite-field
diagonal bijection. A single vertex is indexed by its packet and cube corner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally Padding.Banks
open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalTallyPacketEmit
open scoped Classical

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "Packets" => Packet L.dimension L.alphabet L.blocks
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "path" => Prod.snd (V.read R raw)

/-- The true physical scatter data obtained by reading the routed raw choices. -/
noncomputable def bankData (packetBase singleBase : ℕ) :
    Padding.Banks.Data L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply :=
  Assignment.bankData raw.1.2 packetBase singleBase

/-- The table lookup for this actual packet and cube corner, using the very
selector, antipodal end words and edge words in the reconstructed field path. -/
noncomputable def visit (packetBase : ℕ) (p : Packets) (v : Vertex (L.dimension+1)) :
    Visit L.dimension L.bitWidth L.copies L.alternatives L.supply :=
  ⟨OwnedVertex.bankAt packetBase (bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply) p,
    path.2.2.2.1 p,v,path.2.2.1 p,path.2.2.2.2 p⟩

/-- Redistributing the reconstructed physical path returns exactly the original
selector tuple and all of its routed bits, including the co-located rows. -/
theorem read_routed :
    ((Assignment.adaptivePathEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth
      L.copies L.alternatives L.supply (V.owners R)) path).2 = raw.1 := by
  let E := Assignment.adaptivePathEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth
    L.copies L.alternatives L.supply (V.owners R)
  change (E (E.symm (_,raw.1))).2=raw.1
  rw [E.apply_symm_apply]

/-- Actual singleton contents are the independently assigned singleton lanes in the
same reconstructed path used for the inherited cell and packet weights. -/
theorem bank_single (packetBase singleBase : ℕ) (z : SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)) :
    (V.bankData R raw packetBase singleBase).value z.1.val z.2 = path.2.1 z :=
  SingleRowData.extendSlots_apply (fun q => Assignment.lookup raw.1.2 (.inl q)) z

/-- A successful native scatter of this vertex is the physical bank read by
the exact diagonal table visit, at all locally attached ends and incident edges. -/
theorem visit_bank (packetBase singleBase : ℕ) (m : Memory w) (p : Packets) (v : Vertex (L.dimension+1)) :
    (V.bankData R raw packetBase singleBase).Holds m (.vertex p v) ↔
    let z := V.visit R raw packetBase p v
    VertexAt m z.base z.selector z.vertex z.ends z.supply := Iff.rfl

/-- The finite-field lookup at this physical address returns the actual factor
of the selected packet network at the indexed corner. -/
theorem visit_value (packetBase : ℕ) (p : Packets) (v : Vertex (L.dimension+1)) :
    L.table p ((V.visit R raw packetBase p v).entry D) =
      (packetNetwork D L.bitWidth L.supply (path.2.2.2.1 p)).read (packetTables (L.table p) D (path.2.2.2.1 p))
        (path.2.2.2.2 p) (path.2.2.1 p) v := rfl

/-- Exact assignment of each returned vertex word to the symbol's greedy owner. -/
theorem visit_of_owned (packetBase singleBase : ℕ) (m : Memory w) (team : Fin (R+1))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=team → (V.bankData R raw packetBase singleBase).Holds m x)
    (p : Packets) (v : Vertex (L.dimension+1)) (owned : V.owners R raw.1.1 (vertexLabel p v axis)=team) :
    let z := V.visit R raw packetBase p v
    VertexAt m z.base z.selector z.vertex z.ends z.supply :=
  (V.visit_bank R raw packetBase singleBase m p v).mp (views (.vertex p v) ((View.vertex_row_owner axis p v).symm ▸ owned))

/-- The actual native selector-dependent shared and private words of the entire
field path agree with encoding its original routed choices. -/
theorem read_tapes :
    ((pathWordsEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply (V.owners R)) path).2 =
      ⟨raw.1.1,nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1) raw.1.2⟩ := by
  let enc := Equiv.sigmaCongrRight (fun u => nativeWordsEquiv L.bitWidth L.supply u
    (chosen L.bitWidth L.supply u) (V.owners R u))
  exact congrArg enc (V.read_routed R raw)

/-- The word on each shared row contains its selected crossing wires once. -/
theorem shared_tape (pair : Symbols L.alphabet) :
    (((nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).1 pair).val =
      commonCrossings L.bitWidth axis pair raw.1.1 path.2.2.2.2 path.2.1 :=
  nativeWordsEquiv_shared raw.1.2 pair

/-- The actual native dispatcher consumes the chronological team word supplied by
the same shared/private equivalence, even if both sides are on this team. -/
theorem team_tape (team : Fin (R+1)) (l : TeamRowPrepare.Layout) (dim : l.d=L.alphabet)
    (id : l.teamID=team.val) (packetBase singleBase : ℕ) :
    (((nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).2 team).val =
      TeamRows.choices l (TeamRows.wordOwner (Fin.val ∘ V.owners R raw.1.1))
        ((V.bankData R raw packetBase singleBase).privateTapeAt l) :=
  nativeWordsEquiv_teamRows ⟨Fin.val,Fin.val_injective⟩ raw.1.2 team l dim id packetBase singleBase

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTieWork

/-! # Reading final work prefixes from the returned geometry itself

The terminal geometry publishes each full staging extent. Subtracting its
site's true incoming width recovers the work prefix for final ties directly
on those output pins, including sites with an empty private or incoming part.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses Word Subdivision.Gates
open scoped Classical

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

private noncomputable def workSource : Frame σ (Fin s × Bool × Fin w) :=
  (Views.frame F).withInput.select fun z =>
    if z.2.1 then .inr (.inr (.inr (2,z.1)),z.2.2) else .inl (F.auxWidth z.1 z.2.2)

/-- Recover all work widths from the full extents and virtual incidence markers on the same geometry. -/
theorem recover :
    ∃ f : Frame σ (Fin s × Fin w), f.size ≤ (Views.frame F).size+1+s*3*(100*(w+1)^2) ∧
      ∀ x i, value (fun j => f.eval x (i,j)) =
        value (x ∘ F.auxWidth i) - value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) := by
  let expr : WidthExpr Bool := .binary .sub (.field false) (.field true)
  obtain ⟨f,hs,he⟩ := WorkWords.exists_words (workSource F) id (fun _ => expr)
  refine ⟨f,?_,?_⟩
  · simpa [workSource,expr,WidthExpr.nodes] using hs
  · intro x i
    let a := fun t => value (fun j => (workSource F).eval x (i,t,j))
    have ha : a false = value (x ∘ F.auxWidth i) := by simp [a,workSource,Function.comp_def]
    have hb : a true = value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) := by simp [a,workSource]
    have fit : expr.Fits w a := ⟨value_lt _,value_lt _,(Nat.sub_le _ _).trans_lt (value_lt _)⟩
    have eval : expr.eval a = a false-a true := rfl
    exact (he x i fit).trans (eval.trans (congrArg₂ Nat.sub ha hb))

/-- Raw geometry pins retained beside the recovered site work words. -/
def retained : Fields s m np C d k w (σ ⊕ (Fin s × Fin w)) where
  sites := F.sites
  cells := F.cells
  owner u j := .inl (F.owner u j)
  ptr u j := .inl (F.ptr u j)
  edgeWidth u j := .inl (F.edgeWidth u j)
  auxWidth u j := .inl (F.auxWidth u j)
  portWidth u j := .inl (F.portWidth u j)

/-- The work-pin prefix leaves all geometry representations available in the same frame. -/
theorem retained_rep {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m)
    (ports : P ↪ Fin np) (f : Frame σ (Fin s × Fin w)) (x : σ → Bool)
    (rep : Represents N cell aux sites edges ports F x) :
    Represents N cell aux sites edges ports (retained F) (f.withInput.eval x) := by
  constructor
  all_goals first
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.owner
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.src
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.dst
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.attach
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.edge
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.stage
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.port
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.edgeHole
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.stageHole
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.portHole

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin np)
    {x : σ → Bool}

/-- On every represented final network the recovered prefix is the current program's exact work size. -/
theorem recover_value (rep : Represents N cell (fun u => (state u).size) sites edges ports F x)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (f : Frame σ (Fin s × Fin w)) (hf : ∀ i, value (fun j => f.eval x (i,j)) =
      value (x ∘ F.auxWidth i)-value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))) :
    WorkWords.Covers sites (fun u => (state u).work) f x := by
  have h := Views.EndpointData.of_rep N F sites edges ports rep
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left (state v).incoming (state v).work).trans_lt
      ((rep.stage v).symm.trans_lt (value_lt _))
  constructor
  · intro v
    rw [hf,rep.stage,Views.input_size N F sites edges ports h fit,← hin v,Site.size,Nat.add_sub_cancel]
  · intro i hi
    rw [hf,rep.stageHole i hi,Nat.zero_sub]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end
