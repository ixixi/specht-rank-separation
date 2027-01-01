module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0405
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0379
public import OAI.Computability.BorderVNP.PlaneProof.S0406
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0403
public import OAI.Computability.BorderVNP.PlaneProof.S0406B
public import OAI.Computability.BorderVNP.PlaneProof.S0368

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedDeliveredView

/-! # True delivered strict-row words at the outer team's native row entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- A passing physical shared assignment, when read from the actual successful
receivers, prepares either owner's complete strict-side scatter and vertex role.
The current memory may already contain earlier role outputs. -/
theorem SharedWriters.strict_side_ready (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (A : Padding.Banks.Data a q blocks b h K s) (p : Symbols q) (high : Bool)
    (pass : passesLengths b s A.select decl)
    (emits : sharedWords decl ⟨⟨A.select,pass⟩,fun _ => rowCrossValue A.supply (fun z => A.value z.1.val z.2)⟩ =
      f.receivedRows g group)
    (pub : Arg → Word w) (r₀ : Bank w) (m : Memory w) (power vertexBase stop out : ℕ) :
    let u := if high then group p.val.2 else group p.val.1
    let l := TeamRowPrepare.Layout.ofShared g u.val
    let k := key (oriented p high)
    let old := (H u).history.val.2.2
    Seed A l power pub old → Allocation A l power vertexBase stop w →
    readings r₀ 7 = out → vertexBase ≤ out → out+(2*blocks*(q.choose 2)^a)*(3*2^a) ≤ stop →
    (∀ j ∈ source l power a, m j = old j) → TeamRowPrepare.ReadyRow l (readings m) k (.ofWords r₀ m) →
    OwnedStages.SideReady (A.packet p high (l.view k) (l.crossing k)) (A.side power l.header out)
      pub (source l power a) r₀ m := by
  intro u l k old seed room cursor low endRoom previous ready
  have axis : A.axis = decl.1 := Fin.ext (seed.axis.symm.trans frame.axis)
  obtain ⟨sels,crosses⟩ := writer.physical_streams frame A.select pass A.supply (fun z => A.value z.1.val z.2) emits p high
  have ptr : l.view k = if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2 := by
    rw [TeamRowPrepare.Layout.ofShared_view,frame.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,TeamRowPrepare.Layout.ofShared,pairRegion,pow_two]
  apply strict_ready seed room p high r₀ out cursor low endRoom previous ready
  · rw [region,ptr,axis]
    exact sels
  · rw [region,ptr,axis]
    exact crosses

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorSupplementalCost

/-! # Charging the supplemental initializer after native exterior compression -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellSparse Cube.TeamRowClock

variable {Site : Type} {w : ℕ}

/-- The cell placement used by the initializer after the sparse pass publishes
the address and length of its encoded field. -/
def Owned.placed (o : Owned) (l : Layout) (p : Placed Site) : Placed Site :=
  { p with externalBase := o.dest l, external := o.field.bytes }

/-- Updating the exterior preserves the typed public and original-site parts. -/
theorem Owned.placed_parts (o : Owned) (l : Layout) (p : Placed Site) :
    (o.placed l p).parts = p.parts := rfl

/-- The compressed placements still describe the cells in the live geometry sort. -/
theorem supplemental_shape {S : Type} {C : ℕ} {D : CellPacketGeometry.SiteWords.Directory S Site C}
    (l : Layout) (o : Fin C → Owned) (p : Fin C → Placed Site) (shape : TypedBatch.SourceShape p D) :
    TypedBatch.SourceShape (fun c => (o c).placed l (p c)) D :=
  ⟨shape.privateWires,shape.boxes,shape.records,shape.reports⟩

/-- The supplemental task in the same compact slot after publishing its sparse field. -/
def Owned.supplemental (o : Owned) (l : Layout) (src : Supplement.Batch.Owned Site) :
    Supplement.Batch.Owned Site :=
  { src with placed := o.placed l src.placed }

/-- Its seven-word initializer is exactly the task whose row and sources were
established by the native sparse writer. -/
theorem Owned.supplemental_typed (o : Owned) (l : Layout) (src : Supplement.Batch.Owned Site) :
    (o.supplemental l src).typed = o.typed l src.typed := rfl

/-- The compact ordinal selects both the true original supplemental task and
the exterior encoded for its global cell. -/
noncomputable def supplementalRow (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (i : ℕ) : Supplement.Batch.Owned Site :=
  (cells (TypedTaskBuilder.globalCell l.toLayout mem i)).supplemental sl
    (Supplement.Batch.produced l mem p geom extra i)

/-- Read the compact task row, encoded bytes, and original chunk sources from the
native sparse pass's output. The prepass only supplies the old row and its geometry. -/
theorem produced_stored_after (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (before after : Memory w) (i : ℕ) (hi : i < sl.count) :
    let owned := fun j => cells (TypedTaskBuilder.globalCell l.toLayout mem j)
    let tasks := fun j => (Supplement.Batch.produced l mem p geom extra j).typed
    readings after = written sl owned (readings before) sl.count →
      Protected sl owned tasks →
      (tasks i).Stored before sl.tasks i →
      WordsAt (readings before) (tasks i).cell.descriptorBase (descriptors (tasks i).cell.chunks) →
      (∀ c ∈ (tasks i).cell.chunks, c.Stored (readings before)) →
      let task := (supplementalRow l mem sl cells p geom extra i).typed
      task.Stored after sl.tasks i ∧ task.cell.Stored after := by
  intro owned tasks post safe row desc chunks
  exact stored_after sl owned tasks before after post safe i hi row desc chunks

/-- Sum the compressed task units in their physical row order. Relocation of the
descriptor, scratch, and burst addresses does not affect the global cell charge. -/
theorem produced_units (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (w description : ℕ) :
    let rows := supplementalRow l mem sl cells p geom extra
    (∑ i ∈ Finset.range (l.before mem l.cells), Supplement.units (rows i).placed (rows i).extra w description) =
      assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
        (fun c => Supplement.units ((cells c.val).placed sl (p c.val)) (extra c.val) w description) := by
  intro rows
  rw [←Fin.sum_univ_eq_sum_range]
  exact TypedTaskBuilder.sum_owned l.toLayout mem
    (fun c => Supplement.units ((cells c).placed sl (p c)) (extra c) w description)

/-- Bound the supplemental prepass, typed initializer, and dispatch using the
stored sources of the compressed cells and the exact global owner-indexed sum. -/
theorem produced_nativeCharge_le (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (description : ℕ) (f : CellDispatch.Frame) (m mt : Memory w) (hw : 0<w)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells p geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (p c).headerWidth+(Packet.Source.boxBody ((p c).factors j)).length ≤ description) :
    Supplement.Batch.nativeCharge (supplementalRow l mem sl cells p geom extra) f mt (l.before mem l.cells) ≤
      64+11*f.count+100*(l.before mem l.cells)+308*(assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
        (fun c => Supplement.units ((cells c.val).placed sl (p c.val)) (extra c.val) w description)) := by
  rw [←produced_units l mem sl cells p geom extra w description]
  apply Supplement.Batch.nativeCharge_of_stored m _ description f mt hw stored
  intro i hi
  obtain ⟨hc,ho,_⟩ := TypedTaskBuilder.global_spec l.toLayout mem hi
  exact body _ hc ho

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenGridProcessors

/-! # One initial physical tile for every processor in the selected batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing Filter TeamScales Epoch PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E degree Q A B j : ℕ} {s : EpochScales S a extra}

/-- The initial cover grows faster than its fixed single-level loss, so
after one common threshold the physical tile list covers the whole batch. -/
theorem JointSchedule.eventually_frozen_grid_processors (b : JointSchedule s E degree Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      r ≤ ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) r n-1) := by
  filter_upwards [b.eventually_lengths 0,eventually_rpow_gap (by norm_num : (0:ℝ)<9/10) (CoverScale.factor (Cube D))]
    with n measured floor
  let r := stretch b.ρ n
  let start := CoverScale.initialDepth (Cube D) r n
  have positive : 0 < start := Nat.succ_pos _
  have tile : ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) (start-1) = CoverScale.sites (Cube D) start := by
    have h : start-1+2=start+1 := by omega
    simp only [ExternalSew.GridHosts.tileCount,CoverScale.sites,h,Fintype.card_fun,Fintype.card_fin]
  rw [Real.rpow_zero,mul_one] at floor
  have factorPos : (0:ℝ) < CoverScale.factor (Cube D) := by exact_mod_cast zero_lt_one.trans (CoverScale.one_lt_factor _)
  have lower : (r:ℝ) ≤ (CoverScale.sites (Cube D) start : ℝ) :=
    ((le_div_iff₀ factorPos).mpr (mul_le_mul_of_nonneg_left floor (by positivity))).trans measured.cover.2.2.1.le
  change r ≤ ExternalSew.GridHosts.tileCount _ (start-1)
  rw [tile]
  exact_mod_cast lower

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent

/-! # Common header positions across different scheduled relay widths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal.Layout Routing JointHeader

variable {R r link : ℕ} (L M : WireLayout (R+1) r link) (size : M.header=L.header)

include size

/-- The header is the literal prefix of each exterior block. Two schedules
may assign different lengths to both relay legs and still read the same
header from every physical exterior. -/
theorem observed_eq_of_header_length (ext : Exterior R r link → Bool) (b : Block (R+1)) :
    observed M ext b = observed L ext b := by
  apply List.ext_getElem (by simpa only [observed_length] using size)
  intro i hi hj
  let x : Fin M.header := ⟨i,hi.trans_eq (observed_length ..)⟩
  let y : Fin L.header := ⟨i,hj.trans_eq (observed_length ..)⟩
  have hp : M.position b (.inl x) = L.position b (.inl y) := Fin.ext rfl
  have same := congrArg (fun a : Fin (r*link) => ext (b,finProdFinEquiv.symm a)) hp
  exact (congrFun (observed_bits M ext b) x).trans (same.trans (congrFun (observed_bits L ext b) y).symm)

/-- Change the scheduled widths at a fixed physical header without touching
any of the raw wires, including wire bits outside the header. -/
def HeaderExterior.changeLayout (header : List Bool) : HeaderExterior L header ≃ HeaderExterior M header where
  toFun x := ⟨x.val,fun b => (observed_eq_of_header_length L M size x.val b).trans (x.property b)⟩
  invFun x := ⟨x.val,fun b => (observed_eq_of_header_length L M size x.val b).symm.trans (x.property b)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsBatch

/-! # Complete traversal and exact tape replay of native finite report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM
open TeamContraction

/-- All memory updates, in true owned-row order. -/
def image (l : Layout) (rows : List Row) (m : ℕ → ℕ) := rows.foldl (fun mem row => row.image l mem) m

/-- The public three header reads and address bounds at their actual
chronological locations. The recursively computed memory is the preceding
row's explicit counter and bit image. -/
def Inputs (l : Layout) (w : ℕ) : List Row → ℕ → (ℕ → ℕ) → Prop
  | [],_,_ => True
  | r::rs,p,m => r.Stored p m ∧ r.Fits l w p ∧ Inputs l w rs (p+6) (r.image l m)

/-- All report guesses, and all deterministic work for exactly those rows. -/
def ticks : List Row → ℕ
  | [] => 1
  | r::rs => 1+(beginCell.slots+publish.slots+6*r.bits.length+6)+ticks rs

private theorem loop_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (rows : List Row) (s : Bank w) (m : Memory w) (p : ℕ)
    (loaded : l.Loaded (readings s)) (ptr : (s 0).val=p) (stop : (s 1).val=p+6*rows.length)
    (inputs : Inputs l w rows p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 0 1 cell) s m es t mt ∧
      TraceOK es (rows.flatMap Row.bits) (ticks rows) ∧ traceCost es=ticks rows ∧ readings mt=image l rows (readings m) := by
  induction rows generalizing s m p with
  | nil =>
    have endLoop : ¬s 0<s 1 := by change ¬(s 0).val<(s 1).val; simp [ptr,stop]
    exact ⟨_,s,m,.whileDone endLoop,by simp [TraceOK,tick,ticks],
      by simp [traceCost,tick,ticks,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],rfl⟩
  | cons r rs ih =>
    have advance : p+6*(r::rs).length=p+6+6*rs.length := by simp; omega
    have runLoop : s 0<s 1 := by change (s 0).val<(s 1).val; rw [ptr,stop,advance]; omega
    obtain ⟨es,u,mu,one,trace,cost,mem,pos,limit,keep⟩ :=
      cell_run pub mac s m l r p ptr loaded inputs.1 inputs.2.1
    obtain ⟨fs,t,mt,rest,tail,bound,final⟩ := ih u mu (p+6) keep pos (limit.trans (stop.trans advance)) (mem ▸ inputs.2.2)
    refine ⟨_,_,_,.whileStep runLoop one rest,?_,?_,?_⟩
    · rw [ticks,show 1+(beginCell.slots+publish.slots+6*r.bits.length+6)+ticks rs =
        (beginCell.slots+publish.slots+6*r.bits.length+6+ticks rs)+1 by omega]
      exact (trace.append tail).cons_tick
    · change 1+traceCost (es++fs)=_
      rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,cost,bound,ticks]
      omega
    · rw [final,mem]; rfl

/-- A complete native preparation for any chosen chronological field report
bits. The final image covers all report tails and all supplement counters,
and every prefix bit is consumed at its real owned-cell address. -/
theorem prepare_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (rows : List Row) (ptr : (pub 0).val=l.frame) (seed : l.Seed rows.length (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (room : l.headers+6*rows.length < 2^w)
    (inputs : Inputs l w rows l.headers (readings m)) :
    ∃ es t mt, Runs pub mac prepareReports s m es t mt ∧ TraceOK es (rows.flatMap Row.bits) es.length ∧
      traceCost es ≤ setup.slots+ticks rows ∧ readings mt=image l rows (readings m) := by
  obtain ⟨«as»,u,init,head,hcost,loaded,pos,stop⟩ := setup_run pub mac s m l rows.length ptr seed frame control room
  obtain ⟨bs,t,mt,run,body,bcost,mem⟩ := loop_run pub mac l rows u m l.headers loaded pos stop inputs
  refine ⟨_,_,_,init.seq run,?_,?_,mem⟩
  · simpa only [List.nil_append,List.length_append,← body.1] using head.append body
  · rw [show traceCost («as»++bs)=traceCost «as»+traceCost bs from VPVNP.RAMBuckets.cost_append ..,bcost]
    omega

/-- A second native run using the same supplied choices must have the same
return, memory and chronological execution. This rules out surplus private
branch traces in the report preparer. -/
theorem prepare_unique {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {es fs t u mt mu} (first : Runs pub mac prepareReports s m es t mt)
    (second : Runs pub mac prepareReports s m fs u mu)
    (bits : es.flatMap Event.choices=fs.flatMap Event.choices) : es=fs ∧ t=u ∧ mt=mu :=
  unique_returns (c := prepareReports) (by decide) first second (tail := []) (tail' := []) (by simpa using bits)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankFiniteSeedState

/-! # Initial bank caps on the saved seed state of the outer program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP Inherited BottomGridBank BottomReports
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] [Fintype K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (W.routedFine position).Tables K) (copies : ℕ)

local notation "axes" => Fintype.card (Cube D)
local notation "V₀" => GridHosts.tileCount axes d
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "cap₀" => seedBoxCapacity n r axes d degree
local notation "pr" => finiteSeedPrograms W position siteID edgeID portID table copies
local notation "bottom" => finiteSeedPack W position table copies

open BorderVNP.Epoch.Round
attribute [local instance] portFintype

variable {w : ℕ} (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies (Pack.table bottom) words

/-- Present the finite-field bottom programs on the actual normalized seed state,
whose layer-zero port enumeration is the one consumed by the outer machine. -/
noncomputable abbrev finiteSeedStatePrograms : Site.Programs ((state₀).pack.layout) :=
  changePrivateInstance _ pr

private theorem siteCap_instance {D lev : ℕ} {P I K : Type} [Fintype I]
    {bits : P → ℕ} {L : ℝ} {p : Pack D P bits K} (r : SiteRoutes p I lev L)
    {f g : Fintype P} (old : @Site.Programs D P f bits p.layout) (full ex : Bool) (B : ℕ)
    (h : @SiteCap D K P I f _ bits lev L p r
      (if full then @Site.Programs.fullFields D P f bits _ old else @Site.Programs.bankFields D P f bits _ old) ex B) :
    let next := changePrivateInstance (fin := f) (fin' := g) p.layout old
    @SiteCap D K P I g _ bits lev L p r
      (if full then @Site.Programs.fullFields D P g bits _ next else @Site.Programs.bankFields D P g bits _ next) ex B := by
  obtain rfl : f = g := Subsingleton.elim _ _
  cases full <;> exact h

set_option maxHeartbeats 1200000 in
/-- The public count, the full stored-and-expanded count and the scalar bound of the actual
seed lineage hold in the port enumeration consumed by the outer program at level zero. -/
theorem finiteSeedStatePrograms_bounds (dB : ℕ) :
    let programs := finiteSeedStatePrograms S W position siteID edgeID portID table copies words
    SiteCap (state₀).route programs.bankFields false (seedPublicBase degree) ∧
    (∀ ex, SiteCap (state₀).route programs.fullFields ex (baseMass degree cap₀ H₀ copies dB)) ∧
    ∀ v, (programs v).program.ScalarBound (max (max 2 (max copies cap₀)) (max 1 (programs v).program.size)) := by
  intro programs
  let route := seedRoutes S G d order position copies (Pack.table bottom)
  let outer := portFintype (P := Fin V₀) (k := fan S) (b := 0)
  obtain ⟨pub,_,scalar⟩ := finiteSeedPrograms_bounds S W position siteID edgeID portID table copies
  refine ⟨?_,?_,scalar⟩
  · have cap := siteCap_instance (f := Fin.fintype V₀) (g := outer) route pr false false (seedPublicBase degree) pub
    exact cap
  · intro ex
    have cap := siteCap_instance (f := Fin.fintype V₀) (g := outer) route pr true ex (baseMass degree cap₀ H₀ copies dB)
      (finiteSeedPrograms_full_within S W position siteID edgeID portID table copies ex dB)
    exact cap

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end
