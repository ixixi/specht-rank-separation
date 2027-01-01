module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0447
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0251
public import OAI.Computability.BorderVNP.PlaneProof.S0257
public import OAI.Computability.BorderVNP.PlaneProof.S0444
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0203
public import OAI.Computability.BorderVNP.PlaneProof.S0429
public import OAI.Computability.BorderVNP.PlaneProof.S0445B
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0422

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveHeaderProfile

/-! # Recovery of the source profile from a genuine positive geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP BurstRAM RoutingISA VerifierNetwork PackedHistoryCircuit TeamContraction ProcessorSlots
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {σ S V I : Type*} [Fintype σ] [Fintype S] [Fintype V]
variable {reserve active axes groups cap teams dim tally w o b d : ℕ} {L : Pins.Layout}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Every actual successful geometry reconstruction on the parsed physical packet
determines a unique original history for its checked profile encoding. The output
bank, choice tape and signed contribution belong to the same native return. -/
theorem profile_of_return (p : Fields) (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fits : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (encode : I ≃ {v : Fin reserve → Bool // validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) v})
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (post : ProfileOperands P f A rp pub p.bits mem) (D : Packing.Directory.Layout) (head free team : ℕ)
    (boot : Stripe) (bootBits : List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) (froom : f.Fits w (pub 0).val) :
    let t := geometryTable history order fits emit x
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let packed := Allocation.packed fresh reserve t.size o b w
    let bits := serialized (packet (w:=w) fresh packed t (profileSources f))
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w → ∀ {es after result},
      Runs pub mac reconstruct bank mem es after result →
      (∃! q : I, (encode q).val = p.profile) ∧
        GeometryReturn pub mac bank mem fresh (Allocation.dest fresh reserve t.size o b)
          (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fits emit x p.profile) es after result := by
  intro t st packed bits fs image extension past before width positive literal budget room es after result run
  have copied : ProfileOperands P f A rp pub (Cube.RouteRecords.emittedHeader p.profile p.cube tally p.rawCounts 0) mem :=
    p.bits_eq_emitted ▸ post
  obtain ⟨check,complete⟩ := checked_geometry_runs history order fits emit x P f A rp pub mac bank mem p.profile
    (Cube.DeclarationBits.spelling p.cube) tally 0 p.rawCounts copied D head free team boot bootBits strings
    fresh off ell old froom image extension past before width positive literal budget room
  have valid := check.mp ⟨es,_,run.execute⟩
  let q := encode.symm ⟨p.profile,valid⟩
  have correct : (encode q).val = p.profile := congrArg Subtype.val (encode.apply_symm_apply _)
  obtain ⟨trace,z,mz,success⟩ := complete valid
  have same := (success.unique _ es).mp run.execute
  obtain rfl := same.1
  obtain ⟨_,rfl,rfl⟩ := run.eq_of_shared_events success.run (tail:=[]) (tail':=[]) rfl
  exact ⟨⟨q,correct,fun z hz => encode.injective (Subtype.ext (hz.trans correct.symm))⟩,success⟩

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeRouteWindow

/-! # The measured cost of the four real routing passes at a prepared signed branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset TeamContraction.ProcessorSlots
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0232 (route_iff)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0251 (prepare_iff)
variable {w : ℕ}

/-- The native range scan pays the selected role's real per-bit rate, including the
smaller rate for outbound original data. This holds for every accepted word spelling. -/
theorem transmission_image_cost {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : l.Image row before (readings m)) (al : l.Allocated w) (ordered : l.Ordered)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before) (hf : (pub 0).val=l.frame)
    (loaded : l.frameFields before) (f : BroadcastFrame) (atFrame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : RouteRanges l pub m) (z : TableReturn pub mac s m) :
    let team := directoryFrame pub m 0
    traceCost z.val.1 ≤ setup.slots+(20+decision.depth)*l.count+
      (∑ i ∈ range l.count, (tableRange l m i).teamCost team)+1 := by
  intro team
  let a := Schedule.of_table image al pub hf loaded f atFrame fit teams capacity
  let rows := tableRange l m
  have count := image_count image al pub hf loaded
  have spans (i : ℕ) (hi : i < (directoryFrame pub m 13).val) : ScheduledRange f _ (rows i) :=
    ScheduledRange.of_table image al rowsFit initial f teams (count ▸ hi)
  have teamVal : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using a.frame.1
  have table := image_directory image al pub hf loaded
    (fun i hi => Range.directorySeparated_of_ordered ordered _ _ (ranges.destinations i hi))
  have safe := allTableArithmetic rows team a teamVal (directoryFrame pub m 13).val spans
    (fun i hi => teams.symm ▸ Range.scheduleSeparated_of_ordered image ordered pub hf loaded _ _ (ranges.destinations i (count ▸ hi)))
  obtain ⟨bits,permit,_,stream⟩ := table_sound rows pub mac m s table safe z.property
  have cost := (table_return_effects rows pub mac m s bits (table bits) permit z stream).2.1
  simpa only [count] using cost

/-- Charge the exact startup, pin and all four routing stages to the paper's physical core
budget. The post-schedule row fields are read from the actual returned scheduler memory. -/
theorem coreTicks_covers_route (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val=l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : ∀ mt : Memory w, l.Image row (readings m) (readings mt) → RouteRanges l pub mt)
    (used pinTicks count : ℕ) (startup : used ≤ jointBudget count w+f.readTicks+2)
    (pins : pinTicks ≤ pinSetup.slots+17*(f.processors*f.literal)+1) :
    ∃ mt : Memory w, l.Image row (readings m) (readings mt) ∧
      ∀ z : Returns route pub mac s m, used+pinTicks+traceCost z.val.1 ≤
        coreTicks count f l row (tableRange l mt) (directoryFrame pub mt 0) := by
  obtain ⟨es,t,mt,pre,ct,_,image⟩ := scheduleTable_image pub mac s m l row al rowsFit hf loaded initial
  change l.Image row (readings m) (readings mt) at image
  have test := route_checks pub mac t mt image al ordered rowsFit hf loaded f im fit teams capacity
  refine ⟨mt,image,?_⟩
  rintro ⟨⟨fs,q,mq⟩,go⟩
  obtain ⟨x,mx,«as»,bs,rfl,begin,transmit⟩ := Runs.seq_iff.mp (route_iff.mp go)
  obtain ⟨y,my,cs,ds,rfl,schedule,checks⟩ := Runs.seq_iff.mp begin
  obtain ⟨rfl,rfl,rfl⟩ := schedule.unique_of_deterministic (by decide) pre
  obtain ⟨rfl,passed⟩ := test.sound checks
  obtain ⟨hs,_,valid,cost⟩ := test.complete passed
  obtain ⟨rfl,_,_⟩ := checks.unique_of_deterministic (by decide) valid
  have scan := transmission_image_cost pub mac x _ image al ordered rowsFit initial hf loaded f
    (image.broadcast_of_ordered ordered hf im) fit teams capacity (ranges _ image) ⟨(bs,q,mq),transmit⟩
  change used+pinTicks+traceCost ((cs++ds)++bs) ≤ _
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at ct cost scan ⊢
  unfold coreTicks routingCheckTicks
  omega

/-- Charge the same routing kernel when the physical history interpreter already supplies
a combined startup, pin and pre-route charge. The arithmetic cancels both fixed prefix
allowances, which prevents charging the literal input scan twice. -/
theorem coreTicks_covers_profile_route (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val=l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : ∀ mt : Memory w, l.Image row (readings m) (readings mt) → RouteRanges l pub mt)
    (count prefixCost beforeTicks : ℕ)
    (paid : prefixCost ≤ (jointBudget count w+f.readTicks+2)+(pinSetup.slots+17*(f.processors*f.literal)+1)+beforeTicks) :
    ∃ mt : Memory w, l.Image row (readings m) (readings mt) ∧
      ∀ z : Returns route pub mac s m, prefixCost+traceCost z.val.1 ≤
        coreTicks count f l row (tableRange l mt) (directoryFrame pub mt 0)+beforeTicks := by
  obtain ⟨mt,image,cost⟩ := coreTicks_covers_route l row pub mac s m al ordered rowsFit hf loaded initial
    f im fit teams capacity ranges (jointBudget count w+f.readTicks+2) (pinSetup.slots+17*(f.processors*f.literal)+1)
    count le_rfl le_rfl
  exact ⟨mt,image,fun z => by have hz := cost z; omega⟩

/-- Decompose the true public preparation trace into the deterministic public table work,
the four charged routing passes, and the true local input construction. -/
theorem preparation_charges {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (epochs groups args : Code) (z : Returns (prepareExpansion epochs groups args) pub mac s m) :
    ∃ p : Returns (beforeRoute epochs groups) pub mac s m,
      ∃ r : Returns route pub mac p.val.2.1 p.val.2.2,
        ∃ a : Returns args pub mac r.val.2.1 r.val.2.2,
          z.val.2 = a.val.2 ∧ traceCost z.val.1 = traceCost p.val.1+traceCost r.val.1+traceCost a.val.1 := by
  obtain ⟨u,mu,bs,other,ev,pre,tail⟩ := Runs.seq_iff.mp ((prepare_iff epochs groups args).mp z.property)
  obtain ⟨v,mv,rs,gs,rfl,route,input⟩ := Runs.seq_iff.mp tail
  refine ⟨⟨(bs,u,mu),pre⟩,⟨(rs,v,mv),route⟩,⟨(gs,z.val.2),input⟩,rfl,?_⟩
  rw [ev]
  simp only [traceCost,VPVNP.RAMBuckets.cost_append,Nat.add_assoc]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteDemandEntry

/-! # Reading the raw packed demands and the assigned cell banks at the native data-writer entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission CubeArena Packing.Directory
open DiagonalResidueRAM (word_val)

variable {w R : ℕ} {pub : Arg → Word w} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}

private theorem populated_positive (i : Fin (D.directory pp lp).length) : 0 < (D.directory pp lp)[i.val].width := by
  obtain ⟨_,_,_,h⟩ := (D.mem_directory_iff pp lp _).mp (List.getElem_mem i.isLt)
  exact h

/-- The selected raw demand's receiving cell is in the physical allocation, including
when its position resulted from splitting a field at a processor boundary. -/
theorem BankPlacement.populated_cell_lt {I : Type*} [Fintype I] {C : ℕ} {cell : I → Fin C}
    {id : I ↪ ℕ} {width : I → ℕ} (place : Packing.Directory.BankPlacement D pp lp I cell id width)
    (bound : D.DestinationBounds) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  let b : D.PopulatedBit pp lp := ⟨i,⟨0,populated_positive i⟩⟩
  let x := D.rawBit pp lp b
  let k := D.destinationKey pp lp bound x
  have col := (D.destinationKey_placement pp lp bound x).1
  change (D.row pp lp x.1).cell = (D.keyPlacement pp lp k.1).1 at col
  rw [place.entry] at col
  rw [D.populatedRow pp lp i]
  exact col ▸ (cell (place.key k.1)).isLt

/-- The word-level data writer decodes a physical pin frame without changing any of its dimensions. -/
theorem dataWriter_pins {L : Pins.Layout} {pub : Arg → ℕ} {m : ℕ → ℕ} (h : Pins.Frame L pub m) :
    (DataWriter.layout pub m).pins = L := by
  rcases L with ⟨t,T,p,l,k,w,I,H,S⟩
  simp only [DataWriter.layout,h.team,h.teams,h.processors,h.literal,h.link,h.width,h.ibase,h.hbase,h.starbase]

private theorem demand_congr (m v : ℕ → ℕ) (a : ℕ) (h : ∀ j < 7, m (a+j)=v (a+j)) :
    DataWriter.demandAt m a = DataWriter.demandAt v a := by
  unfold DataWriter.demandAt
  congr 1 <;> first | exact h 0 (by decide) | exact h 1 (by decide) | exact h 2 (by decide) |
    exact h 3 (by decide) | exact h 4 (by decide) | exact h 5 (by decide) | exact h 6 (by decide)

/-- At the actual post-group memory, reading the previously published seven-word directory
and the two-word cell assignments gives all numeric conditions of the native data writer.
The common arena sentinel and the physical packed-cell bounds cover every generated address. -/
theorem DemandInput.of_publication (ar : CubeArena.Layout) (L : Pins.Layout)
    (slotted entry : Memory w) (base : ℕ) (owner : ℕ → Fin (R+1))
    (pinFrame : Pins.Frame L (readings pub) (readings slotted))
    (pointers : readings slotted ((pub 0).val+8) = base ∧ readings slotted ((pub 0).val+12) = ar.records ∧
      readings slotted ((pub 0).val+72) = ar.hostDirectory)
    (keep : ∀ x < ar.header.header, readings entry x =
      readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)) x)
    (host : ∀ c < ar.cells, readings entry (ar.hostDirectory+c*2) = (owner c).val ∧
      readings entry (ar.hostDirectory+c*2+1) = ar.cellBank+c*ar.cellStride)
    (low : (pub 0).val+112 ≤ base) (endRaw : base+(D.directory pp lp).length*7 ≤ ar.header.header)
    (sameTeams : D.teams = L.teams) (fields : 0 < D.fields)
    (tails : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (rows : (D.directory pp lp).length ≤ ar.maxRows) (room : ar.stop < 2^w)
    (teams : 0 < L.teams) (processors : D.processors = L.processors) (literal : D.literal = L.literal)
    (input : L.processors*L.stride ≤ ar.pairBase) (substitute : L.ibase+L.count ≤ ar.pairBase)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (place : Packing.Directory.BankPlacement D pp lp I cell id width) (bound : D.DestinationBounds)
    (fitBank : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride) :
    DemandInput ar D pp lp owner pub entry ∧ (DataWriter.layout (readings pub) (readings entry)).pins=L := by
  let items := D.directory pp lp
  let d := DataWriter.layout (readings pub) (readings entry)
  let f := (pub 0).val
  let published := Packing.Directory.ISA.publish slotted f base items
  have frame (j : ℕ) (hj : j < 112) (ne : j ≠ 9) : readings entry (f+j) = readings slotted (f+j) := by
    rw [keep _ (by dsimp only [f]; omega)]
    exact congrArg Fin.val (show published (f+j) = slotted (f+j) by
      dsimp only [published]; rw [Packing.Directory.ISA.publish,Function.update_of_ne (by omega : f+j ≠ f+9),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (by dsimp only [f]; omega))])
  have fld (j : ℕ) (hj : j < 112) (ne : j ≠ 9) : frameField (readings pub) (readings entry) j =
      frameField (readings pub) (readings slotted) j := frame j hj ne
  have pins : d.pins = L := by
    apply dataWriter_pins
    constructor <;> first | exact (fld _ (by decide) (by decide)).trans pinFrame.team |
      exact (fld _ (by decide) (by decide)).trans pinFrame.teams | exact (fld _ (by decide) (by decide)).trans pinFrame.processors |
      exact (fld _ (by decide) (by decide)).trans pinFrame.literal | exact (fld _ (by decide) (by decide)).trans pinFrame.link |
      exact (fld _ (by decide) (by decide)).trans pinFrame.ibase | exact (fld _ (by decide) (by decide)).trans pinFrame.hbase |
      exact (fld _ (by decide) (by decide)).trans pinFrame.width | exact (fld _ (by decide) (by decide)).trans pinFrame.starbase
  obtain ⟨head,lab,gw,own,pair,hostDir,rec,stop⟩ := ar.writer_order
  have len : items.length < 2^w := by change base+items.length*7 ≤ _ at endRaw; omega
  have ct : d.count = items.length := by
    change readings entry (f+9) = items.length
    rw [keep _ (by dsimp only [f]; omega)]
    exact (congrArg Fin.val (Packing.Directory.ISA.publish_read slotted f base items (by dsimp only [f]; omega)).1).trans
      (word_val _ _ len)
  have src : d.input = base := (frame 8 (by decide) (by decide)).trans pointers.1
  have dst : d.output = ar.records := (frame 12 (by decide) (by decide)).trans pointers.2.1
  have ownBase : d.owners = ar.hostDirectory := (frame 72 (by decide) (by decide)).trans pointers.2.2
  have fitted (i : Fin items.length) := D.populated_words_fit_of_slabs pp lp bound fields tails
    (W:=w) (by rw [sameTeams,← pinFrame.teams]; exact (slotted _).isLt.le)
    (by rw [processors,← pinFrame.processors]; exact (slotted _).isLt.le)
    (by have := bound.fields; omega)
    (by rw [literal,← pinFrame.literal]; exact (slotted _).isLt)
    (fun k => by rw [place.entry]; have := (cell (place.key k)).isLt; omega)
    (fun k => by
      rw [place.entry,← place.width_eq k]
      have h := (DataSlabs.base_end_le cell id width (place.key k)).trans (fitBank _)
      have pos := Nat.zero_lt_of_lt (cell (place.key k)).isLt
      have scale := Nat.le_mul_of_pos_left ar.cellStride pos
      change ar.cellBank+ar.cells*ar.cellStride < _ at room
      exact h.trans (by omega)) i
  have atRow (i : Fin items.length) : DataWriter.demandAt (readings entry) (d.input+i.val*7) = items[i.val] := by
    rw [src]
    apply (demand_congr (readings entry) (readings published) _ ?_).trans
      (DataWriter.demandAt_published slotted f base items (by dsimp only [f]; omega) i (fitted i))
    intro j hj
    apply keep
    change base+items.length*7 ≤ _ at endRaw
    have := i.isLt; omega
  have ownerRead (i : Fin items.length) := host items[i.val].cell (BankPlacement.populated_cell_lt place bound i)
  have cellFit (i : Fin items.length) : items[i.val].cell < ar.cells := BankPlacement.populated_cell_lt place bound i
  change base+items.length*7 ≤ ar.header.header at endRaw
  have prefit : 0 < L.processors := processors ▸ bound.processors
  have strideFit : L.stride < 2^w :=
    ((Nat.le_mul_of_pos_left _ prefit).trans (input.trans stop)).trans_lt room
  refine ⟨⟨?_,dst,ct.symm,atRow,fun i => ?_⟩,pins⟩
  · constructor
    · omega
    · change 0 < d.pins.teams; rwa [pins]
    · change d.pins.stride < _; rwa [pins]
    · change d.output+d.count*7 < _; rw [dst,ct]; change items.length ≤ _ at rows; omega
    · constructor
      · left; rw [src,ct,dst]; omega
      · intro i hi
        let j : Fin items.length := ⟨i,ct ▸ hi⟩
        change d.owners+(DataWriter.demandAt _ _).cell*2+2 ≤ d.output ∨ _
        rw [atRow j,ownBase,dst]; left; have := cellFit j; omega
    · change ∀ i < d.count, DataWriter.RowFits w d (readings entry) i
      intro i hi
      let j : Fin items.length := ⟨i,ct ▸ hi⟩
      have hr := atRow j
      have positive := populated_positive (D:=D) (pp:=pp) (lp:=lp) j
      have limit := place.deliveredAt_lt bound ar.cellBank ar.cellStride fitBank ⟨j,⟨0,positive⟩⟩
      change ar.cellBank+items[j.val].cell*ar.cellStride+items[j.val].slot+0 < ar.stop at limit
      constructor
      · rw [src]; have := j.isLt; change i < items.length at this; omega
      · rw [hr,ownBase]; have := cellFit j; omega
      · change readings entry (d.owners+(DataWriter.demandAt _ _).cell*2+1)+(DataWriter.demandAt _ _).slot < _
        rw [hr,ownBase,(ownerRead j).2]; omega
      · rw [hr,pins]
        exact (D.source_below pp lp (List.getElem_mem j.isLt) bound.processors positive L processors literal
          ar.pairBase input substitute).trans_le (stop.trans room.le)
  · change readings entry (d.owners+_*2) = _ ∧ readings entry (d.owners+_*2+1) = _
    rw [ownBase]; exact ownerRead i

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterSharedArenaFields

/-! # Inputs of the native shared writer in the actual data writer's output RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.TeamContraction
open Transmission DiagonalResidueRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0429 (public_image_word)

/-- The scheduled team and declaration metadata survive all preceding directory
writes. The data writer publishes its real row count at frame 13 and retains the
physical record pointer at frame 12. These are precisely the shared emitter's fields. -/
theorem Layout.shared_fields (a : Layout) {w : ℕ} (pub : Arg → Word w)
    (team axis : ℕ) (owner : Fin a.header.d → ℕ) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (m₀ m₁ m₂ : Memory w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (seed : a.ScannerWords (pub 0).val team axis owner (readings pub) (readings m₀) rows)
    (cellWords : readings m₁ = cells.written (readings m₀) cells.cells)
    (pairWords : PairDirectory.Image pairs (readings m₁) pairs.count (readings m₂))
    (frameLow : (pub 0).val+112 ≤ a.header.header)
    (cellDir : cells.dest = a.hostDirectory) (pairDir : pairs.table = a.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    data.output = a.records → data.count < 2^w →
      (a.sharedRows (pub 0).val axis data.count).Fields (readings (DataWriter.publish data pub m₂)) := by
  intro data output count
  let frame := (pub 0).val
  let m := DataWriter.publish data pub m₂
  have header : a.header.header+13 ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  have vert : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := a.separated
  obtain ⟨power,owners,_⟩ := a.source_order
  have ownerDir : a.ownerBase+a.header.d = a.pairDirectory := rfl
  have high : a.header.header+13 ≤ a.pairDirectory := by omega
  have recs : a.pairDirectory ≤ a.records := by unfold Layout.records Layout.hostDirectory; omega
  have lower (j : ℕ) (hj : j < a.pairDirectory) (other : j ≠ frame+13) : readings m j = readings m₀ j :=
    public_image_word a (readings m₀) pub cells pairs data m₁ m₂ cellWords pairWords cellDir pairDir output j hj other
  have primary (i : ℕ) (hi : i < 112) (ne : i ≠ 13) : readings m (frame+i) = readings m₀ (frame+i) := by
    apply lower _ _ (by omega)
    change frame+112 ≤ _ at frameLow; omega
  have secondary (i : ℕ) (hi : i < 13) : readings m (a.header.header+i) = readings m₀ (a.header.header+i) := by
    change frame+112 ≤ _ at frameLow
    exact lower _ (by omega) (by omega)
  have base : readings m (frame+12) = a.records := by
    have eq : m (frame+12) = m₂ (frame+12) := by
      unfold m DataWriter.publish
      rw [Function.update_of_ne (show frame+12 ≠ frame+13 by omega)]
      apply Packing.Directory.ISA.putWords_outside
      apply Or.inl
      rw [output]; change frame+112 ≤ _ at frameLow; omega
    exact (congrArg Fin.val eq).trans output
  have num : readings m (frame+13) = data.count := by
    change (m (frame+13)).val = _
    dsimp only [m,DataWriter.publish,frame]
    rw [Function.update_self]; exact word_val _ _ count
  refine ⟨⟨base,num⟩,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact (primary 59 (by decide) (by decide)).trans seed.setup.d
  · exact (primary 60 (by decide) (by decide)).trans seed.setup.axes
  · exact (primary 63 (by decide) (by decide)).trans seed.setup.header
  · exact (primary 77 (by decide) (by decide)).trans seed.ownersBase
  · exact (primary 85 (by decide) (by decide)).trans seed.views
  · exact (primary 86 (by decide) (by decide)).trans seed.spacing
  · exact (secondary 1 (by decide)).trans seed.claimed
  · exact (secondary 5 (by decide)).trans seed.chosen
  · exact (secondary 6 (by decide)).trans seed.selectorCount

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteWriterReadback

/-! # True physical inputs and scheduler fields at the native writer return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA.Transmission PackedHistoryCircuit

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The secondary header and all earlier allocations are before the first emitted transmission record. -/
theorem secondary_le_records (ar : CubeArena.Layout) : ar.header.header ≤ ar.records := by
  obtain ⟨start,_,_,_,_,_,power,gap,groups,totals,owners,pairs,host⟩ := ar.group_order
  exact start.trans (power.trans ((Nat.le_add_right ..).trans (gap.trans (groups.trans (totals.trans
    (owners.trans (pairs.trans host)))))))

/-- The public writer return preserves the processor tape, substituted input, and seven transfer
parameters. Its final count comes from the shared appender, while the five scheduler pointers
come from the pinned ordinary boot frame. -/
theorem WriterHistory.routeSources (H : WriterHistory n bits pub mac r m es t mt) (ar : CubeArena.Layout)
    (frame axis num : ℕ) (ok : DataReady pub H.dataInput) (base : (pub 0).val = frame)
    (output : (DataWriter.layout (readings pub) (readings H.dataInput)).output = ar.records)
    (emit : (ar.sharedRows frame axis num).Emitted (readings H.sharedInput) (readings mt))
    (low : frame+112 ≤ ar.header.header) (prior : ∀ x < ar.header.header, H.dataInput x = m x)
    (pins : Pins.Layout) (f : BroadcastFrame) (F : Pins.ProcessorFields pins) (guess : ℕ → Bool)
    (teams : f.teams = ar.teams) (inputRoom : F.header.length ≤ frame)
    (pinRoom : frame+13 < pins.ibase ∧ pins.ibase+pins.count ≤ ar.header.header)
    (sources : ProfileRouteInputs F f pub guess m)
    (pointers : TablePointers (ar.table frame (num+ar.header.d.choose 2)) (readings m)) :
    (ar.table frame (num+ar.header.d.choose 2)).frameFields (readings mt) ∧ ProfileRouteInputs F f pub guess mt := by
  let g := ar.sharedRows frame axis num
  let tab := ar.table frame (num+ar.header.d.choose 2)
  have image := H.dataImage ok
  rw [image] at emit
  have keep (x : ℕ) (hx : x < ar.header.header) (field : x ≠ frame+13) : mt x = m x := by
    have h₁ := CubeArena.emitted_before_records _ pub H.dataInput emit base.symm output.symm x
      (output.symm ▸ hx.trans_le (secondary_le_records ar)) (base.symm ▸ field)
    exact (Fin.ext h₁).trans (prior x hx)
  have fixed (k : ℕ) (hk : k < 112) (hne : k ≠ 13) : mt (frame+k) = m (frame+k) :=
    keep _ ((Nat.add_lt_add_left hk _).trans_le low) (by omega)
  have final := sources.congr (fun x hx => keep x (by omega) (by omega))
    (fun j hj => keep _ (by omega) (by omega)) (fun j hj => by rw [base]; apply fixed <;> simp at hj <;> omega)
  have ptr := pointers.transfer (fun j hj => by
    change readings mt (frame+j) = readings m (frame+j)
    apply congrArg Fin.val
    apply fixed <;> simp at hj <;> omega)
  have teamAt : readings mt (frame+1) = ar.teams := base ▸ final.broadcast.2.1.trans teams
  have countAt : readings mt (frame+13) = num+ar.header.d.choose 2 := emit.count
  exact ⟨⟨teamAt,ptr.records,countAt,ptr.widths,ptr.offsets,ptr.used,ptr.ordinals⟩,final⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
