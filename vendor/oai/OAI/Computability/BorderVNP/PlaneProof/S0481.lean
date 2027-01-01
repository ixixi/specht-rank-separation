module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0468
public import OAI.Computability.BorderVNP.PlaneProof.S0472
public import OAI.Computability.BorderVNP.PlaneProof.S0474
public import OAI.Computability.BorderVNP.PlaneProof.S0453B
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0444
public import OAI.Computability.BorderVNP.PlaneProof.S0235
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0447
public import OAI.Computability.BorderVNP.PlaneProof.S0429B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveExteriorHeader

/-! # Reindexing all positive physical exteriors by their exact received fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
variable (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
variable (hw : 0<w) (size : ∀ i, (args i).header = L.header) (base : Fin (R+1) → ℕ)
variable (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
variable (width : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally)
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

include fixed hw size base fit width

/-- The positive physical predicate tests exactly one common positive bit string
of the complete specified width. It has no dependency on subsequent run weights. -/
theorem positiveExterior_iff_fields (ext : Exterior R r link → Bool) :
    ProcessorSlots.PositiveExterior G args pin w ext ↔ ∃! p : Fields, ∀ b, observed L ext b = p.bits := by
  constructor
  · intro good
    obtain ⟨common,tag,_⟩ := observed_positive G args pin ext L hw size base fit (fun u => (good u).2) (good 0).1 fixed
    obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse (observed L ext fixed) ((observed_length ..).trans width) tag
    exact ⟨p,fun b => (congrArg List.ofFn (common b)).trans parse.symm,fun q h => unique q (h fixed).symm⟩
  · rintro ⟨p,common,_⟩ u
    let f := G.transferFrame u (args u).header (args u).dst
    let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
    obtain ⟨ne,lt⟩ := f.partner_spec L.three
    let partner : Fin (R+1) := ⟨f.partner,lt⟩
    have diff : u ≠ partner := fun eq => ne (congrArg Fin.val eq.symm)
    have read (v : Fin (R+1)) (different : u ≠ v) (i : Fin L.header) :
        readings (modeMemory (w:=w) G args pin ext u) (f.addr v i) =
          ((L.exteriorEquiv ext).broadcast (blockOf u v different) i).toNat :=
      G.read_message_header L u v different pin ext _ _ _ (processorMemory F w) (F.containsInput_initial w) hw i
    have room := (fit u).branch.trans_eq (size u)
    let block := blockOf u partner diff
    have start := congrArg List.head? (common block)
    change (List.ofFn ((L.exteriorEquiv ext).broadcast block)).head? = some true at start
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn,Option.some.injEq] at start
    refine ⟨?_,?_⟩
    · have tag := read partner diff ⟨0,room⟩
      change modeTag (w:=w) G args pin ext u = ((L.exteriorEquiv ext).broadcast block ⟨0,room⟩).toNat at tag
      rw [start] at tag
      exact tag.trans_ne (by decide)
    · intro v hv different j hj
      let v' : Fin (R+1) := ⟨v,hv⟩
      have vu : u ≠ v' := fun eq => different (congrArg Fin.val eq.symm)
      let i : Fin L.header := ⟨j,hj.trans_eq (size u)⟩
      have all : (L.exteriorEquiv ext).broadcast (blockOf u v' vu) = (L.exteriorEquiv ext).broadcast block :=
        List.ofFn_inj.mp ((common _).trans (common block).symm)
      exact (read v' vu i).trans ((congrArg Bool.toNat (congrFun all i)).trans (read partner diff i).symm)

/-- Every genuine positive exterior occurs once, indexed by its parsed fields
and its assignment to the remaining physical positions. -/
noncomputable def positiveExteriorFieldsEquiv :
    {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext} ≃
      (Σ p : Fields, HeaderExterior L p.bits) := by
  let domain := {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext}
  let back (z : Σ p : Fields, HeaderExterior L p.bits) : domain :=
    ⟨z.2.val,(positiveExterior_iff_fields G args pin L fixed hw size base fit width z.2.val).mpr
      ⟨z.1,z.2.property,fun q h => PositiveFields.bits_injective ((h fixed).symm.trans (z.2.property fixed))⟩⟩
  refine (Equiv.ofBijective back ⟨?_,?_⟩).symm
  · rintro ⟨a,x⟩ ⟨b,y⟩ same
    have actual : x.val = y.val := congrArg Subtype.val same
    have equal : a=b := PositiveFields.bits_injective ((x.property fixed).symm.trans
      ((congrArg (fun ext => observed L ext fixed) actual).trans (y.property fixed)))
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext actual)
  · intro x
    obtain ⟨p,common,_⟩ := (positiveExterior_iff_fields G args pin L fixed hw size base fit width x.val).mp x.property
    exact ⟨⟨p,⟨x.val,common⟩⟩,rfl⟩

/-- Forgetting the parsed fields preserves the original value of every physical wire. -/
theorem positiveExteriorFieldsEquiv_symm_val (z : Σ p : Fields, HeaderExterior L p.bits) :
    ((positiveExteriorFieldsEquiv G args pin L fixed hw size base fit width).symm z).val = z.2.val := rfl

/-- Reindex the actual accepted exterior and all its original dependent team
and private-cell witnesses by their parsed fields. Zero-valued continuations
stay in precisely the same acceptance fiber. -/
noncomputable def acceptedExteriorFieldsEquiv {box lanes selectors symbols : ℕ}
    {id : Cube.TableEntry axes box lanes selectors symbols → ℕ} {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO}
    (S : {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (joined : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a) :
    let E := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit width
    AcceptedExterior S joined ≃ Σ p : Fields, (x : HeaderExterior L p.bits) ×
      {a : PositiveAssignment (S (E.symm ⟨p,x⟩)) (joined (E.symm ⟨p,x⟩)) //
        positivePass (S (E.symm ⟨p,x⟩)) (joined (E.symm ⟨p,x⟩)) a} := by
  intro E
  let path (u : Σ p : Fields, HeaderExterior L p.bits) :=
    {a : PositiveAssignment (S (E.symm u)) (joined (E.symm u)) // positivePass (S (E.symm u)) (joined (E.symm u)) a}
  exact (Equiv.sigmaCongrLeft' E).trans (Equiv.sigmaAssoc fun p x => path ⟨p,x⟩)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeProfileReject

/-! # Rejection of every positive signed path on an invalid encoded profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator PackedHistoryCircuit BorderVNP.Cube BorderVNP.Cube.Tally

/-- On a completed positive header, failure of the actual geometry profile forces the
positive native value to vanish for every time and burst cutoff. This covers exterior
assignments for which there is no authenticated source layout to charge. -/
theorem positiveMasked_zero_of_profile_empty {dim box lanes selectors symbols R r t d link inner n w : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (G : Wiring R r t d link inner n Edge)
    (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (u : Fin (R+1)) (ticks burst clock : ℕ) (trace : List (TeamRAM.Event w)) (z : Bank w) (saved : Memory w) :
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    let initial := processorMemory F w
    Runs (pub u) mac JointHeader.bootHeader (reg u) initial trace z saved →
    f.Stable (readings z) → (saved f.dst).val ≠ 0 →
    ¬ Nonempty (Returns (withStartup pinGeometry) (pub u) mac (reg u) initial) →
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u = 0 := by
  intro ad F f initial boot stable positive empty
  by_cases zero : modeTag (w := w) G args pin ext u = 0
  · exact ite_eq_left zero
  rw [positiveMaskedNativeValue,ite_eq_right zero]
  let machine := processorMachine (signedProgram id) (pub u) mac (reg u) F
  have impossible : IsEmpty (NativePath machine ticks burst clock) := by
    constructor
    intro p
    obtain ⟨⟨v,mv,run⟩,_⟩ := (signedProgram_execute_iff id).mp p.property.1
    obtain ⟨history,_,_,_⟩ := (evaluation_geometry_iff f PrivatePlacement.program
      (scheduleGroups dim (selectorWidth dim selectors lanes))
      (signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)) signedOccurrences boot stable positive).mp run
    exact empty ⟨history⟩
  change nativeValue machine ticks burst clock = 0
  simp [nativeValue]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativePublishedWindow

/-! # The real geometric profile and demand-directory clock before routing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP VPVNP.BurstRAM Crossing GeometryFrameEncoding GeometryAdvice Packing
open BorderVNP.Cube CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0079 (seq_assoc)

variable {w u o b : ℕ}

set_option maxRecDepth 4000 in
/-- A returning reconstruction has the charged true geometry result, including the
memory frame, even when its interpreter contains dormant free-input instructions. -/
theorem geometry_return_cost (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (input : PhysicalInput pub m f a L P l base start src t x)
    (r : Returns reconstruct pub mac s m) :
    GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true ∧
      traceCost r.val.1 ≤ GeometryAdviceRate.ticks t.size u o b w ∧
      GeometryOutput.Result (a.image f.stride m (a.words*w)) r.val.2.2 l base start t x := by
  have ok : GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true := by
    by_contra failed
    exact reconstruct_invalid pub mac s m f a L P l base start src t x fit space layout input
      (Bool.eq_false_iff.mpr failed) r.property
  obtain ⟨es,z,mz,run,charge,empty,result⟩ := reconstruct_runs pub mac s m f a L P l base start src t x
    fit space layout input ok
  obtain ⟨events,_,memory⟩ := DiagonalResidueRAM.unique_returns (c := reconstruct) (by decide)
    run r.property (tail := r.val.1.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [empty])
  rw [←events,←memory]
  refine ⟨ok,?_,result⟩
  simpa only [GeometryAdvice.cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
    GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using charge

private theorem before_iff (dim bits : ℕ) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz} :
    Runs pub mac (beforeRoute epochPlacement (scheduleGroups dim bits)) s m es z mz ↔
      Runs pub mac (.seq reconstruct (.seq (.seq PrivatePlacement.program Directory.ISA.program)
        (scheduleGroups dim bits))) s m es z mz := by
  change Runs pub mac (.seq (.seq reconstruct PrivatePlacement.program) (.seq _ _)) s m es z mz ↔ _
  rw [←seq_assoc]
  simp only [Runs.seq_iff (a := reconstruct),seq_assoc]
  rfl

variable {D sites wires ports cells axes k digit : ℕ} {Port : Type*} [Fintype Port] {width : Port → ℕ}
variable {σ : Type*} [Fintype σ]

/-- Starting from the true profile circuit and the real network placements, every completed
before-route pass has the charged public clock. The third stage reads the directory produced
by the first two in the same memory, with the actual published seven-word rows. -/
theorem published_before_cost (dir : Directory.Layout) (N : Network D Port width) (cell : N.Site → Fin cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin wires)
    (portID : Port ↪ Fin ports) (F : Fields sites wires ports cells axes k digit σ) {bits : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F bits) (code : ∀ c, (F.cells c).val = c.val)
    (wordFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^digit)
    (original : Fin dir.entries → N.Site) (live : Fin (dir.teams*dir.sites) → Port)
    (origin base gap extent : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (g : GeometryOutput.Layout) (work start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (placed : GeometryOutput.Placement pub g work start a.dense src t)
    (input : PhysicalInput pub m f a L P g work start src t x)
    (bounds : dir.DestinationBounds) (teams : 0 < dir.teams) (fields : 0 < dir.fields)
    (siteCount : dir.processors ≤ dir.sites) (originals : dir.entries ≤ dir.teams*dir.sites)
    (capacity : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent)
    (before : (pub 0).val+92 < base) (reserve : base+7*dir.candidates ≤ origin)
    (room : let v := bases origin wires cells dir.entries
      Directory.ISA.wordBound (Directory.ISA.placementBound dir v.privatePairs v.livePairs extent) < 2^w)
    (emission : ∀ gm, GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x →
      Image F (siteID ∘ original) (portID ∘ live) bits origin (readings gm) ∧
      Header (pub 0).val origin wires cells dir.entries (readings gm) ∧
      Directory.ISA.frameLayout (readings pub) (readings gm) = dir ∧
      frameField (readings pub) (readings gm) 8 = base ∧
      readings gm (readings gm ((pub 0).val+92)+8) = gap ∧ readings gm ((pub 0).val+92)+8 < 2^w)
    (z dim selectorBits : ℕ) (p : ScheduleClock.Placements)
    (group : ∀ gm mid v,
      GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x →
      (privateLayout (pub 0).val origin wires cells dir.entries dir.description gap).Image
        (readings gm) dir.entries (readings mid) →
      let d := bases origin wires cells dir.entries
      let result := Directory.ISA.publish mid (pub 0).val base
        (dir.directory (Directory.ISA.placement (readings mid) d.privatePairs) (Directory.ISA.placement (readings mid) d.livePairs))
      ScheduleClock.AtEntries pub mac (ScheduleClock.passes pub mac z dim selectorBits result p) v result)
    (r : Returns (beforeRoute epochPlacement (scheduleGroups dim selectorBits)) pub mac s m) :
    ∃ gm mid : Memory w, GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x ∧
      (privateLayout (pub 0).val origin wires cells dir.entries dir.description gap).Image
        (readings gm) dir.entries (readings mid) ∧
      let d := bases origin wires cells dir.entries
      let result := Directory.ISA.publish mid (pub 0).val base
        (dir.directory (Directory.ISA.placement (readings mid) d.privatePairs) (Directory.ISA.placement (readings mid) d.livePairs))
      let labels := LabelIndex.layout (pub 0).val (readings result)
      traceCost r.val.1 ≤ GeometryAdviceRate.ticks t.size u o b w +
        ScheduleClock.beforeDirectory dir.teams dir.sites dir.entries +
        ScheduleClock.descriptorTicks labels (readings result) z p.header.a p.groups p.teams +
        ScheduleClock.declarationTicks (p.header.decoder p.broadcast) dim selectorBits := by
  obtain ⟨v,gm,gs,rest,events,geometry,tail⟩ := Runs.seq_iff.mp ((before_iff dim selectorBits).mp r.property)
  obtain ⟨t₀,dm,ds,ss,rfl,directory,schedule⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,cg,result⟩ := geometry_return_cost pub mac s m f a L P g work start src t x fit space placed input ⟨(gs,v,gm),geometry⟩
  obtain ⟨img,hdr,shape,dest,readGap,controlRoom⟩ := emission gm result
  obtain ⟨es,fs,z₀,t₁,mid,_,pref,_,run,ct,_⟩ := img.publish_directory dir N cell aux siteID edgeID portID F
    net code wordFit original live origin base gap extent pub mac v gm hdr shape dest readGap controlRoom
    before reserve bounds teams fields siteCount originals capacity room
  obtain ⟨events',bank',mem'⟩ := directory.unique_of_deterministic (by decide) run
  subst dm
  have sched := ScheduleClock.scheduleGroups_traceCost pub mac z dim selectorBits p (group gm mid t₀ result pref) schedule
  refine ⟨gm,mid,result,pref,?_⟩
  rw [events,events']
  change traceCost gs ≤ _ at cg
  have scan : traceCost (es++fs) ≤ ScheduleClock.beforeDirectory dir.teams dir.sites dir.entries := by
    simpa only [PackedHistoryCircuit.deliveryScanTicks,ScheduleClock.beforeDirectory,Nat.add_assoc] using ct
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at cg scan sched ⊢
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRoutePinnedEntry

/-! # Complete execution through the physical demand-compiler entry from the pinned cube header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader

/-- Charge for the two native directories between group assignment and the compiler for data demands. -/
def directoryTicks (a : CubeArena.Layout) (frame : ℕ) :=
  (CellBanks.setup.slots+a.cells*15+1)+(30+(a.pairWriter frame).count*(24+27*(a.n+1)))

/-- The actual header controls all nine public stages. Their success criterion includes
the binary declaration range, the first minimizing coordinate and the genuine team capacities.
Every successful return contains the physical owner words and retains the raw source directory. -/
theorem beforeWriters_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) decl.1
    let axis := Fin.ofNat (a.n+1) index
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings m)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw m → a.header = physical → frame+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 2 ≤ a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → LabelPrefixFits frame w (readings m) →
      readings m (frame+11) = a.cells → f.teams = R+1 → a.teams = R+1 → (old 0).val = X →
      1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings m (frame+92)=controls ∧ readings m (controls+9)=a.cellBank ∧ readings m (controls+10)=a.cellStride →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x = readings m x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner R (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        (declarationInRange decl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) s m ticks
          (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
          (fun z => NativeEntry a frame controls axis R input (readings m) z.mem ∧
            DirectorySources a frame controls axis (fun mem => a.ScannerWords frame f.team index groupNo (readings pub) mem rows) w z.mem) := by
  intro frame raw physical ext index axis wl tl labelTicks ticks pins shape primary extent two blocks bank room fit cells teams reserved budget million scaled ctl controlWords
  have alpha : 0 < a.header.d := by omega
  obtain ⟨tr,mid,selected,run,cost,atLabel,kept,first⟩ := groupPrefix_of_arena pub f a old fresh gates outputs width off ell mac s m G claims pad decl R X
    pins shape primary extent alpha blocks bank room fit cells teams reserved budget million scaled
  refine ⟨tr,mid,selected,run,cost,kept,?_⟩
  intro input groupNo rows mass
  have group := first mass
  by_cases valid : declarationInRange decl
  · have high : a.header.header ≤ a.publicBase := header_le_publicBase a
    have cellCount := (kept (frame+11) (by omega)).trans cells
    have checked := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac mid selected G claims pad decl R X
      atLabel shape primary extent cellCount teams reserved budget alpha blocks bank room million scaled valid (mass valid)
    have idx : axis.val = index := Nat.mod_eq_of_lt valid.1
    have cf : GroupWeights.CheckedFrame (weightLayout a frame axis.val) tl input w X := by
      rw [idx]; exact checked
    apply beforeWriters_test a controls axis input _ cf _ (DirectoryPointers.of_boot a old fresh G.length gates outputs width off ell controls pins controlWords room)
      two bank primary ctl room
    exact group.mono le_rfl Iff.rfl (fun _ z => ⟨by rw [idx]; exact z.1,z.2⟩)
  · refine ⟨fun h => (valid h.1).elim,?_⟩
    intro es t mt path
    let core := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
      install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
    change Runs pub mac (.block (core++[CellBanks.install,PairDirectory.directory])) s m es t mt at path
    obtain ⟨_,_,_,_,_,early,_⟩ := Runs.seq_iff.mp ((Runs.block_append_iff (by simp [core]) (by simp)).mp path)
    exact (valid (group.sound early).1.1).elim

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPhysicalDeclaration

/-! # Actual native team histories give the distributed declaration checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Raw declaration scans constructed from the successful shared writers, their
real received RAM, and the consecutive installer and owned-group returns on every
team. The only initial table is the decoded *advertised* declaration. -/
theorem SharedWriters.physical_scans (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) (copies : 1 ≤ ar.K)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0))
    (table : ∀ u, f.table = ar.table (readings (H u).pub 0) count)
    (atFrame : ∀ u, g.frame = readings (H u).pub 0)
    (words : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val) (readings (H u).pub) (src u) decl.2) :
    let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    (∀ u, CubeConstants.Fits layout w (readings (H u).pub 0) idBase id) →
    (∀ u, CubeConstants.Fields layout (readings (H u).pub 0) idBase (readings (H u).history.val.2.2)) →
    (∀ u, ∃ es out mem fs t mt, Runs (H u).pub (H u).macros (CubeConstants.install id)
      (H u).history.val.2.1 (H u).history.val.2.2 es out mem ∧
      Runs (H u).pub (H u).macros (ownedGroups ar.n ar.b ar.h ar.K ar.s) out mem fs t mt) →
    Nonempty (RawScans group (fun u => (H u).pub) (fun u => (H u).macros) decl
      (fun p => (f.receivedRows g group p).take (rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1
        (Sym2.mk p.val.1 p.val.2))) ar.header.blocks ar.b ar.h ar.K ar.s) := by
  intro layout idBase fits fields stages
  choose es out mem fs t mt install scan using stages
  have initial (u : Fin (R+1)) := writer.scannerWords_after_install ar (readings (H u).pub 0) count decl.1.val u
    (fun x => (group x).val) decl.2 template id (table u) (atFrame u) (room u).primary (room u).axes (words u)
    (fits u) (fields u) (install u)
  have inputs (u : Fin (R+1)) := ar.rawInputs_of_words (readings (H u).pub 0) u.val decl copies
    (fun x => (group x).val) (H u).pub (mem u) (room u).axes (room u).alphabet (room u).payload
    (room u).positive (room u).primary (room u).stopFit (room u).fixedFit (room u).capFit (initial u)
  exact RawScans.of_physical inputs (fun u => writer.raw_arena_prefixes symbols u (mem u)
    (writer.raw_arena_views symbols u template id banks spacing (fits u) (fields u) (install u)))
    (fun u => ⟨out u,fs u,t u,mt u,scan u⟩)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews

/-! # The full unvalidated shared words at the owned-team replay entry

The returned transmission gives the same raw list in both directed buffers
of a strict symbol row. The table installer writes only after those buffers.
Consequently the input to each team's traversal contains its literal received
word, before any selector check, declaration validation, or private replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- At the actual handoff from installation to the owned-group loop, both the
scalar scanner metadata and all unvalidated row words are resident together.
The single installer trace supplies both conclusions on the same memory. -/
theorem SharedWriters.replayInputs_after_install (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (u : Fin (R+1)) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride)
    (room : ar.ReplayRoom w (readings (H u).pub 0)) (table : f.table = ar.table (readings (H u).pub 0) count)
    (pFrame : g.frame = readings (H u).pub 0)
    (source : ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2) :
    let hist := H u
    let frame := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
      ar.ScannerWords (readings hist.pub 0) u.val decl.1.val (fun x => (group x).val)
        (readings hist.pub) (readings mem) decl.2 ∧
      ar.RawViews (readings hist.pub 0) u.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem := by
  intro hist frame idBase fit fields es out mem install
  exact ⟨writer.scannerWords_after_install ar (readings hist.pub 0) count decl.1.val u _ decl.2 template id
      table pFrame room.primary room.axes source fit fields install,
    writer.raw_arena_views symbols u template id banks spacing fit fields install⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
