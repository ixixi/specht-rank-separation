module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0501
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0468
public import OAI.Computability.BorderVNP.PlaneProof.S0500
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0500B
public import OAI.Computability.BorderVNP.PlaneProof.S0501B
public import OAI.Computability.BorderVNP.PlaneProof.S0495B
public import OAI.Computability.BorderVNP.PlaneProof.S0491
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0428

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeRouteAllDeclarations

/-! # The real public schedule on every binary candidate declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w : ℕ}
variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

/-- The native eleven-pass schedule succeeds exactly when the raw range, least coordinate and
physical load guards hold. All histogram words fit prior to the guards from the concrete geometry
and literal source room, including at incorrect row declarations. -/
theorem SlottedWriter.raw_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      0 < D.processors → 0 < D.block → D.fields ≤ 2 →
      1000000*(a.stop+3*D.teams*(D.processors*D.literal))+2*a.stop < 2^w →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass
          (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit
    dirFit cellNum teams reserved budget million scaled control pointers processors block fields rawRoom rows
  obtain ⟨tr,mid,selected,run,cost,keep,finish⟩ := P.pinned_schedule_with_sources f old fresh gates outputs
    width off ell controls mac reg G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum
    teams reserved budget million scaled control pointers rows
  have mass := P.raw_histogram_room f old fresh gates outputs width off ell mac reg G claims pad rawDecl boot shape
    low copied (by omega) blocks bank fit dirFit cellNum processors block fields rawRoom run
  exact ⟨tr,mid,selected,run,cost,keep,finish mass⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepInputCut

/-! # The ownership and report cuts inside the genuine signed cell-input builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0468 (simultaneous)

variable {n b h K symbols w : ℕ} (id : TableEntry n b h K symbols → ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}

/-- The constant installer takes no choices. Its fitted real return fixes the
owned scanner's initial state for all possible subsequent local continuations. -/
noncomputable def inputCut (c : Returns (CubeConstants.install id) pub mac s m) :
    Returns (signedInputs id (TeamRows.ownedGroups n b h K symbols)) pub mac s m ≃
      (Σ o : Returns (TeamRows.ownedGroups n b h K symbols) pub mac c.val.2.1 c.val.2.2,
        LocalTail pub mac o.val.2.1 o.val.2.2) := by
  let next (x : Returns (CubeConstants.install id) pub mac s m) :=
    Σ o : Returns (TeamRows.ownedGroups n b h K symbols) pub mac x.val.2.1 x.val.2.2,
      LocalTail pub mac o.val.2.1 o.val.2.2
  have empty : c.val.1.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun e he =>
    (c.property.unsigned_events (CubeConstants.install_unsigned id).1 e he).1
  have once : next c ≃ (Σ x, next x) := Equiv.ofBijective (Sigma.mk c) ⟨
    fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2,
    fun ⟨x,y⟩ => by
      obtain rfl := return_eq_of_empty pub mac ((CubeConstants.install id).nativeOnly_of_unsigned
        (CubeConstants.install_unsigned id).1) c x empty
      exact ⟨y,rfl⟩⟩
  exact (inputVisitsEquiv id pub mac _ s m).symm.trans once.symm

variable {U : Type*} (pubs : U → Arg → Word w) (macs : U → TeamOpcode.Macros w 8)
    (regs : U → Bank w) (memory : U → Memory w)

/-- The joint cell-input builder is indexed by its true all-team owned-group
histories. The local tails start at each original resulting memory. -/
noncomputable def jointInputCut
    (c : ∀ u, Returns (CubeConstants.install id) (pubs u) (macs u) (regs u) (memory u)) :
    ((u : U) → Returns (signedInputs id (TeamRows.ownedGroups n b h K symbols)) (pubs u) (macs u) (regs u) (memory u)) ≃
      (Σ z : (u : U) → Returns (TeamRows.ownedGroups n b h K symbols) (pubs u) (macs u) (c u).val.2.1 (c u).val.2.2,
        (u : U) → LocalTail (pubs u) (macs u) (z u).val.2.1 (z u).val.2.2) :=
  (Equiv.piCongrRight fun u => inputCut id (pubs u) (macs u) (c u)).trans simultaneous

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenPacketNumerals

/-! # Numerical operands of the selected signed cell-packet emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch TeamScales Packing DeckGrid Packing.Inherited FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open EnrichedOuter ExternalSew CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords
open CellPacketGeometry.SiteWords CellSparse.Packet GeometryAdvice TerminalCells
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}

/-- The printed scalar widths of the signed packet on a chosen length. Here
`header` is the bit width used by the original opaque factor descriptors. -/
structure FrozenPacketNumerals (e : PaidIdentity K D m) (number : e.Entry → ℕ)
    (gadgets header word scalar mass : ℕ) : Prop where
  operands : scalar < 2^word
  counts : 15*mass+gadgets*word ≤ 2^word
  tags : ProgramSchemas.signedTagCapacity (e:=e) < 2^word
  paid : BoxRoster.paidWordLimit e < 2^word
  three : 3 < 2^word
  scalarIDs : ∀ t, number t < 2^word
  gadgetCount : gadgets < 2^word
  headerWidth : header < 2^word

variable {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- All scalar, record-operand and report-count budgets hold simultaneously
for the actual schedule, before choosing a candidate, frozen history or team.
The same assertion applies at every extension of the short history width. -/
theorem JointSchedule.eventually_frozen_packet_numerals (b : JointSchedule s E deg Q A B j)
    (headerFactor gadgets : ℕ) (number : e.Entry → ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let length := S.publicProgramFactor^(epochs s.τ n)*initialMass (D:=D) n r d (TeamScales.width n s.α) headerFactor
      let birth := max 2 (max (TeamScales.width n s.α) (seedBoxCapacity n r (Fintype.card (Cube D)) d
        (Fintype.card (Direction (Fintype.card (Cube D))))))
      let coefficient := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      let scalar := max (15*length) (boundary S (d+1) (epochs s.τ n)).sites +
        max (max birth (coefficient*(length+1))) (max 1 (15*length))+1
      ∀ w ≥ 60*logWidth r n, FrozenPacketNumerals e number gadgets (headerFactor*logWidth r n) w scalar length := by
  filter_upwards [b.eventually_frozen_operand_room headerFactor number,
    b.eventually_signed_count_room headerFactor gadgets,
    eventually_ge_atTop (1+headerFactor+gadgets+ProgramSchemas.signedTagCapacity (e:=e))] with n fields counts hn
  intro r d length birth coefficient scalar w ext
  have hr : 1 ≤ r := stretch_one ..
  have nbits : n < 2^(logWidth r n) := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  have hc : 2^(logWidth r n) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have kfit : headerFactor < 2^(logWidth r n) := by omega
  have header : headerFactor*logWidth r n < 2^w := by
    have hh : headerFactor*logWidth r n < 2^(logWidth r n)*2^(logWidth r n) :=
      Nat.mul_lt_mul_of_lt_of_le kfit Nat.lt_two_pow_self.le (Nat.two_pow_pos _)
    exact hh.trans_le (by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨operand,paid,three,ids⟩ := fields w ext
  exact ⟨operand,counts w ext,by omega,paid,three,ids,by omega,header⟩

variable {start T cells live short native H E₁ A₁ hooks : ℕ}
    {seed : Format} {dir : Directory.Layout} {count : dir.entries=(fan S)^T*dir.sites}
    {number : e.Entry → ℕ} {scalar mass head : ℕ}

set_option maxRecDepth 5000 in
/-- The operands of the public ordered source, including the spare cell and
all printed paid lookup tables. The two address bounds use the actual
allocation of the complete frame containing the final bundle sort banks. -/
theorem SignedPacketInputBounds.emitter_words
    (input : SignedPacketInputBounds S start T cells live short native H E₁ A₁ hooks seed dir count number)
    (numbers : FrozenPacketNumerals e number hooks head native scalar mass)
    (pos : 0 < (boundaryShape S start T).sites) (fragments cables : ℕ)
    (fragmentCount : fragments=2*(boundaryShape S start T).edges+6*live)
    (cableCount : cables=(boundaryShape S start T).edges+4*live) :
    let boxes := scheduledBoxes dir count number pos
    let source := (ProgramSchemas.epoch S start short seed T).schema.append (Sewn.schema fragments short)
    let lastTape := FinalTies.tieSchema cables live native
    let cap := ProgramSchemas.signedTagCapacity (e:=e)
    let report := FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let priv := FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    ∀ (sh : ∀ j, (source.tags j).length≤cap) (th : ∀ j, (lastTape.tags j).length≤cap),
      let tpl := template source lastTape boxes sh th priv report
      tpl.recordDepth ≤ native ∧ (∑ i, (boxes i).length)<2^native ∧
        source.rows.length+lastTape.rows.length<2^native ∧ cap<2^native ∧ 3<2^native ∧
        (∀ i v, v∈boxWords (boxes i) → v<2^native) ∧
        (∀ c, (report c).length < 2^native) ∧ (∀ c r, r ∈ report c → r.length<2^native) ∧
        ∀ fresh reserve gates depth,
          let ordinary := signedGridOutputCount cables cells dir.entries live 37
            (Total tpl.publicDepth tpl.chunkDepth)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest fresh reserve gates outputs native
          let start := Retained.packetBase dest cables cells dir.entries live 37
          Allocation.stop fresh reserve gates outputs native native < 2^native →
            start+2^tpl.publicDepth < 2^native ∧ 2^tpl.chunkDepth ≤ 2^native ∧ head < 2^native := by
  subst fragments cables
  let shape := boundaryShape S start T
  intro boxes source lastTape cap report priv sh th tpl
  obtain ⟨_,_,_,_,sh₀,th₀,small,_,length,_,_,records,_,_⟩ := input pos
  have rows : source.rows.length+lastTape.rows.length<2^native := by
    simp only [roster,List.length_append,List.length_map,List.length_finRange,List.length_cons,List.length_nil] at length
    change shape.sites+1+source.rows.length+lastTape.rows.length < 2^native at length
    omega
  have tags : tpl.recordDepth ≤ native := records
  have reportFit := FinalReports.Spare.packet_lengths (C:=cells) (E:=Fin dir.entries) numbers.gadgetCount
    (Nat.lt_two_pow_self (n:=native))
  refine ⟨tags, (scheduledBoxes_count dir count number pos).trans_lt small,
    rows,numbers.tags,numbers.three,scheduledBoxes_literal_words dir count number pos numbers.paid numbers.three numbers.scalarIDs,
    reportFit.1,reportFit.2,?_⟩
  intro fresh reserve gates depth ordinary outputs dest start stopped
  have address := Retained.signed_bundle_bank_room fresh reserve gates (shape.edges+4*live) cells dir.entries live
    tpl.publicDepth tpl.chunkDepth depth native native stopped
  exact ⟨address.2.2.2.2.2.2.1,address.2.2.2.2.2.2.2.1,numbers.headerWidth⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointSparseWindow

/-! # Clock and sparse arguments at jointly reachable private-call boundaries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine BorderVNP.Cube ScheduleClock
open TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube.Tally
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)

local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines
local notation "A" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)

/-- The complete joint input before the private calls. The independent report choices
need not agree with the subtotals that will be checked later. -/
abbrev JointPrefix := (u : Fin (R+1)) → (U u).Prefix id

/-- Replay exactly the true seven stages on the original physical pin spelling. -/
noncomputable abbrev visits {u} (localRun : (U u).Prefix id) :=
  let pin := (U u).pins localRun.1
  (SignedPrep.visitsEquiv id (U u).pub mac(u) pin.val.2.1 pin.val.2.2).symm localRun.2

/-- The actual post-route argument run, retaining constant installation, owner guesses,
reports and the task publisher, at its original memory and event stream. -/
noncomputable abbrev afterRoute {u} (p : (U u).Prefix id) :=
  let v := visits id U p
  SignedPrep.inputVisitsEquiv id (U u).pub mac(u) (TeamRows.ownedGroups dim box lanes selectors symbols)
    v.routing.val.2.1 v.routing.val.2.2 ⟨v.constants,v.owned,v.controls,v.reports,v.arguments⟩

private theorem prep_ticks {u} (p : (U u).Prefix id) :
    traceCost p.2.val.1 = traceCost (visits id U p).profile.val.1 + traceCost (visits id U p).routing.val.1 +
      traceCost (afterRoute id U p).val.1 := by
  let v := visits id U p
  have h := SignedPrep.cost id (U u).pub mac(u) v
  change traceCost ((SignedPrep.visitsEquiv id (U u).pub mac(u) _ _)
    ((SignedPrep.visitsEquiv id (U u).pub mac(u) _ _).symm p.2)).val.1 = _ at h
  rw [Equiv.apply_symm_apply] at h
  refine h.trans ?_
  simp only [v,afterRoute,SignedPrep.inputVisitsEquiv_val,Transmission.cost_append,Nat.add_assoc]

private theorem prep_after {u} (p : (U u).Prefix id) : p.2.val.2 = (afterRoute id U p).val.2 := by
  have states := SignedPrep.visitsEquiv_outState id (U u).pub mac(u) (visits id U p)
  simpa only [afterRoute,SignedPrep.inputVisitsEquiv_val,visits,Equiv.apply_symm_apply] using states

/-- The memory immediately after the fragment producer and typed-task constructor,
prior to installing the supplementary descriptors and the compressed field. -/
noncomputable def sparseMemory {u} (p : (U u).Prefix id) : Memory w :=
  let v := visits id U p
  let parts := (argumentVisitsEquiv (U u).pub mac(u) v.reports.val.2.1 v.reports.val.2.2).symm v.arguments
  parts.2.1.val.2.2

/-- Logical cells and compressed payloads at the point where the real task builder
published its directory. The private driver restores the occupied spans on these
same bytes. -/
structure SparseSource {u} (p : (U u).Prefix id) where
  /-- Native published tasks, RLE pointers and compressed-cell image at this cut. -/
  source : SparseCallInput (U u).pub (sparseMemory id U p)
  /-- Logical cell and original packed-call clock attached to each occupied native row. -/
  arguments : SparseArgumentCells (pub := (U u).pub) (m := sparseMemory id U p) n source

/-- The immutable reference data for the other teams can be fixed once per exterior.
This extension always uses the given team's actual returning preparation. -/
noncomputable def reference (ok : jointSupport id U) {u} (p : (U u).Prefix id) : JointPrefix id U :=
  Function.update (fun t => (ok t).some) u p

theorem reference_self (ok : jointSupport id U) {u} (p : (U u).Prefix id) :
    reference id U ok p u = p := Function.update_self ..

/-- Reindex an observation on a joint run to a locally returning preparation
without requiring any bound, allocation or source on an unfinishable prefix. -/
noncomputable def onLocal {f : ∀ u, (U u).Prefix id → Sort*} (ok : jointSupport id U)
    (read : ∀ a : JointPrefix id U, ∀ u, f u (a u)) {u} (p : (U u).Prefix id) : f u p :=
  reference_self id U ok p ▸ read (reference id U ok p) u

local notation3 (prettyPrint := false) "logicalCells(" d ")" => fun i =>
  SparseExterior.logicalCell ((SparseSource.arguments d).placed i)
    ((SparseSource.arguments d).extra i) ((SparseSource.arguments d).field i)
local notation3 (prettyPrint := false) "packetBytes(" d ")" => fun i =>
  CellSparse.Packet.input ((logicalCells(d) i).directory) ((SparseSource.arguments d).placed i).privateWires
    ((SparseSource.arguments d).field i).bytes

variable (used : Fin (R+1) → ℕ) (c : PhaseCharges)

/-- The other teams can be kept at their own true pre-call states when a local private
return is inspected. The clock pays the receipt of the original profile, the complete
argument writer and the discovered private calls. The finishing and reader bounds
apply to all local returning suffixes, including a zero-valued residue entry. -/
structure JointClock : Prop where
  early : ∀ (a : JointPrefix id U) u, let v := visits id U (a u)
    used u+traceCost ((U u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ c.core+c.before
  arguments : ∀ (a : JointPrefix id U) u, let input := afterRoute id U (a u)
    traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2 ≤ c.argumentsCalls
  finish : ∀ (a : JointPrefix id U) u, let p := (a u).2
    ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac(u) q.val.2.1 q.val.2.2,
      traceCost z.val.1 ≤ c.finish
  reader : ∀ (a : JointPrefix id U) u, let p := (a u).2
    ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac(u) q.val.2.1 q.val.2.2,
    ∀ v : Returns leadEntry (U u).pub mac(u) z.val.2.1 z.val.2.2, traceCost v.val.1 ≤ c.reader

/-- All genuine returning local continuations fit the physical residual clock on
this jointly supported exterior, including prefixes later rejected by a different team. -/
noncomputable def JointClock.window (ok : jointSupport id U) {limit : ℕ}
    (paid : c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ limit)
    (measured : JointClock id U used c) (u : Fin (R+1)) :
    SignedStageWindow id (U u).pub (U u).routines SparseExterior.driver n (U u).bank (U u).memory
      (U u).pins (used u) limit where
  tallyTicks := c.finish
  readerTicks := c.reader
  fitted b p := by
    let a : (U u).Prefix id := ⟨b,p⟩
    have front := measured.early (reference id U ok a) u
    have after := measured.arguments (reference id U ok a) u
    rw [reference_self] at front after
    dsimp only at front after
    have cp := prep_ticks id U a
    have mp := congrArg Prod.snd (prep_after id U a)
    change p.val.2.2 = (afterRoute id U a).val.2.2 at mp
    change traceCost p.val.1 = _ at cp
    change used u+traceCost ((U u).pins b).val.1+_+_ ≤ _ at front
    rw [cp,mp]
    omega
  tally b p := by
    let a : (U u).Prefix id := ⟨b,p⟩
    have cut := measured.finish (reference id U ok a) u
    rw [reference_self] at cut
    exact cut
  reader b x := by
    let e := expansionReturnEquiv (U u).pub mac(u) ((U u).pins b).val.2.1 ((U u).pins b).val.2.2
      epochPlacement groups A signedOccurrences
    obtain ⟨⟨p,q,z⟩,rfl⟩ := e.surjective x
    let a : (U u).Prefix id := ⟨b,p⟩
    have cut := measured.reader (reference id U ok a) u
    rw [reference_self] at cut
    exact cut q z

/-- A single complete public preparation at every other team suffices to identify this
team's physical compact call rows. Its positive continuation uses these actual bytes
and reconstructs their logical private cells at every returning pin and preparation. -/
theorem joint_sparse_continuation (ok : jointSupport id U) {limit : ℕ}
    (paid : c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ limit)
    (measured : JointClock id U used c)
    (source : ∀ a : JointPrefix id U, ∀ u, SparseSource id U (a u)) (u : Fin (R+1)) :
    ∃ C : PositiveContinuation id SparseExterior.driver n (U u).pub (U u).routines (U u).bank (U u).memory
      (U u).pins (used u) limit,
      ∀ b p, let data := onLocal id U ok source (u := u) ⟨b,p⟩
        (C.cells b p).cell = logicalCells(data) ∧ (C.cells b p).payload = packetBytes(data) := by
  let data (a : (U u).Prefix id) := onLocal id U ok source a
  have rows (a : (U u).Prefix id) := typedRows_on_arguments (visits id U a).arguments
    (SignedPrep.typedParts id (U u).pub mac(u) (visits id U a)).1 (data a).source (data a).arguments
  obtain ⟨C,h⟩ := exists_positive_continuation id (U u).pub (U u).routines SparseExterior.driver n
    (U u).bank (U u).memory (U u).pins (measured.window id U used c ok paid u) (fun b p => (rows ⟨b,p⟩).choose)
  exact ⟨C,fun b p => ⟨(h b p).1.trans (rows ⟨b,p⟩).choose_spec.1,(h b p).2.trans (rows ⟨b,p⟩).choose_spec.2⟩⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom

/-! # Fitting the actual fixed cube dictionary on the selected signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover TeamScales RoutingISA PackedHistoryCircuit.Normalized

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)
    (cube : FixedCube K) {S : SiteSchedule G} {a extra E d Q A B j : ℕ}
    {s : EpochScales S a extra} (b : JointSchedule s E d Q A B j)

/-- Every literal of the actual fixed cube table fits a selected RAM word,
uniformly over its later chart, selector, raw exterior and private claims. -/
theorem JointSchedule.eventually_signed_dictionary_values :
    ∀ᶠ n : ℕ in atTop, CubeConstants.valueBound (cube.cubeID G) < 2^(b.physical.word n) := by
  let bound := CubeConstants.valueBound (cube.cubeID G)
  filter_upwards [eventually_ge_atTop (max 1 bound)] with n large
  have hn : 1 ≤ n := (le_max_left ..).trans large
  let r := stretch b.ρ n
  have fitted := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r (stretch_one ..))
  have grow : logWidth r n ≤ (logWidth r n)^(E+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  rw [(b.sizes hn).2.2.1]
  exact ((le_max_right 1 bound).trans large).trans_lt
    (fitted.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) grow))

end Diagonal

namespace RoutingISA.SignedTaskArena

open DiagonalTallyPacketEmit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0469 (lookup_order)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0501B (deck_room)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0377 (payload_room)

/-- The concrete signed arena places the full constant dictionary between
the fixed frame and the paid physical word bound. -/
theorem Layout.signed_dictionary_addresses (t : Layout) {frame w : ℕ}
    (base : frame+112 ≤ t.cube.header.header) (room : t.after.packed ≤ 2^w) :
    frame+112 ≤ t.cube.stop ∧ CubeConstants.arenaEnd t.cube.stop t.id < 2^w := by
  obtain ⟨head,pack,ends,pub,_⟩ := lookup_order t
  have vertex : t.cube.vertexBase ≤ t.cube.publicBase :=
    (Nat.le_add_right ..).trans_eq t.cube.separated.2.2.1
  refine ⟨(((base.trans head).trans pack).trans ends).trans (vertex.trans pub),?_⟩
  simpa only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn] using deck_room t room

/-- The two factors needed by the owned scanner already fit its physical
arena, including unused mixed-radix packet trials. -/
theorem Layout.signed_owned_scan_words (t : Layout) {frame w : ℕ} (fit : t.cube.ReplayRoom w frame) :
    t.cube.header.d^(t.cube.n+1) ≤ 2^w ∧
      Cube.Physical.Owned.packetTrials t.cube.n t.cube.header.d t.cube.header.blocks*(t.cube.h*t.cube.s) < 2^w := by
  have rows := t.cube.writer_order
  obtain ⟨_,_,_,_,pair,host,pairs,stop⟩ := rows
  have power : t.cube.alphabet ≤ t.cube.alphabet^2 := Nat.le_self_pow (by decide) _
  have lfit := fit.stopFit
  have first : t.cube.alphabet ≤ 2^w := by omega
  refine ⟨first,?_⟩
  obtain ⟨_,_,packets,pub,_⟩ := lookup_order t
  have vertex : t.cube.vertexBase ≤ t.cube.publicBase :=
    (Nat.le_add_right ..).trans_eq t.cube.separated.2.2.1
  have p := Nat.pow_le_pow_right (Nat.mul_pos fit.alphabet fit.alphabet) (Nat.le_succ t.cube.n)
  have count := Nat.mul_le_mul_right t.cube.header.blocks (Nat.mul_le_mul_right 2 p)
  have width := (payload_room t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s).2
  have raw := Nat.mul_le_mul count width
  have paid : Cube.Physical.Owned.packetTrials t.cube.n t.cube.header.d t.cube.header.blocks*(t.cube.h*t.cube.s) ≤ t.cube.packetEnd :=
    raw.trans (Nat.le_add_left _ _)
  exact paid.trans_lt ((packets.trans (vertex.trans pub)).trans_lt fit.stopFit)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
