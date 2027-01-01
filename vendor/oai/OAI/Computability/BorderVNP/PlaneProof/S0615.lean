module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0601
public import OAI.Computability.BorderVNP.PlaneProof.S0566
public import OAI.Computability.BorderVNP.PlaneProof.S0489B
public import OAI.Computability.BorderVNP.PlaneProof.S0471B
public import OAI.Computability.BorderVNP.PlaneProof.S0603B
public import OAI.Computability.BorderVNP.PlaneProof.S0453

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalSiteRoom

/-! # Native storage bounds of the actual original report at its final physical base -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 3600000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local notation3 (prettyPrint := false) "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local notation3 (prettyPrint := false) "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local notation3 (prettyPrint := false) "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "t₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local notation3 (prettyPrint := false) "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local notation3 (prettyPrint := false) "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

local notation3 (prettyPrint := false) "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag nameSite nameEdge namePort v x₁
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (data₁).enrichedFree (prog₁) (P₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth schedule₀ (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs


local notation3 (prettyPrint := false) "roundNames" => fun t i v => (RowTrace.seedNumber schedule₀ (d₁+1) t i v).val
local notation3 (prettyPrint := false) "fullIDs" => cube.scalarNumber paid
local notation3 (prettyPrint := false) "paidID" => fun z : paid.Entry => fullIDs (.inl z)
local notation3 (prettyPrint := false) "seedIndex" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local notation3 (prettyPrint := false) "roundSites" => (plan₁).compiled.privateSiteRows seedIndex roundNames
local notation3 (prettyPrint := false) "geoInput" => ((plan₁).execute (tape₁) order₁ position Unit).choose.eval x₁
local notation3 (prettyPrint := false) "births[" v "]" => Boundary.wiredSeedStatePrograms schedule₀ cal.frozenWitness
  position tag nameSite nameEdge namePort copies₁ v geoInput
local notation3 (prettyPrint := false) "prior[" v "," h "]" => (plan₁).compiled.machine.terminalPrivatePrograms
  roundSites paidID (seed₁[v]) (births[v]) h
local notation3 (prettyPrint := false) "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)
local notation3 (prettyPrint := false) "stateAt[" v "," h "]" =>
  enrichedSewnPrograms (wired₁) axes d₁ (order₁) position grid.count (plan₁).compiled.machine (seed₁[v]) rfl
    (Packing.Inherited.Flat.portRows T₁ (privatePorts schedule₀ seedIndex T₁)) valid₁ h (prior[v,h])

/-- The marked report of an original verifier has room at its actual work base
on the selected physical history, with the native field, payload and address
ranges. The semantic value of the private work assignment is arbitrary. -/
theorem SignedCalendarAt.frozenSites_placed_siteRoom
    (headerWide : 8 ≤ header)
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index)
    (bank : Fin J₁ → ℕ → Bool) (j : Fin J₁) :
    let N := netAt[values,history]
    let cell := cellsAt[values,history]
    let host := hostsAt[values,history]
    let dir := dir₁
    let live := (Equiv.refl (FreeBlock (R₁) tiles)).toEmbedding
    let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
    let pid := (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    let sid := (stageAt[values,history]).rows.site
    let states := cal.frozenSitesOriginalPrograms grid qpos position chart reader chargeFit values history
    let aux := fun site : N.Site => (states site).program.size
    let absolute := fun i : Fin J₁ => (task₁).cube.cellBank+(cell (host i)).val*(task₁).cube.cellStride+
      (NativeDemands.destination N cell eid pid dir host live (task₁).p.privateGap (.inl i)).2
    let boxBase := fun i : Fin J₁ => siteBase N cell (cell (host i)) sid aux ⟨host i,rfl⟩
    ((sourceBundle absolute boxBase bank) j).SiteRoom report₁ w₁ description := by
  intro N cell host dir live eid pid sid states aux absolute boxBase
  have fit := cal.frozenSites_original_addressFit grid qpos position chart reader chargeFit values history
  have copiesPos : 0<copies₁ := by
    by_contra! bad
    have count := grid.count
    rw [Nat.eq_zero_of_le_zero bad,Nat.mul_zero] at count
    exact Nat.succ_ne_zero _ count.symm
  have widths := cal.frozenSites_report_shape grid qpos position chart reader chargeFit
  exact SeedPlan.frozenSigned_reportSiteRoom (prog₁) (geo₁).fits cal.frozenWitness position tag nameSite nameEdge
    namePort values (plan₁).compiled geoInput (seed₁[values]).property roundNames free₁ grid.count Sum.inl fullIDs
    valid₁ history cell fit copiesPos cal.length.replication headerWide grid.literalRanges.2.1
    (ParseTable.signedLiteralCode_bound ord) j (absolute j) (bank j) report₁ widths.1 widths.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalProposedReportSeedWords

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Initial six-word rows and the chronological choices of a prepared report -/

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyAllocation

private theorem headerWordCount {l : ReportLayout} (cs : List (ReportCell l)) :
    (cs.flatMap ReportCell.headerWords).length=6*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih]
                    change 6+6*cs.length=6*(cs.length+1)
                    omega

private theorem readSourceRows {l : ReportLayout} {w desc : ℕ} (cs : List (ReportCell l))
    (q : ReportCursor) (p : ℕ) (mem : ℕ → ℕ) (inputs : cellInputs w desc cs q p mem)
    (clear : ∀ t∈cellWrites cs q, ∀ j<6*cs.length, p+j<t.address ∨ t.address+t.data.length≤p+j) :
    CellPacket.WordsAt mem p (cs.flatMap ReportCell.headerWords) := by
  induction cs generalizing q p mem with
  | nil => intro i; exact Fin.elim0 i
  | cons c cs ih =>
    have head := inputs.1.1.row
    have tail := ih (c.after q) (p+6) (c.image q mem) inputs.2 (fun t ht j hj => by
      have keep := clear t (List.mem_append_right _ ht) (6+j)
        (by simp only [List.length_cons]; omega)
      simpa only [Nat.add_assoc] using keep)
    intro i
    change mem (p+i.val)=(c.headerWords++cs.flatMap ReportCell.headerWords)[i.val]
    by_cases h : i.val<c.headerWords.length
    · simpa only [List.getElem_append_left h] using head ⟨i.val,h⟩
    · have len : c.headerWords.length=6 := rfl
      have bound : i.val-6<(cs.flatMap ReportCell.headerWords).length := by
        have hi := i.isLt
        simp only [List.flatMap_cons,List.length_append,len] at hi
        omega
      have previous := tail ⟨i.val-6,bound⟩
      have idx : p+6+(i.val-6)=p+i.val := by omega
      rw [idx] at previous
      have preserved : c.image q mem (p+i.val)=mem (p+i.val) := by
        rw [ReportCell.writes_image]
        apply writes_outside
        intro t ht
        exact clear t (List.mem_append_left _ ht) i.val
          ((headerWordCount (c::cs)) ▸ i.isLt)
      rw [preserved] at previous
      simpa only [List.getElem_append_right (Nat.le_of_not_gt h),len] using previous

private theorem sampledHeaders {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ) :
    (tapeCells a p cs).flatMap ReportCell.headerWords=cs.flatMap ReportCell.headerWords := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp only [tapeCells,List.flatMap_cons,ReportCell.withTape_headerWords,ih]

open Evaluator.SignedPrep VPVNP.BurstRAM

/-- A fitted scanner reads the actual initial six-word header of every row. Its preceding rows can
write the receiving banks and the packed output, while the header address remains between them. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.SignedPrep.PreparedReportInput.physicalHeaders
    {w desc : ℕ} {pub : Arg → Word w} {mem : Memory w} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor} (seed : PreparedReportInput pub mem cs q desc)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) :
    CellPacket.WordsAt (readings mem) l.headers (cs.flatMap ReportCell.headerWords) := by
  let a : ℕ → Bool := fun _ => false
  let rows := tapeCells a 0 cs
  have h := alloc.tape a 0
  have low : pre.merged≤pre.six := by simp only [BeforeTasks.six,BeforeTasks.four]; omega
  have high : pre.six+6*pre.bound.cells≤post.packed := by
    have fit := alloc.preBefore
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges] at fit
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have size : rows.length≤pre.bound.cells := h.owned_le
  rw [←sampledHeaders a cs 0]
  apply readSourceRows rows q l.headers (readings mem) (seed.inputs a)
  intro t ht j hj
  rcases h.write_bank_interval t ht with left|right
  · exact Or.inr (by rw [alloc.headers]; omega)
  · have after := right.1
    exact Or.inl (by rw [alloc.headers]; omega)

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports

/-- The original report choices can be decoded with any fitted scanner on these same rows. -/
theorem ReportArgumentCut.assignmentWithSeed {w j n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {reg : Bank w} {mem : Memory w} {ret : Returns prepareCellReports pub mac reg mem}
    {l : ReportLayout} {cs : List (ReportCell l)} {src : ReportAssignments cs} {q p : ReportCursor}
    (cut : ReportArgumentCut ret src q j) (seed : PreparedReportInput pub mem cs p n) :
    (assignedReportReturnEquiv seed mac reg).symm ret=src := by
  have observed := (reportReturnEquiv_recover seed mac reg ret).symm.trans
    (reportReturnEquiv_recover cut.seed mac reg ret)
  have same := List.ofFn_injective observed
  change reportAssignmentEquiv cs ((reportReturnEquiv seed mac reg).symm ret)=src
  rw [same]
  exact cut.assignment

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateLiteralHostSource

/-! # Canonical host rows at the literal directory of an issued site -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame literal : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube { dir with literal := literal } pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

local notation3 (prettyPrint := false) "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- A site issued with an equal literal extent has the same observable rows,
published RAM and W writer on its original middle memory. The word-bound and
semantic row names refer to the canonical directory. -/
theorem PublishedPin.candidateCanonicalEntryAtLiteral
    (same : literal=dir.literal)
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (bounds : dir.DestinationBounds) :
    let raw := Directory.ISA.placement (readings site.middle) (pr).raw
    let resident := Directory.ISA.placement (readings site.middle) (tabs).livePairs
    (∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j) ∧
      site.published.val.2.2=Directory.ISA.publish site.middle a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub site.middle a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) ∧
      ∀ (head : ℕ) (written result : ℕ → ℕ) (signed : Bool),
        SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
          (dir.directory raw resident))) written result signed →
          SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
            (dir.directory canonP canonL))) written result signed := by
  subst literal
  exact PublishedPin.candidateCanonicalEntry (task:=task) (original:=original) (live:=live) (portID:=portID)
    site pin aux ids geom x rep cells width small image bounds

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
