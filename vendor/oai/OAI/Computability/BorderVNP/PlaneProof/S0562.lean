module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0553B
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0417
public import OAI.Computability.BorderVNP.PlaneProof.S0545B
public import OAI.Computability.BorderVNP.PlaneProof.S0544
public import OAI.Computability.BorderVNP.PlaneProof.S0552B
public import OAI.Computability.BorderVNP.PlaneProof.S0515
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0549B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedBareHeaderReceipts

/-! # The actual header-copy subtraces of the deployed signed reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)


open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "actual" => reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles
  headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((actual).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "rawBase" => SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "off" => (A₀).literal/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "loc" u => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry (places u).totals (installed u)
local notation3 (prettyPrint := false) "pk" u => reader.packetAt (loc u)
local notation3 (prettyPrint := false) "args" => fun u : Fin (R+1) => (A₀).unitAddresses adOff (pk u)
local notation3 (prettyPrint := false) "geomBits" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh
  (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "frame" u => (sewn).transferFrame u L.header (A₀).broadcastBase
local notation3 (prettyPrint := false) "full" u => signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin
  task.cube.cables task.cube.cells rawBase (Fin.val u) rw fresh reserve (Table.size t) o field off ell

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
/-- On every exterior with this copied header, split the real boot of each team at
the native read instruction. The startup frame, copied words and event lists all
belong to the same execution, before any routing or private calls. -/
theorem ChosenReader.deployed_header_receipts (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (pin : Fin indexWidth → Bool)
    (p : JointHeader.PositiveFields reserve task.cube.n task.cube.header.d task.cube.header.cap (R+1) task.dim rw)
    (wire : HeaderExterior L p.bits) :
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor
      L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    ∃ (positive : PositiveExterior sewn args pin rw wire.val) (h : ReturnedHeaders sewn pin wire.val L rw),
      h.ibase=(fun u => ((args) u).ibase) ∧ h.hbase=(fun u => ((args) u).hbase) ∧
      h.starbase=(fun u => ((args) u).starbase) ∧ h.dest=(fun u => ((args) u).dst) ∧
      ∀ u, let b := chosen.2.choose pin ⟨wire.val,positive⟩ u
        ∃ before : List (TeamRAM.Event rw), Runs ((actual).publicWords u)
          (TeamSiteEvents.macros (w:=rw) (siteLibrary SparseExterior.driver) (nativeClock (k+1))) unitStartup
          ((actual).registers u) (processorMemory ((sewn).processorFields u pin wire.val ((args) u).ibase
            ((args) u).hbase ((args) u).starbase) rw) before (h.regs u) (h.input u) ∧
          b.trace = before++(h.returned u).val.1 ∧
          (h.returned u).val.2=(b.out,b.memory) ∧ FlatAt (h.returned u).val.2.2 ((args) u).dst p.bits := by
  classical
  intro chosen
  obtain ⟨positive,truth⟩ := reader.deployed_header_boot physical P S fit W pos sites edges ports copies bundles headerFactor
    L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock headerWidth pin p wire
  let b := fun u => chosen.2.choose pin ⟨wire.val,positive⟩ u
  let mac := TeamSiteEvents.macros (w:=rw) (siteLibrary SparseExterior.driver) (nativeClock (k+1))
  have lane (u : Fin (R+1)) :
      ∃ (z : Bank rw) (m : Memory rw) (ret : Returns readBroadcast ((actual).publicWords u) mac z m),
        ((sewn).processorFields u pin wire.val ((args) u).ibase ((args) u).hbase ((args) u).starbase).ContainsInput m ∧
        (frame u).At (readings ((actual).publicWords u)) (readings m) ∧
        (∃ before : List (TeamRAM.Event rw), Runs ((actual).publicWords u) mac unitStartup ((actual).registers u)
          (processorMemory ((sewn).processorFields u pin wire.val ((args) u).ibase ((args) u).hbase
            ((args) u).starbase) rw) before z m ∧ (b u).trace=before++ret.val.1) ∧ ret.val.2=((b u).out,(b u).memory) := by
    obtain ⟨z,m,front,readEvents,chron,boot,copy⟩ := Runs.seq_iff.mp (b u).boot
    have fitted := (chosen.1 u).1
    obtain ⟨_,z',m',run,_,_,input,fields,_⟩ := jointPacket_run_coreWith physical P actual (fun u => pk u) link (k+1) ec
      fit u pin wire.val ((args) u).ibase ((args) u).hbase ((args) u).starbase ((actual).publicWords u) mac
      ((actual).registers u) (frame u) ((args) u).advice fitted.operands fitted.physical fitted.gather fitted.extended
      fitted.literalOffset fitted.packet fitted.reference
    obtain ⟨_,_,same⟩ := boot.unique_of_deterministic (by decide) run
    exact ⟨z,m,⟨(readEvents,(b u).out,(b u).memory),copy⟩,same.symm ▸ input,same.symm ▸ fields.broadcast,⟨front,boot,chron⟩,rfl⟩
  choose reg mem ret good resident front done using lane
  let h : ReturnedHeaders sewn pin wire.val L rw := ⟨(fun u => ((args) u).ibase),(fun u => ((args) u).hbase),
    (fun u => ((args) u).starbase),(fun u => ((args) u).dst),(actual).publicWords,(fun _ => mac),reg,mem,good,resident,
    (fun u => (chosen.1 u).1.physical),ret⟩
  refine ⟨positive,h,rfl,rfl,rfl,rfl,fun u => ?_⟩
  obtain ⟨ev,startup,time⟩ := front u
  refine ⟨ev,startup,time,done u,?_⟩
  change FlatAt (ret u).val.2.2 _ _
  rw [done u]
  exact (truth u).2.1.header

/-- The actual frozen operands put both pin arrays below the first cube header,
and the free directory uses the same literal and team dimensions as the sewn wiring. -/
theorem ChosenReader.deployed_route_bounds (room : (A₀).next+7*(dir).candidates≤task.cube.header.header) :
    (∀ u : Fin (R+1), (A₀).frame+13 < ((args) u).ibase ∧
      ((args) u).ibase+((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase).count ≤
        task.cube.header.header) ∧
    (dir).processors=r ∧ (dir).literal=(sewn).program.length+(cutWidth (k+1)+
      (setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))) ∧ (dir).teams=R+1 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro u
  change (A₀).frame+13<(A₀).ibase ∧ (A₀).ibase+(A₀).count≤task.cube.header.header
  have before : (A₀).ibase+(A₀).count≤(A₀).next := by
    unfold StartupArena.next StartupArena.hbase
    omega
  refine ⟨?_,by omega⟩
  unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSharedCandidate

/-! # Preparing the true physical rows of one admissible signed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally JointHeader PackedHistoryCircuit LocalRow

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (len : header.length=skeleton.header)
    (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame : ℕ) (owner : ℕ → Fin (R+1)) (group : Fin ar.header.d → Fin (R+1))
    (word : Broadcast ar.n ar.header.d ar.header.cap)

local notation3 (prettyPrint := false) "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)

/-- Widening the two route legs preserves the exact preceding header-copy
returns, including their original stream and final RAM. -/
def ReturnedHeaders.relayout {a b : WireLayout (R+1) r link} (eqn : b.header=a.header)
    {ext : Exterior R r link → Bool} (h : ReturnedHeaders G pin ext a w) : ReturnedHeaders G pin ext b w :=
  { h with resident := by simpa only [eqn] using h.resident
           room := by simpa only [eqn] using h.room }

set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

include len in
/-- A single static allocation computed from the reference return serves every
exterior reading the same raw header. Each attached physical receipt is the
one executed at that exterior and team by the native directory and writer. -/
theorem signed_shared_candidate
    (received : ∀ (x : X) u, SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group (PL u) (BF u)
      (pub x u) (mac x u) (published x u).val.2.1 (published x u).val.2.2)
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (base : ∀ x u,(pub x u 0).val=frame) (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    (copied : ∀ x : X,ReturnedHeaders G pin x.val skeleton w)
    (x₀ : X) {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp (PL 0) (pub x₀ 0) slotted dest cell id widths)
    (start : (published x₀ 0).val.2.2 = Packing.Directory.ISA.publish slotted (pub x₀ 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (skeleton.header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub x₀ 0) (slotted:=slotted)
      (base:=dest) (BF 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (valid : declarationInRange word) :
    ∃ (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header),
      let back := (HeaderExterior.changeLayout skeleton wire same header).symm
      ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
        PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
          (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => epoch (back x) u)
          (fun x u => published (back x) u) (fun x u => (received (back x) u).endReg)
          (fun x u => (received (back x) u).out) (fun x u => (received (back x) u).events)
          (fun x u => (received (back x) u).history) F := by
  let H := fun u => (received x₀ u).history
  let label := (received x₀ 0).labeling
  obtain ⟨wire,same,calibrated⟩ := signed_reference_writer_layout fit H (base x₀) (pointers x₀)
    (sources x₀) (inputRoom x₀) subRoom (frameFit x₀) cell id widths slotted dest P start processors literal sourceTeams
    literalRoom headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad word room owner group
    valid label.val.2.2 label.property (fun c => by rw [←base x₀ 0]; exact (received x₀ 0).owners c)
    (by funext j; rw [←base x₀ 0]; exact (received x₀ 0).groups j) (fun u => (received x₀ u).done)
  refine ⟨wire,same,?_⟩
  let back := (HeaderExterior.changeLayout skeleton wire same header).symm
  let e := fun (x : HeaderExterior wire header) u => epoch (back x) u
  let p := fun (x : HeaderExterior wire header) u => published (back x) u
  let A := fun (x : HeaderExterior wire header) u => received (back x) u
  have source (x : HeaderExterior wire header) u : ProfileRouteInputs
      (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (G.transferFrame u wire.header (dst u))
      (pub (back x) u) (guess u) (p x u).val.2.2 := by rw [same]; exact sources (back x) u
  have room' (x : HeaderExterior wire header) u : (G.transferFrame u wire.header (dst u)).Fits w (pub (back x) u 0).val := by
    rw [same]; exact frameFit (back x) u
  let hdrs := fun x : HeaderExterior wire header => (copied (back x)).relayout G pin same
  let F := PreparationFrame.ofReferenceWriters G wire ar D pp lp owner decl group frame header (len.trans same.symm)
    pin guess dst ib hb sb (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) e p (fun x u => (A x u).endReg)
    (fun x u => (A x u).out) (fun x u => (A x u).events) (fun x u => (A x u).history)
    (fun x => empty (back x)) (fun x u => (A x u).done) fit room.teamArena.symm calibrated (fun x => base (back x))
    (fun x => pointers (back x)) source (fun x => inputRoom (back x)) subRoom room' cell id widths P.placement
    P.destinations P.slabs processors literal hdrs
  exact ⟨F, PreparationFrame.reference_sources G wire ar D pp lp owner decl group frame header (len.trans same.symm)
    pin guess dst ib hb sb (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) e p (fun x u => (A x u).endReg)
    (fun x u => (A x u).out) (fun x u => (A x u).events) (fun x u => (A x u).history)
    (fun x => empty (back x)) (fun x u => (A x u).done) fit room.teamArena.symm calibrated (fun x => base (back x))
    (fun x => pointers (back x)) source (fun x => inputRoom (back x)) subRoom room' cell id widths P.placement
    P.destinations P.slabs processors literal hdrs⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPublishedWriterSources

/-! # Signed scanner and declaration data on the actual published finite schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open RoutingISA RoutingISA.LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader
open VPVNP.BurstRAM Evaluator Transmission FiniteEvaluator
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
    (V : FieldRawLayout L S) (R header profile cells cables maxRows stride : ℕ)
    {dirLayout : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
    {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin cells} {id : I ↪ ℕ} {sizes : I → ℕ}

local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "rows" => Packing.Directory.Layout.directory dirLayout pp lp
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base rows

variable (placement : SlottedWriter (planArena L R header profile cells cables maxRows stride) dirLayout pp lp pins pub slotted base cell id sizes)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (rawDecl : L.Declaration)
    (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (taskParams : SignedTaskArena.Parameters) (origin raw subtotal : ℕ)

local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "index" => readCode (L.dimension+1) rawDecl.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (L.dimension+1) index
local notation3 (prettyPrint := false) "decl" =>
  (Prod.mk axis (fun (p : Sym2 (Fin L.alphabet)) (j : Fin (L.dimension+1)) => readCode ((ar).header.cap+1) (rawDecl.2 p j)))
local notation3 (prettyPrint := false) "group" => declaredTeam ar decl L.label V.recv V.dataWidth R
local notation "sch" => scheduleGroups L.dimension (selectorWidth L.dimension L.alternatives L.copies)
local notation3 (prettyPrint := false) "task" => signedPlanArena L R header profile cells cables maxRows stride table taskParams
local notation3 (prettyPrint := false) "prev" => PackedHistoryCircuit.routingExtension
  ((signedPlanArena L R header profile cells cables maxRows stride table taskParams).extension raw f.team subtotal old)
  dirLayout origin cables cells

include placement

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The complete schedule on an arbitrary raw finite declaration recovers the
decoder and all operands of the field writer on its actual returned memory.
The owner function comes from the finite packet's real labels and receiving rows. -/
theorem published_writer_sources
    (room : SignedPrep.PinnedRawInput («ar» := planArena L R header profile cells cables maxRows stride)
      (D := dirLayout) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f (PackedHistoryCircuit.routingExtension
        ((signedPlanArena L R header profile cells cables maxRows stride table taskParams).extension raw f.team subtotal old)
        dirLayout origin cables cells) fresh gates outputs width off ell controls G claims pad rawDecl R X)
    (replay : (ar).ReplayRoom w (readings pub 0))
    (number : L.Cell ≃ Fin (LabelIndex.layout frame (readings initialRAM)).cells)
    (edgeOrd : N.CrossingEdge L.cell ↪ Fin (LabelIndex.layout frame (readings initialRAM)).cableCount)
    (dataOrd : V.Operand ↪ Fin (LabelIndex.layout frame (readings initialRAM)).deliveryCount)
    (traffic : RowPlacement (networkRows N L.cell V.recv V.dataWidth)
      (fromTables (LabelIndex.layout frame (readings initialRAM)) (readings initialRAM) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (labels : L.label=meanPackedLabel N L.cell V.recv V.dataWidth
      ((List.finRange (LabelIndex.layout frame (readings initialRAM)).cells).map number.symm)
      L.dimension L.alphabet (by have h := room.alphabet; change 2 ≤ L.alphabet at h; omega))
    (space : (task).after.packed ≤ 2^w) {es out after}
    (running : Runs pub mac sch reg initialRAM es out after) :
    ∃ selected : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg initialRAM,
      let input := powerHeaderImage ar f.dst (readings selected.val.2.2)
      let owner := (ar).receivingOwner frame axis R input
      Nonempty (DeclarationReturn decl pub mac) ∧
      ∃ H : WriterHistory L.dimension (selectorWidth L.dimension L.alternatives L.copies)
          pub mac reg initialRAM es out after,
        ReturnedWriters ar dirLayout pp lp owner decl group pins H ∧
        SharedCubeWords task decl group f.team (readings pub) (readings H.sharedInput) (rows).length := by
  obtain ⟨tr,next,selected,labelRun,_,_,source,full⟩ := V.field_schedule R header profile cells cables maxRows stride placement
    f prev fresh gates outputs width off ell controls mac reg G claims pad X rawDecl room.boot room.geometry
    room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
    room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
    room.rawSpace room.records number edgeOrd dataOrd traffic labels
  obtain ⟨_,H,written⟩ := full.2 running
  obtain ⟨valid,parsed⟩ := DeclarationReturn.ofWriterHistory pub mac reg initialRAM ar G claims pad rawDecl f prev
    fresh gates outputs width off ell room.boot room.geometry room.copied replay room.labels H
  have same : axis = ⟨index,valid.1⟩ := Fin.ext (Nat.mod_eq_of_lt valid.1)
  refine ⟨⟨(tr,next,selected),labelRun⟩,?_⟩
  intro input owner
  refine ⟨by rw [same]; exact parsed,H,written,?_⟩
  exact H.shared_cube_words task old dirLayout origin cables cells raw f.team subtotal fresh G.length gates outputs width
    off ell decl group written room.boot space room.frameSpace replay.axes controls f.team input source

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end
