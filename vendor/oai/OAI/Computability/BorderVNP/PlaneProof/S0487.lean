module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0474
public import OAI.Computability.BorderVNP.PlaneProof.S0481
public import OAI.Computability.BorderVNP.PlaneProof.S0460
public import OAI.Computability.BorderVNP.PlaneProof.S0447
public import OAI.Computability.BorderVNP.PlaneProof.S0454
public import OAI.Computability.BorderVNP.PlaneProof.S0388
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0417

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeProfileDirectory

/-! # The true demand directory starts on the decoded enriched profile's output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open PackedHistoryCircuit Packing
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0481 (before_iff)

/-- The physical original-site and demand-directory passes in a complete native
preparation begin in the exact state of the chosen adaptive history. This identifies
the live profile words and charges the original startup, pins and geometry once. -/
theorem beforeRoute_after_profile {w k : ℕ} (f : BroadcastFrame) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {initial : Memory w} {es z saved}
    (boot : Runs pub mac JointHeader.bootHeader s initial es z saved) (stable : f.Stable (readings z))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (dim bits : ℕ) (p : Returns (beforeRoute epochPlacement (scheduleGroups dim bits))
      pub mac (pins b).val.2.1 (pins b).val.2.2) :
    ∃ directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac
        (profile b).val.2.1 (profile b).val.2.2,
      ∃ groups : Returns (scheduleGroups dim bits) pub mac directory.val.2.1 directory.val.2.2,
        p.val.2=groups.val.2 ∧ traceCost es+2+traceCost (pins b).val.1+traceCost p.val.1 =
          traceCost (profile b).val.1+traceCost directory.val.1+traceCost groups.val.1 := by
  obtain ⟨v,mv,gs,tail,events,g,after⟩ := Runs.seq_iff.mp ((before_iff dim bits).mp p.property)
  obtain ⟨u,mu,ds,ss,rfl,place,schedule⟩ := Runs.seq_iff.mp after
  have same := profile_at_pin_return f boot stable positive pins streams profile guesses b ⟨(gs,v,mv),g⟩
  obtain ⟨state,_,ticks⟩ := same
  rw [state]
  refine ⟨⟨(ds,u,mu),place⟩,⟨(ss,p.val.2),schedule⟩,rfl,?_⟩
  rw [events,ticks]
  simp only [traceCost,RAMBuckets.cost_append]
  change _ + (traceCost gs + (traceCost ds + traceCost ss)) = _ + traceCost gs + traceCost ds + traceCost ss
  omega

/-- Use the directory actually published on an authenticated profile return to charge
all preceding instructions and the true eleven-pass group scheduler. The descriptor and
declaration clocks refer to that publication's memory. -/
theorem profile_schedule_charge {w k : ℕ} (f : BroadcastFrame) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {initial : Memory w} {es z saved}
    (boot : Runs pub mac JointHeader.bootHeader s initial es z saved) (stable : f.Stable (readings z))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (dim bits zLabels time entries teams sites : ℕ) (p : ScheduleClock.Placements)
    (paid : traceCost (profile b).val.1 ≤ time)
    (directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac (profile b).val.2.1 (profile b).val.2.2)
    (scan : traceCost directory.val.1 ≤ deliveryScanTicks entries teams sites)
    (ready : ScheduleClock.AtEntries pub mac (ScheduleClock.passes pub mac zLabels dim bits directory.val.2.2 p)
      directory.val.2.1 directory.val.2.2)
    (r : Returns (beforeRoute epochPlacement (scheduleGroups dim bits)) pub mac (pins b).val.2.1 (pins b).val.2.2) :
    let mem := readings directory.val.2.2
    let labels := Cube.LabelIndex.layout (pub 0).val mem
    traceCost es+2+traceCost (pins b).val.1+traceCost r.val.1 ≤ time+
      ScheduleClock.beforeDirectory teams sites entries+ScheduleClock.descriptorTicks labels mem zLabels p.header.a p.groups p.teams+
      ScheduleClock.declarationTicks (p.header.decoder p.broadcast) dim bits := by
  intro mem labels
  obtain ⟨actual,groups,_,joined⟩ := beforeRoute_after_profile f boot stable positive pins streams profile guesses b dim bits r
  have same : actual = directory := by
    obtain ⟨events,bank,memory⟩ := actual.property.unique_of_deterministic (by decide) directory.property
    exact Subtype.ext (Prod.ext events (Prod.ext bank memory))
  subst actual
  have cost := ScheduleClock.scheduleGroups_traceCost pub mac zLabels dim bits p ready groups.property
  change traceCost groups.val.1 ≤ ScheduleClock.descriptorTicks labels mem zLabels p.header.a p.groups p.teams +
    ScheduleClock.declarationTicks (p.header.decoder p.broadcast) dim bits at cost
  have scanned : traceCost directory.val.1 ≤ ScheduleClock.beforeDirectory teams sites entries := by
    simpa only [deliveryScanTicks,ScheduleClock.beforeDirectory,Nat.add_assoc] using scan
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteEmitterInputs

/-! # Physical writer operands obtained from the nine-stage group computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission Packing.Directory
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0429 (public_image_word)

variable {w R : ℕ}

/-- The true slotted input directory and geometric allocation for the native data writer. -/
structure SlottedWriter (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pins : Pins.Layout) (pub : Arg → Word w) (slotted : Memory w) (base : ℕ) {I : Type*} [Fintype I]
    (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ) where
  pinFrame : Pins.Frame pins (readings pub) (readings slotted)
  pointers : readings slotted ((pub 0).val+8)=base ∧ readings slotted ((pub 0).val+12)=ar.records ∧
    readings slotted ((pub 0).val+72)=ar.hostDirectory
  rawStart : (pub 0).val+112 ≤ base
  rawEnd : base+(D.directory pp lp).length*7 ≤ ar.header.header
  teams : D.teams = pins.teams
  fields : 0 < D.fields
  tailRoom : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2)
  active : 0 < pins.teams
  processors : D.processors = pins.processors
  literal : D.literal = pins.literal
  tapeRoom : pins.processors*pins.stride ≤ ar.pairBase
  substituteRoom : pins.ibase+pins.count ≤ ar.pairBase
  /-- The typed slot of every compact delivery in its actual receiving-cell bank. -/
  placement : BankPlacement D pp lp I cell id width
  destinations : D.DestinationBounds
  slabs : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {slotted data : Memory w} {base controls team : ℕ}
variable {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

local notation "rawList" => D.directory pp lp
local notation "rawLen" => List.length (D.directory pp lp)
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "shared" => ar.sharedRows (Fin.val (pub 0)) (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))

/-- Complete data and shared writer inputs at an actual prefix return. -/
structure PreparedEmission (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) (pub : Arg → Word w) (m : Memory w) : Prop where
  demand : DemandInput ar D pp lp owner pub m
  pinLayout : (DataWriter.layout (readings pub) (readings m)).pins = pins
  sharedFields : let emit := DataWriter.layout (readings pub) (readings m)
                 (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Fields
                   (readings (DataWriter.publish emit pub m))
  sharedFit : let emit := DataWriter.layout (readings pub) (readings m)
              (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Fits w
                (readings (DataWriter.publish emit pub m))
  symbols : let emit := DataWriter.layout (readings pub) (readings m)
            SymbolFrame (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length)
              (readings (DataWriter.publish emit pub m)) ar.header.blocks ar.K ar.h decl group

/-- The actual prefix image supplies every operand of both subsequent writers. Equality of
receiving owners is only required on the genuinely populated cells. -/
theorem SlottedWriter.emission (P : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (native : NativeEntry ar (pub 0).val controls decl.1 R input (readings initialRAM) (readings data))
    (sources : DirectorySources ar (pub 0).val controls decl.1 (fun m => ar.ScannerWords (pub 0).val team decl.1.val
      (fun x => (group x).val) (readings pub) m decl.2) w (readings data))
    (cells : ∀ c < ar.cells, ar.receivingOwner (pub 0).val decl.1 R input c = owner c)
    (low : (pub 0).val+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    (cap : ∀ p j, decl.2 p j ≤ ar.header.cap)
    (rows : rawLen+ar.header.d.choose 2 ≤ ar.maxRows) (fit : ar.stop < 2^w) :
    PreparedEmission ar D pp lp owner decl group pins pub data := by
  obtain ⟨dem,pk⟩ := native.demand ar controls decl.1 input D pp lp pins slotted data base P.pinFrame P.pointers
    P.rawStart P.rawEnd P.teams P.fields P.tailRoom ((Nat.le_add_right ..).trans rows) fit P.active P.processors
    P.literal P.tapeRoom P.substituteRoom P.placement P.destinations P.slabs
  have finalDem : DemandInput ar D pp lp owner pub data := by
    refine ⟨dem.ready,dem.records,dem.count,dem.raw,?_⟩
    intro i
    have bound := BankPlacement.populated_cell_lt P.placement P.destinations i
    simpa only [cells _ bound] using dem.cells i
  obtain ⟨ms,mc,scanner,bank,pair⟩ := sources
  let banks := ar.cellWriter (pub 0).val controls decl.1
  let pairs := ar.pairWriter (pub 0).val
  let emit := DataWriter.layout (readings pub) (readings data)
  have out : emit.output = ar.records := dem.records
  have count : emit.count = rawLen := dem.count.symm
  obtain ⟨ok,fields,_⟩ := ar.shared_emission pub mac reg team decl.1 (fun x => (group x).val) decl.2 ms mc data banks pairs
    scanner bank pair low axes rfl rfl cap fit out (count.symm ▸ rows)
  have continued := scanner.transfer axes low (out := readings (DataWriter.publish emit pub data))
    (fun x hx ne => public_image_word ar (readings ms) pub banks pairs emit mc data bank pair rfl rfl out x hx ne)
  have sy : SymbolFrame shared (readings (DataWriter.publish emit pub data)) ar.header.blocks ar.K ar.h decl group :=
    ⟨⟨rfl,rfl,rfl,continued.table,ar.rowSelectorBits_eq⟩,continued.owners⟩
  exact ⟨finalDem,pk,by simpa only [← count] using fields,by simpa only [← count] using ok,sy⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterReturnedOwnedFamily

/-! # Recovering the routed assignment from the returning native machines

The public minimum and all actual owned scans decode the raw shared rows.
The declaration now fixes the greedy schedule for the decoded selectors.
Replay then uses exactly the original owned entry memories, register banks,
and event lists. Its one recovered assignment accounts for the private tapes
and the final endpoint and vertex banks of those same runs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open TeamRows Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- The fitted physical inputs and consecutive returns from transmission, installation,
and the owned traversal. The last installer registers and memory are the actual
entry state of the runs recorded in `F`. -/
structure OwnedHandoff (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (F : TeamRows.Returns (Fin (R+1)) ar w) : Prop where
  /-- The public argument bank is the one used by the completed transmission. -/
  pub : ∀ u, F.pub u = (H u).pub
  /-- The macro bank stays fixed between the two native stages. -/
  macros : ∀ u, F.macros u = (H u).macros
  /-- The row-view bank base and spacing agree with the scanner's allocation. -/
  banks : g.banks = ar.pairBase
  /-- The physical stride at every directed view. -/
  spacing : g.stride = ar.pairStride
  /-- Fitted arithmetic and scratch allocation of each team. -/
  room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)
  /-- The table checked by the actual returned delivery is the scanner's table. -/
  table : ∀ u, f.table = ar.table (readings (H u).pub 0) count
  /-- The returned primary frame is the physical shared writer's primary frame. -/
  frame : ∀ u, g.frame = readings (H u).pub 0
  /-- The shared writer's source contains the advertised declaration and owner words. -/
  source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
    (readings (H u).pub) (src u) decl.2
  /-- Constant table entries and their physical placement fit the word width. -/
  fits : ∀ u, CubeConstants.Fits (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    w (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) id
  /-- Actual received memory contains the constant installer fields. -/
  fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).history.val.2.2)
  /-- The actual installer path starts at the route's returned registers and RAM,
  and ends at the owned scanner's input registers and RAM. -/
  install : ∀ u, ∃ es, Runs (H u).pub (H u).macros (CubeConstants.install id)
    (H u).history.val.2.1 (H u).history.val.2.2 es (F.initialRegs u) (F.input u)

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0232 (loads_congr)

/-- The native schedule's stored owner words agree with the least-load rule
on the advertised declaration itself, before any selector tuple is decoded. -/
theorem declared_owner_of_native_schedule {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before after : ℕ → ℕ} (result : GroupWeights.ScheduleResult l teams before after)
    {a blocks b K h : ℕ} (advertised : LengthDeclaration a l.groups) {Data : Type*} [Fintype Data]
    (label : Fin l.cells → Label (a+1) l.groups) (recv : Data → Fin l.cells) (dataWidth : Data → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h advertised label recv dataWidth)
    (group : Fin l.groups → Fin (teams.r+1)) (stored : ∀ x, after (teams.owners+x.val) = (group x).val) :
    group = fun x => TeamNative.owner teams.r
      (declarationWeight blocks b K h advertised label recv dataWidth) x.val := by
  funext x
  apply Fin.ext
  rw [←stored x,result.owners x.val x.isLt]
  apply congrArg Fin.val
  apply congrArg firstMinimum
  apply loads_congr
  intro j hj
  have hk := hj.trans x.isLt
  exact (image.weight_eq ⟨j,hk⟩).trans (by simp [declarationWeight,hk])

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
variable {Cell Data : Type*} [Fintype Data]
variable (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)

/-- Team ownership computed directly from the advertised row and incoming volumes. -/
def declaredTeam (R : ℕ) (x : Fin ar.header.d) : Fin (R+1) :=
  TeamNative.owner R (declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv dataWidth) x.val

private theorem declaredTeam_eq (shared : DeclaredShared ar.header.blocks ar.b ar.h ar.K ar.s decl) :
    declaredTeam ar decl label recv dataWidth R = greedyOwner R ar.b ar.s label recv dataWidth shared.1.val := by
  have actual := (passesLengths_iff ar.b ar.s shared.1.val decl).mp shared.1.property
  funext x
  simp only [declaredTeam,greedyOwner,actual]

variable (group : Fin ar.header.d → Fin (R+1))
variable (F : TeamRows.Returns (Fin (R+1)) ar w)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- A single assignment spells all original shared and private observations,
has their actual owner allocation and tape lengths, and satisfies the physical
trace, cost and endpoint conclusions for the original returning states. -/
structure ObservedOwned (raw : Symbols ar.header.d → List Bool)
    (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) : Prop where
  /-- The recovered selectors use the scheduler's original owner function. -/
  allocation : owners q.1 = group
  /-- Exact lengths of the original private tapes. -/
  lengths : ∀ u, (F.tape ar u).length = (teamPrivateKeys ar.b ar.s q.1 decl.1 group u).length
  /-- Exact raw common rows and chronological native choices. -/
  observed : Routed.Realizes owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q (F.observed ar decl raw)
  /-- The original returns provide the decoded endpoint banks and full traversal conclusions. -/
  recovered : TeamRows.Recovered ar owners Fin.valEmbedding F decl q

variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

private theorem recover_decoded (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    (shared : DeclaredShared ar.header.blocks ar.b ar.h ar.K ar.s decl)
    (emits : sharedWords decl shared = f.receivedRows g group)
    (scheduled : group = owners shared.1.val) :
    ∃! q, ObservedOwned ar decl group F owners (f.receivedRows g group) q := by
  choose _ install using handoff.install
  have inputs u := writer.replayInputs_after_install ar decl group symbols u template id count
      handoff.banks handoff.spacing (handoff.room u) (handoff.table u) (handoff.frame u) (handoff.source u)
      (handoff.fits u) (handoff.fields u) (install u)
  have room u : ar.ReplayRoom w (readings (F.pub u) 0) := handoff.pub u ▸ handoff.room u
  have words u := (inputs u).1
  have views u := (inputs u).2
  obtain ⟨sizes, q, ⟨hs,real,rec⟩, _⟩ :=
    F.recover ar owners Fin.valEmbedding decl (f.receivedRows g group) shared emits room f.word
      (fun u => by simpa only [handoff.pub, ←scheduled, Function.comp_def, Fin.valEmbedding, Function.Embedding.coeFn_mk] using words u)
      (fun u => by simpa only [handoff.pub, ←scheduled, Function.comp_def, Fin.valEmbedding, Function.Embedding.coeFn_mk] using views u)
  let z := F.observed ar decl (f.receivedRows g group)
  have accepts := Routed.accepts_of_decoded owners z shared emits sizes
  have unique := (Routed.accepts_iff_unique_dispatch owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) z).mp accepts
  refine ⟨q,⟨hs ▸ scheduled.symm, ?_,real,rec⟩, fun q' h => unique.unique h.observed real⟩
  intro u
  rw [hs,scheduled]
  exact sizes u

/-- Decode the shared rows from the actual native header/minimum and team
returns, then reconstruct the unique greedy-owned private assignment on the
very same team histories. The scalar header hypotheses specify the locations
and word bounds of the actual instructions' operands. -/
theorem SharedWriters.recover_owned_family (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F) (copies : 1 ≤ ar.K)
    (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs out final}
    (decode : Runs p mc HeaderDecode.program reg m es u mu)
    (minimum : Runs p mc CubeLengths.minimum u mu fs out final)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = ar.header.d) (axes : dyn.a = ar.n+1) :
    let l := CubeLengths.layout (readings p) (readings mu)
    CubeLengths.Fits w (readings p) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      (∃! q, ObservedOwned ar decl group F (greedyOwner R ar.b ar.s label recv dataWidth) (f.receivedRows g group) q) ∧
        ∀ j : Fin (ar.n+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  intro l bounds claimed totals coords chosen stored
  obtain ⟨scans⟩ := writer.physical_scans ar decl group symbols template id count handoff.banks handoff.spacing
    copies handoff.room handoff.table handoff.frame handoff.source handoff.fits handoff.fields (fun u => by
      obtain ⟨events,install⟩ := handoff.install u
      exact ⟨events,F.initialRegs u,F.input u,F.events u,F.finalRegs u,F.output u,install,
        by simpa only [handoff.pub,handoff.macros] using F.path u⟩)
  obtain ⟨⟨shared,emits,_⟩,sums⟩ := writer.decode_raw_scheduled symbols scans labels packets (handoff.room anchor).capFit
    dyn decode minimum fits atFrame primary header totalsRoom separate sumRoom radix axes bounds claimed totals coords chosen stored
  exact ⟨recover_decoded ar decl group F _ writer symbols handoff shared emits
    (scheduled.trans (declaredTeam_eq ar decl label recv dataWidth shared)),sums⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockSparseCalls

/-! # Native argument and directory charges after sparse exterior encoding

The supplemental descriptor writer executes first. The exterior encoder reads
its output and replaces the external pointer and length of each owned task.
The last initializer reads these replacements and publishes the actual bursts
in the private directory. The charge applies at the end of initialization,
including paths whose subsequent private calls reject.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse Finset

/-- The typed entry's instruction count plus the private directory traversals
and reads of the published packed arguments. -/
def typedDirectoryTicks {w : ℕ} (tasks : ℕ → TypedBatch.Task) (f : Frame) (mt : Memory w) (count : ℕ) :=
  TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
    (∑ i ∈ range count, TypedBatch.rowCharge (fun j => (tasks j).cell.cost w) i)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+∑ i ∈ range count, ((tasks i).cell.burst w).length)

/-- At any return from the physical typed entry the cost of its event stream
and the probe lengths in its resulting directory are bounded together. -/
theorem typedDirectory_charge {w table count n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} {tasks : ℕ → TypedBatch.Task} {cells : ℕ → CellInput}
    (input : TypedDirectoryInput pub m table count n tasks cells) (run : Runs pub mac TypedBatch.entry s m es t mt) :
    traceCost es+privateDirectoryTicks pub mt ≤ typedDirectoryTicks tasks (Frame.ofMemory pub m) mt count := by
  obtain ⟨fs,u,first,cost,_⟩ := TypedBatch.entry_run pub mac s m tasks input.frame input.width input.base input.length
    input.space input.allocated input.stored input.room
  obtain ⟨events,_,image⟩ := run.unique_of_deterministic (by decide) first
  subst mt
  rw [events]
  have burst := input.placed.total_burst_le input.allocated (fun i hi => (input.room i hi).2) input.control
  unfold privateDirectoryTicks typedDirectoryTicks
  simp only [input.control.survives.1]
  exact Nat.add_le_add cost (Nat.add_le_add_left burst _)

open CellPacket.Supplement.Batch

/-- The instruction allowance of the consecutive supplemental and sparse passes,
plus the typed and private argument-directory charge on their real output. -/
def sparseCallTicks {w : ℕ} (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (tasks : ℕ → TypedBatch.Task) (f : Frame) (mt : Memory w) (count : ℕ) :=
  (17+62*count)+(SparseExterior.setup.slots+(∑ i ∈ range l.count, (owned i).charge w)+1)+
    typedDirectoryTicks tasks f mt count

/-- The actual compressed initializer charge is the supplemental native
charge for those rewritten placements together with the exterior pass. -/
theorem sparseCallTicks_eq_nativeCharge {w : ℕ} {Site : Type} (l : SparseExterior.Layout)
    (os : ℕ → SparseExterior.Owned) (source : ℕ → Owned Site) (f : Frame) (mt : Memory w) (count : ℕ) :
    sparseCallTicks l os (fun i => (os i).typed l (source i).typed) f mt count =
      nativeCharge (fun i => (os i).supplemental l (source i)) f mt count+
      (SparseExterior.setup.slots+(∑ i ∈ range l.count, (os i).charge w)+1) := by
  dsimp only [sparseCallTicks,typedDirectoryTicks,nativeCharge,SparseExterior.Owned.supplemental_typed]
  omega

/-- Replay the three native programs in their actual order. The sparse pass
reads the descriptor-writer output and the typed initializer uses the rewritten
task table in the exterior writer's precise memory image. -/
theorem sparse_preparedDirectory_charge {w table controls count n : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m es t mt} (merge : ℕ → CellPacket.Supplement.Batch.Cell)
    (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (len : readings m ((pub 0).val+90)=count) (base : readings m ((pub 0).val+89)=table)
    (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls) (space : table+7*count ≤ 2^w)
    (controlSpace : controls+4*count ≤ 2^w)
    (source : ∀ i < count, Stored (merge i) table controls i m ∧ Room (merge i) w)
    (apart : ∀ i < count, ∀ j < i, ∀ a ∈ (merge i).sources table controls i, (merge j).Outside a)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) (tasks : ℕ → TypedBatch.Task)
    (cells : ℕ → CellInput) (fp : (pub 0).val=l.frame) (header : l.control+36 < 2^w) :
    let patched := written m merge count
    l.Loaded (readings patched) → (∀ i < l.count, (owned i).Initial l i patched) →
    (∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) →
    ∀ (compressed : Memory w), readings compressed=SparseExterior.written l owned (readings patched) l.count →
      TypedDirectoryInput pub compressed table count n tasks cells →
      Runs pub mac (.block [entry,SparseExterior.prepare,TypedBatch.entry]) s m es t mt →
      traceCost es+privateDirectoryTicks pub mt ≤ sparseCallTicks l owned tasks (Frame.ofMemory pub compressed) mt count := by
  intro patched loaded initial safe compressed image typed run
  obtain ⟨xs,u,first,cx,_,_⟩ := entry_run (pub:=pub) (mac:=mac) s m merge frame pointer len base ctrl
    space controlSpace source apart
  obtain ⟨ys,v,mv,second,cy,updated,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) u patched l owned fp loaded
    (fp ▸ frame) header initial safe
  have actual : mv=compressed := funext fun a => Fin.ext (congrFun (updated.trans image.symm) a)
  subst mv
  obtain ⟨zs,z,last,_,_⟩ := TypedBatch.entry_run pub mac v compressed tasks typed.frame typed.width typed.base typed.length
    typed.space typed.allocated typed.stored typed.room
  have ct := typedDirectory_charge typed last
  have all := first.seq (second.seq last)
  obtain ⟨events,_,out⟩ := run.unique_of_deterministic (by decide) all
  rw [events,out]
  simp only [Transmission.cost_append,sparseCallTicks]
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
