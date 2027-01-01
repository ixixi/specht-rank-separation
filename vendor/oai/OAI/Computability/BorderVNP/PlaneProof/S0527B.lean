module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0520B
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0520
public import OAI.Computability.BorderVNP.PlaneProof.S0462
public import OAI.Computability.BorderVNP.PlaneProof.S0509
public import OAI.Computability.BorderVNP.PlaneProof.S0351
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0508B
public import OAI.Computability.BorderVNP.PlaneProof.S0336
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalProducedArgumentWindows

/-! # The actual emitted task fits the physical signed argument windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket TypedTaskBuilder
open CellPacket.Supplement.Batch

variable {w n : ℕ} {Site : Type} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) (cells : ℕ → SparseExterior.Owned)

/-- The unpacked payload at the compact ordinal has the actual selected
private-cell directory, private width and physical compact exterior. -/
theorem produced_call_payload (j : ℕ) :
    let i := globalCell l.toLayout raw j
    let row := produced l raw p geom extra j
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
    ((cells i).typed layout row.typed).cell.payload =
      Packet.input input.directory input.privateWires (cells i).field.bytes := by
  intro i row layout input
  exact congrArg (fun packet => RationalHitting.StackLanguage.codeWord packet ++ (cells i).field.bytes)
    (SparseExterior.supplemented_packet (l.atCell raw p i) (extra i) (cellLayout l raw i) (geom i))

/-- The physical compaction bound on each owned cell pays directly for the
unpacked scratch bytes and the burst words of each produced typed argument. -/
theorem produced_call_windows {n w : ℕ} (hn : 1≤n) (hw : 0<w) (hW : w≤n)
    (scratch : SignedTaskArena.scratchWindow n≤a.p.scratchStride)
    (burst : SignedTaskArena.burstWindow n≤a.p.burstStride)
    (cap : ∀ c < l.cells, l.owner raw c=l.team →
      let input := SparseExterior.logicalCell (p c) (extra c) (cells c).field
      (CompactFrame.pack w (Packet.input input.directory input.privateWires (cells c).field.bytes)).length ≤ TeamScales.width n (1/2)) :
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    ∀ j < l.before raw l.cells, let i := globalCell l.toLayout raw j
      let task := ((cells i).typed layout (produced l raw p geom extra j).typed).cell
      task.payload.length≤a.p.scratchStride ∧ (task.burst w).length≤a.p.burstStride := by
  intro layout j hj i task
  have index := global_spec l.toLayout raw hj
  have allowance := cap i index.1 index.2.1
  let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
  have rooms := SignedTaskArena.windows_of_packet input.directory (cells i).field hn hw hW allowance
  exact ⟨(congrArg List.length (produced_call_payload a l raw p geom extra cells j)).le.trans (rooms.2.1.trans scratch),
    (congrArg List.length (produced_call_burst (w:=w) a l raw p geom extra cells j)).le.trans (rooms.2.2.trans burst)⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedPublishedWidths

/-! # Native private widths at the published marker ranges of the genuine geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → RoutingISA.Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "installed" => install gen n mac
local notation3 (prettyPrint := false) "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F w

open Crossing Packing Packing.Inherited Packing.CellAddresses CellPacketGeometry CellPacketGeometry.History.Native
open CellSparse CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D C a p chunk at₀ hdr : ℕ} {O E P : Type} {bits : P → ℕ}
    (dir : SiteWords.Directory (Fin a) O (C+1)) (ptr : O → E) (arg : E → ℕ)
    (slot : O → ℕ) (fs : O → List Factor)
    (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)
    (N : Network D P bits) (cell : N.Site → ℕ) (state : N.Site → Site)

/-- Apply the chosen packet theorem's returned-cell fields to the memory
of this exact reconstruct path. The physical arrays retain their marker
ranges, descriptor contents, and starting wire of each external field. -/
theorem BootedPinStart.publishedPrivateWidths {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident)
    (address : ∀ j, arg (ptr j)=slot j)
    (all : ∀ ret : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
      Published dir p chunk at₀ hdr ptr arg (readings ret.val.2.2) ∧
        ∀ c : Fin C, dir.privateWires c.castSucc=FinalCell.privateBits N cell state c.val)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    let ram := readings geo.val.2.2
    resident g geo.val.2.2 ∧ B.used+traceCost (B.pins g).val.1+traceCost geo.val.1≤time ∧
    Published dir p chunk at₀ hdr ptr arg ram ∧
    ∃ fit : C+1+dir.words.length+(C+1)≤2^p,
    ∃ space : C+1+(Schema.coords (dir.referenceRows ptr).length).length+(C+1)≤2^chunk,
      let cells := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
      TypedBatch.SourceShape cells dir ∧
      (∀ c, CellMemory (cells c) ((cells c).publicBase+((Supplement.prefixParts (cells c)).flatMap Part.publicBuffer).length)
        (descriptorBank at₀ p+ram (descriptorBank at₀ p+(2^chunk+(Markers.stop space c).val))) ram) ∧
      ∀ c : Fin C, (Terminal.placeAt cells c.val).privateWires=externalBase N cell c.val (fun v => (state v).size) := by
  intro ram
  obtain ⟨⟨published,width⟩,kept,clock,_⟩ := B.allReturns_on_pin paths
    (fun _ m => Published dir p chunk at₀ hdr ptr arg (readings m) ∧
      ∀ c : Fin C, dir.privateWires c.castSucc=FinalCell.privateBits N cell state c.val) all g geo
  obtain ⟨fit,space,shape,read⟩ := published.places dir ptr ram slot fs ext scratch burst external address
  refine ⟨kept,clock,published,fit,space,shape,read,?_⟩
  intro c
  let places := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
  have ordinal : Terminal.placeAt places c.val=places c.castSucc :=
    congrArg places (Fin.ext (Nat.min_eq_left c.isLt.le))
  exact (congrArg Placed.privateWires ordinal).trans ((shape.privateWires c.castSucc).trans (width c))

/-- The true packet at each real cell ordinal has the private width, output
addresses and native instruction directory of the corresponding final cell. -/
theorem BootedPinStart.publishedCellFields {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident)
    (address : ∀ j, arg (ptr j)=slot j)
    (reports : Fin C → List (List ℕ)) (directories : Fin C → CellSparse.Directory)
    (all : ∀ ret : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
      Published dir p chunk at₀ hdr ptr arg (readings ret.val.2.2) ∧
        ∀ c : Fin C,
          (dir.privateWires c.castSucc=FinalCell.privateBits N cell state c.val ∧ dir.reports c.castSucc=reports c) ∧
            ∀ s pb db eb sc bu bytes,
              (dir.placed c.castSucc hdr s fs pb db eb sc bu bytes).directory=directories c)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    let ram := readings geo.val.2.2
    resident g geo.val.2.2 ∧ B.used+traceCost (B.pins g).val.1+traceCost geo.val.1≤time ∧
    Published dir p chunk at₀ hdr ptr arg ram ∧
    ∃ fit : C+1+dir.words.length+(C+1)≤2^p,
    ∃ space : C+1+(Schema.coords (dir.referenceRows ptr).length).length+(C+1)≤2^chunk,
      let cells := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
      TypedBatch.SourceShape cells dir ∧
      (∀ c, CellMemory (cells c) ((cells c).publicBase+((Supplement.prefixParts (cells c)).flatMap Part.publicBuffer).length)
        (descriptorBank at₀ p+ram (descriptorBank at₀ p+(2^chunk+(Markers.stop space c).val))) ram) ∧
      ∀ c : Fin C,
        (Terminal.placeAt cells c.val).privateWires=externalBase N cell c.val (fun v => (state v).size) ∧
        (Terminal.placeAt cells c.val).reports=reports c ∧ (Terminal.placeAt cells c.val).directory=directories c := by
  intro ram
  obtain ⟨kept,clock,published,fit,space,shape,read,width⟩ :=
    B.publishedPrivateWidths dir ptr arg slot fs ext scratch burst external N cell state paths address
      (fun ret => ⟨(all ret).1,fun c => ((all ret).2 c).1.1⟩) g geo
  obtain ⟨ret,_⟩ := B.fullGeometryReturn g geo
  refine ⟨kept,clock,published,fit,space,shape,read,?_⟩
  intro c
  let places := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
  have ordinal : Terminal.placeAt places c.val=places c.castSucc :=
    congrArg places (Fin.ext (Nat.min_eq_left c.isLt.le))
  obtain ⟨⟨_,report⟩,source⟩ := (all ret).2 c
  refine ⟨width c,(congrArg Placed.reports ordinal).trans ((shape.reports c.castSucc).trans report),?_⟩
  exact (congrArg Placed.directory ordinal).trans (source slot _ _ _ _ _ _)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalFundedInputTerm

/-! # The implicit indices of the original funded reader -/

namespace OAI
namespace Computability
namespace BorderVNP

open Lean Meta Elab Term

namespace Diagonal.FundedNativeInputs

/-- The original declaration gives each operand a name, including parameters
which are implicit in the application at the paper's calendar. -/
private def operandFields (routine : Name) (termType : Expr) : MetaM (NameMap Expr × Option Expr) := do
  let some applied ← whnfUntil termType routine
    | throwError "expected a {routine} in the original funded source"
  forallTelescope (← inferType applied.getAppFn) fun binders _ => do
    let mut fields : NameMap Expr := {}
    let mut inst := none
    for binder in binders, a in applied.getAppArgs do
      let decl ← binder.fvarId!.getDecl
      if decl.binderInfo.isInstImplicit then inst := some a
      else fields := fields.insert decl.userName a
    return (fields,inst)

private def findField (fields : NameMap Expr) (key : Name) : MetaM Expr := do
  let some val := fields.find? key | throwError "missing original operand {key}"
  return val

private def copy (data field : NameMap Expr) (pairs : List (Name × Name)) : MetaM (NameMap Expr) := do
  let mut found := data
  for (dst, src) in pairs do found := found.insert dst (← findField field src)
  return found

private def beforeSum (arg : Expr) (offset : Nat) : MetaM Expr := do
  let args := arg.getAppArgs
  if arg.isAppOf ``HAdd.hAdd || arg.isAppOf ``Nat.add then
    unless ← isDefEq args.back! (mkNatLit offset) do throwError "unexpected schedule offset, expected +{offset}"
    return args[args.size-2]!
  let mut n := arg
  for _ in [:offset] do
    let some next ← whnfUntil n ``Nat.succ | throwError "missing schedule offset +{offset}"
    n := next.getAppArgs[0]!
  return n

private structure Inputs where
  values : NameMap Expr
  networkEnumeration : Expr
  writerEnumeration : Expr

/-- Read the hidden dimensions and recorded memories from these visible
physical arguments. The two distinct finite enumerations belong to the
network image and the writer for the actual returned slots. -/
private def fromEvidence (visible : NameMap Expr) : MetaM Inputs := do
  let typed (key : Name) := do inferType (← findField visible key)
  let (net,_) ← operandFields ``Packing.CellAddressPhysical.Represents (← typed `repNet)
  let (_,some enumNetwork) ← operandFields ``Packing.RoutingOutputs.Image (← typed `routingImage)
    | throwError "missing the enumeration of the original network image"
  let mut found ← copy {} net [(`actualPorts,`n),(`stencilAxes,`d),(`keys,`k),(`inputDigits,`w),(`σ,`σ)]
  let some less ← whnfUntil (← typed `limit) ``LT.lt | throwError "missing reader address inequality"
  let la := less.getAppArgs
  let (reader,_) ← operandFields ``RoutingISA.SignedTaskArena.Layout.endAddress la[la.size-2]!
  found ← copy found reader [(`readerIn,`u),(`readerGuess,`v),(`readerGates,`k)]
  let some eq ← whnfUntil (← typed `image) ``Eq | throwError "missing opened publication equality"
  let (publication,_) ← operandFields ``RoutingISA.CellControlRows.Layout.published eq.getAppArgs[2]!
  found := found.insert `source (← findField publication `mem)
  let rowBits ← forallBoundedTelescope (← typed `rows) (some 1) fun _ body => do
    let (row,_) ← operandFields ``RoutingISA.FragmentRows.SparseCell body
    findField row `data
  found := found.insert `data rowBits
  let (paid,_) ← operandFields ``RoutingISA.SparseExterior.PrivateCallsAt (← typed `scheduled)
  found ← copy found paid [(`cost,`R),(`exponent,`k)]
  found := found.insert `breadth (← beforeSum (← findField paid `B) 10)
  found := found.insert `steps (← beforeSum (← findField paid `j) 1)
  let (owner,_) ← operandFields ``TeamContraction.ObservedOwned (← typed `observed₀)
  found ← copy found owner [(`group₀,`group),(`family₀,`F),(`rowBits₀,`raw)]
  let (writer,some enumWriter) ← operandFields ``RoutingISA.Evaluator.SlottedWriter (← typed `writer)
    | throwError "missing the enumeration of the recorded slotted writer"
  found ← copy found writer [(`I,`I),(`atSite,`cell),(`sourceKey₀,`id),(`widths₀,`width),(`sourcePins,`pins)]
  let (keep,_) ← operandFields ``FiniteEvaluator.CubeAllocation.HostRetention (← typed `keep)
  found := found.insert `before (← findField keep `written)
  return ⟨found,enumNetwork,enumWriter⟩

private partial def fill (fn ty : Expr) (supplied : NameMap Syntax) (cached : NameMap Expr)
    (pos : List Syntax) (hidden : Inputs) (seenWriter : Bool := false)
    (data : Array Expr := #[]) : TermElabM Expr := do
  let .forallE key domain rest bi ← whnf ty | do
    unless pos.isEmpty && supplied.isEmpty do throwError "unused arguments at end of original funded reader"
    synthesizeSyntheticMVarsNoPostponing
    let native ← instantiateMVars (mkAppN fn data)
    if native.hasMVar then throwError "the original funded reader still has unresolved operands"
    return native
  let advance (value : Expr) (named : NameMap Syntax) (positions : List Syntax) :=
    fill fn (rest.instantiate1 value) named cached positions hidden (seenWriter || key == `I)
      (data.push value)
  if let some item := supplied.find? key then
    if let some known := cached.find? key then advance known (supplied.erase key) pos
    else advance (← elabTerm item domain) (supplied.erase key) pos
  else if bi.isInstImplicit then
    advance (if seenWriter then hidden.writerEnumeration else hidden.networkEnumeration) supplied pos
  else if !bi.isExplicit then
    advance (← findField hidden.values key) supplied pos
  else
    let item :: tail := pos | throwError "missing positional input {key} to the original funded reader"
    advance (← elabTerm item domain) supplied tail

/-- Elaborate the stated native funded reader, preserving every source operand.
Its two finite enumerations and other implicit indices are already present in
the typed public geometry, sparse scan, return observation and writer. -/
elab "originalFundedInputs%" call:term:max : term => do
  let mut app := call.raw
  while app.isOfKind ``Lean.Parser.Term.paren do app := app[1]
  unless app.isOfKind ``Lean.Parser.Term.app do throwErrorAt call "expected a funded reader application"
  let head ← elabTerm app[0] none
  let mut named : NameMap Syntax := {}
  let mut positions := #[]
  for item in app[1].getArgs do
    if item.isOfKind ``Lean.Parser.Term.namedArgument then
      let key := item[1].getId.eraseMacroScopes
      if named.contains key then throwErrorAt item "repeated funded reader input {key}"
      named := named.insert key item[3]
    else positions := positions.push item
  let mut visible : NameMap Expr := {}
  for key in [`repNet,`routingImage,`limit,`image,`rows,`scheduled,`observed₀,`writer,`keep] do
    let some item := named.find? key | throwErrorAt call "need the authentic {key} for this funded reader"
    let term ← elabTerm item none
    visible := visible.insert key term
  let hidden ← fromEvidence visible
  fill head (← inferType head) named visible positions.toList hidden

end Diagonal.FundedNativeInputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedPlacementKeys

/-! # Moving the canonical signed setup to the same physical placement RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing RoutingISA Directory CellAddresses CellAddressCircuit CellAddressPhysical

variable {D C ne np ns d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (width : ∀ j,bits (live j)=dir.block) (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (F : Fields ns ne np C d k b σ) (x : σ → Bool)
    (net : Represents N cell aux ids edges ports F x) (code : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (head origin : ℕ) (before after : ℕ → ℕ)

local notation3 (prettyPrint := false) "originals" => privatePair N cell edges ports dir old live gap
local notation3 (prettyPrint := false) "residents" => livePair N cell edges ports dir old live gap
local notation3 (prettyPrint := false) "tabs" => bases origin ne C dir.entries
local notation3 (prettyPrint := false) "pr" => privateLayout head origin ne C dir.entries dir.description gap
local notation3 (prettyPrint := false) "pp" => ISA.placement after (tabs).privatePairs
local notation3 (prettyPrint := false) "lp" => ISA.placement after (tabs).livePairs

include width net code wireFit in
/-- Every in-range private and live table entry has the same cell and displacement
on the physical placement return as on the canonical network representation. -/
theorem returned_key_placements (img : Image F (ids ∘ old) (ports ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (pr).Image before dir.entries after) (room : (pr).Fits w before) :
    ∀ j,dir.keyPlacement originals residents j=dir.keyPlacement pp lp j := by
  let actual := img.networkPlacement N cell aux ids edges ports F net code wireFit dir old live width
    head origin gap before after run room
  let reference := referenceBank N cell edges ports dir old live gap width
  intro j
  have eqn : actual.key j=reference.key j :=
    networkPlacement_key_reference N cell edges ports dir old live gap width aux ids F x net code wireFit
      head origin before after img run room j
  have value := actual.entry j
  rw [eqn] at value
  exact (reference.entry j).trans value.symm

end Packing.RoutingOutputs.NativeDemands

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Packing Packing.Directory TeamContraction

/-- Reinterpret the emitted writer at another table with the same values at all
real destination keys, retaining its own embedding of supplied words. -/
noncomputable def SlottedWriter.withKeyPlacements {w base : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout}
    {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout} {pub : Arg → Word w} {mem : Memory w}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar D pp lp pins pub mem base cell id width)
    (keys : ∀ k,D.keyPlacement pp lp k=D.keyPlacement pp' lp' k) :
    SlottedWriter ar D pp' lp' pins pub mem base cell id width :=
  writer.commonPlacement ⟨writer.placement.key,writer.placement.width_eq,fun k => (keys k).symm.trans (writer.placement.entry k)⟩
    (fun _ => rfl)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
