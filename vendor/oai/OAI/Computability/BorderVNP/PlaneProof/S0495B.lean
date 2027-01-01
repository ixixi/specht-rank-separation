module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0491
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0473B
public import OAI.Computability.BorderVNP.PlaneProof.S0440B
public import OAI.Computability.BorderVNP.PlaneProof.S0468

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSignedHeaderDepth

/-! # Actual marked-sort dimensions of the resident original bundle banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Inherited.FrozenTape CellPacketGeometry.History CellSparse.Packet

/-- The six words of each original bundle are sorted between the initial
and final marker of each cell. Both RAM banks use this common power-of-two
rectangle. -/
def markedDepth (cells originals : ℕ) : ℕ := Nat.clog 2 (cells+6*originals+cells)

/-- The signed scalar volume already pays for every original descriptor and
every cell marker. Thus the real sort depth fits a native index, and both
padded banks together use at most 32 routing rows of words per row. -/
theorem signed_header_depth {Row B U V : Type} {sites cells J g digits native rows : ℕ}
    (S : Schema Row B) (T : Schema U V) (boxes : Fin sites → List (Source.Box (Fin J)))
    (one : 1 ≤ rows) (cs : cells ≤ rows) (js : J ≤ rows)
    (room : 256*sourceVolume S T boxes (FinalReports.Spare.reports (C:=cells) (g:=g)
      (digits:=digits) (E:=Fin J)) < 2^native) :
    let b := markedDepth cells J
    cells+6*J+cells ≤ 2^b ∧ b ≤ native ∧ 2^b ≤ 16*rows ∧ 2^b+2^b ≤ 32*rows := by
  intro b
  let len := cells+6*J+cells
  let volume := sourceVolume S T boxes (FinalReports.Spare.reports (C:=cells) (g:=g)
    (digits:=digits) (E:=Fin J))
  have counts : len ≤ 8*volume := by
    dsimp only [len,volume]; rw [FinalReports.Spare.sourceVolume_eq]
    simp only [Fintype.card_fin]
    omega
  have padded : 2^b ≤ 16*rows := by
    by_cases empty : len=0
    · change 2^Nat.clog 2 len ≤ _
      simp [empty]; omega
    · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero empty)).le.trans (by dsimp only [len]; omega)
  have fits : len ≤ 2^native := counts.trans (by change 256*volume < 2^native at room; omega)
  exact ⟨Nat.le_pow_clog (by decide : 1<2) len,Nat.clog_le_of_le_pow fits,padded,by omega⟩

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSignedGridEmitterCost

/-! # The complete widened signed packet emitter on its actual frozen grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.Inherited Packing.SewnField
open Packing.CellAddressCircuit Packing.Inherited.FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Shortening.PublicCapacity VPVNP.VerifierNetwork PackedHistoryCircuit.Normalized.SelectedSchedule
open GeometryFrameEncoding CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.History
open CellPacketGeometry.History.Native CellSparse.Packet Packing.RoutingOutputs
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {R r t pins link inner n tiles groups copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (htiles : 0 < tiles) (mult : groups*copies=R+1)
    (hg : 0<blockWidth (r*n) tiles) (small : blockWidth (r*n) tiles ≤ link)
    (shape : Shape) {q d C b w J reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b) (fmt : Format) (read : RouteRows.Pins Move q (d+1) shape.sites shape.edges w → Geo)
    (vf : shape.sites ≤ 2^w) (host width : Fin (groups*tiles) → ℕ) (mark : ℕ → ℕ → ℕ)

local notation "live" => (R+1)*tiles
local notation "p" => (⟨R,r,G.program.length+t,link,blockWidth (r*n) tiles,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=shape.edges)
  vf cf host width
local notation3 (prettyPrint := false) "B" => FieldExport.fields F p mark
local notation3 (prettyPrint := false) "primary" => frozenPrimary (X:=X) (reserve:=reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "source" => stagedSource B (FieldExport.withSewnFields primary)
local notation3 (prettyPrint := false) "saved" => Retained.Terminal.saved (X:=X) (reserve:=reserve) (Geo:=Geo)
  (a:=shape.sites) (w:=w) (d:=w) fmt

variable (present : Fin shape.edges → Wires Move q d shape.sites shape.edges w b)
local notation3 (prettyPrint := false) "raw" => Grid.physicalOperands G htiles mult hg small F mark present
local notation3 (prettyPrint := false) "past" => stagedHistory (s:=shape.sites) (w:=w)
  (Sewn.terminalHistory (Geo:=Geo) fmt (F).sites raw)

variable {L native v cap qa : ℕ} (extend : w ≤ native) (owner : b ≤ native)
    (old : Fin J → Fin shape.sites) (controls : Fin v → Fin (2^native))
    (boxes : Fin shape.sites → List (Source.Box (Fin J))) (arena stride gap desc g digits : ℕ)
    (occupied : Fin (shape.edges+4*(R+1)*tiles) → StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w)
    (portUsed : Fin ((R+1)*tiles) → Bool) (valid : StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w)

local notation3 (prettyPrint := false) "schema₀" => fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₀" => FinalTies.tieSchema (shape.edges+(p).slots) live native
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "report₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "fields₀" => Fields.widenWidths (stagedFields B) extend (Sum.inr false)
local notation3 (prettyPrint := false) "feed₀" => Terminal.feeds (s:=⟨shape.sites,shape.edges+(p).slots⟩)
  fields₀ occupied portUsed boxes past (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits) valid
variable (hs : ∀ j, ((fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)).tags j).length≤cap)
  (hf : ∀ j, ((FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native).tags j).length≤cap)
  (depth : w≤qa) (sites : shape.sites<2^qa) (cells : C<2^b)
  (sw : ∀ j, (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)).width j≤native)
  (fw : ∀ j, (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native).width j≤native)
local notation3 (prettyPrint := false) "tpl₀" => template schema₀ final₀ boxes hs hf priv₀ report₀
local notation3 (prettyPrint := false) "items₀" => roster shape.sites schema₀ final₀
variable (base : Fin (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length → Fin (C+1))
  (pointer : Fin J → (template (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native) boxes hs hf
    (FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)) FinalReports.Spare.reports).Fields)
  (pad : (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length < 2^qa) (dest header : ℕ)
local notation3 (prettyPrint := false) "packet₀" => (feed₀).ordered schema₀ final₀ boxes hs hf priv₀ report₀ depth depth
  sites cells sw fw base pointer pad dest header

/-- Cable triples, routing outputs, private site controls and the signed
packet are consecutive blocks of the returned public word array. -/
def signedGridOutputCount (cables cells original liveCount controls packetWords : ℕ) : ℕ :=
  cables*3 + (RoutingOutputs.count cables cells original liveCount +
    ((cells+(original+cells))+(controls+packetWords)))

/-- The single native terminal emission frame. Its routing inputs and saved
initial verifier were fixed before the public histogram word is supplied. -/
noncomputable abbrev signedGridEmitter :
    Frame ((X ⊕ Fin reserve) ⊕ fmt.Output Geo shape.sites w w)
      (Fin (signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)) × Fin native) :=
  Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved

variable (fieldSource : Frame
  (StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w ⊕ fmt.Output Geo shape.sites w w)
  (FinalReports.Spare.Field C g digits (Fin J) × Fin native))
local notation3 (prettyPrint := false) "feedAny" => Terminal.feeds (s:=⟨shape.sites,shape.edges+(p).slots⟩)
  fields₀ occupied portUsed boxes past fieldSource valid
local notation3 (prettyPrint := false) "packetAny" => (feedAny).ordered schema₀ final₀ boxes hs hf priv₀ report₀ depth depth
  sites cells sw fw base pointer pad dest header
local notation3 (prettyPrint := false) "reportBudget" => Terminal.ReportFieldBound ⟨shape.sites,shape.edges+(p).slots⟩
  live C J w b native g digits fieldSource.size

/-- Frozen geometry, retained history, and an installed terminal field frame
as one physical array of packet words. -/
noncomputable abbrev reportGridEmitter :
    Frame ((X ⊕ Fin reserve) ⊕ fmt.Output Geo shape.sites w w)
      (Fin (signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)) × Fin native) :=
  Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved

omit [Fintype I] in
/-- All returned gates and bits of a widened frozen grid using a measured
scalar field frame on the selected staged wires. -/
theorem reportGridEmitter_bits (fieldBound : reportBudget) (key : keyWidth q (d+1) ≤ L) (short : w≤L) (bits : native≤L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L)
    (wa : qa≤L) (wp : (tpl₀).publicDepth≤L) (wd : (tpl₀).chunkDepth≤L) (wb : (tpl₀).recordDepth≤L)
    (wh : Nat.clog 2 ((items₀).length+(C+1))≤L) (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length)≤L) :
    let o := Total (tpl₀).publicDepth (tpl₀).chunkDepth
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v o
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved
    emit.size+output*native ≤
      (11920000*routingRows shape C J live+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 := by
  intro o output emit
  let rows := routingRows shape C J live
  have same : 1+CellAddressCircuit.count shape.sites (shape.edges+(p).slots) live C+J+live=rows := by
    dsimp only [rows,routingRows,FieldExport.Params.slots]; rw [Nat.mul_assoc 4]
  have cost := retainedReport_bits fields₀ owner old source saved controls schema₀ boxes g digits
    occupied portUsed past valid hs hf depth depth sites cells sw fw base pointer pad dest header fieldSource fieldBound
    ⟨short,owner.trans bits,bits,same ▸ logs⟩ wa wp wd wb wh wl
  have sourceCost := signedGridSource_size (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present key (owner.trans bits) short logs
  change emit.size+output*native ≤ (source).size+(saved).size+(past).size+
    (10020000*(1+CellAddressCircuit.count shape.sites (shape.edges+(p).slots) live C+J+live)+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 at cost
  rw [same] at cost
  exact cost.trans ((Nat.add_le_add_right sourceCost _).trans_eq (by dsimp only [rows]; ring))

omit [Fintype I] in
/-- A measured report frame, the retained frozen source and all output words
fit a single fixed multiple of the actual routing row count. -/
theorem reportGridEmitter_charge (fieldBound : reportBudget) (H E A controlsCap : ℕ) (hpos : 1 ≤ H) (nv : native = H^(E+2))
    (key : keyWidth q (d+1) ≤ native) (logs : Nat.clog 2 (routingRows shape C J live) ≤ native)
    (wa : qa ≤ native) (wp : (tpl₀).publicDepth ≤ native) (wd : (tpl₀).chunkDepth ≤ native)
    (wb : (tpl₀).recordDepth ≤ native) (wh : Nat.clog 2 ((items₀).length+(C+1)) ≤ native)
    (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length) ≤ native)
    (volume : sourceVolume schema₀ final₀ boxes report₀ ≤ A*routingRows shape C J live*H^(max 2 (E+2)))
    (controlsFit : v ≤ controlsCap) :
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved
    emit.size+output*native ≤ (8*(11920000+16008100*A+controlsCap))*routingRows shape C J live*H^(4*(E+2)) := by
  intro output emit
  have built := reportGridEmitter_bits (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header fieldSource fieldBound key extend le_rfl logs wa wp wd wb wh wl
  let rows := routingRows shape C J live
  let vol := sourceVolume schema₀ final₀ boxes report₀
  let u := E+2
  change emit.size+output*native ≤ (11920000*rows+16008100*vol+v)*(native+1)^3 at built
  have xp : max 2 (E+2) = u := max_eq_right (by omega)
  rw [xp] at volume
  have nonzero : 1 ≤ rows := by dsimp only [rows,routingRows]; omega
  have huge : rows ≤ rows*H^u := Nat.le_mul_of_pos_right _ (Nat.pow_pos hpos)
  have ctrl : v ≤ controlsCap*(rows*H^u) := controlsFit.trans (Nat.le_mul_of_pos_right _ (nonzero.trans huge))
  have mass : 11920000*rows+16008100*vol+v ≤ (11920000+16008100*A+controlsCap)*rows*H^u := by
    calc
      _ ≤ 11920000*(rows*H^u)+16008100*(A*rows*H^u)+controlsCap*(rows*H^u) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ huge) (Nat.mul_le_mul_left _ volume)) ctrl
      _ = _ := by ring
  have room : native+1 ≤ 2*H^u := by
    change native+1 ≤ 2*H^(E+2)
    rw [nv]
    have hpow : 0 < H^(E+2) := Nat.pow_pos hpos
    omega
  refine built.trans ((Nat.mul_le_mul mass (Nat.pow_le_pow_left room 3)).trans_eq ?_)
  change (11920000+16008100*A+controlsCap)*rows*H^u*(2*H^u)^3 =
    (8*(11920000+16008100*A+controlsCap))*rows*H^(4*u)
  rw [mul_pow,←pow_mul,show 4*u=u+u*3 by omega,pow_add]
  ring

omit [Fintype I] in
/-- All gates and output bits of the physically staged signed terminal. The
short tape words, new extents and original pointers share the same emitter
with the stable four-slot routing rows and the full native-width packet. -/
theorem signedGridEmitter_bits (key : keyWidth q (d+1) ≤ L) (short : w≤L) (bits : native≤L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L)
    (wa : qa≤L) (wp : (tpl₀).publicDepth≤L) (wd : (tpl₀).chunkDepth≤L) (wb : (tpl₀).recordDepth≤L)
    (wh : Nat.clog 2 ((items₀).length+(C+1))≤L) (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length)≤L) :
    let o := Total (tpl₀).publicDepth (tpl₀).chunkDepth
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v o
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved
    emit.size+output*native ≤
      (11920000*routingRows shape C J live+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 := by
  exact reportGridEmitter_bits (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header
    (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits)
    (Terminal.signedReportFieldBound (s:=⟨shape.sites,shape.edges+(p).slots⟩) fields₀ boxes old arena stride gap desc g digits)
    key short bits logs wa wp wd wb wh wl

omit [Fintype I] in
/-- The actual emitter and its written bits satisfy the charge used to
reserve the geometry table. The exponent pays for the full native report words
and all three powers of the real gate word width, uniformly in its values. -/
theorem signedGridEmitter_charge (H E A controlsCap : ℕ) (hpos : 1 ≤ H) (nv : native = H^(E+2))
    (key : keyWidth q (d+1) ≤ native) (logs : Nat.clog 2 (routingRows shape C J live) ≤ native)
    (wa : qa ≤ native) (wp : (tpl₀).publicDepth ≤ native) (wd : (tpl₀).chunkDepth ≤ native)
    (wb : (tpl₀).recordDepth ≤ native) (wh : Nat.clog 2 ((items₀).length+(C+1)) ≤ native)
    (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length) ≤ native)
    (volume : sourceVolume schema₀ final₀ boxes report₀ ≤ A*routingRows shape C J live*H^(max 2 (E+2)))
    (controlsFit : v ≤ controlsCap) :
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved
    emit.size+output*native ≤ (8*(11920000+16008100*A+controlsCap))*routingRows shape C J live*H^(4*(E+2)) := by
  exact reportGridEmitter_charge (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header
    (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits)
    (Terminal.signedReportFieldBound (s:=⟨shape.sites,shape.edges+(p).slots⟩) fields₀ boxes old arena stride gap desc g digits)
    H E A controlsCap hpos nv key logs wa wp wd wb wh wl volume controlsFit

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalPinStart

/-! # Physical post-boot pin states on every positive exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube

/-- The booted hardware and its actual pin substitution. These data precede
authentication of other teams' messages and therefore exist even on shared
exteriors that cannot complete their joint route. -/
structure PinStart (gen : Fragment IO) (n w : ℕ) where
  /-- Public argument words from the team’s processor header. -/
  pub : Arg → Word w
  /-- The routine table in which `install` places the cell generator. -/
  routines : TeamOpcode.Macros w 8
  /-- Post-boot register bank at entry to pin preparation. -/
  bank : Bank w
  /-- Post-boot memory at entry to pin preparation. -/
  memory : Memory w
  /-- Number of independent bits substituted at the team’s pins. -/
  guessWidth : ℕ
  /-- Bijection between pin bit vectors and native pin-preparation returns from this state. -/
  pins : (Fin guessWidth → Bool) ≃ Pins.Return pub (install gen n routines) bank memory

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}

/-- Forget the post-route certificates while retaining the genuine pin
banks and every preparation opcode. -/
def PositiveTeam.start (T : PositiveTeam id gen n w) : PinStart gen n w :=
  ⟨T.pub,T.routines,T.bank,T.memory,T.guessWidth,T.pins⟩

/-- An initially unchecked returning pre-call path. -/
abbrev PinStart.Prefix (T : PinStart gen n w) (id : TableEntry axes b h K s → ℕ) :=
  Σ x : Fin T.guessWidth → Bool, SignedPreps id T.pub T.routines gen n T.bank T.memory T.pins x

/-- Every team can reach its private call boundary on the same exterior.
This asks nothing about its eventual private checks or its residue value. -/
def PinStart.jointSupport (id : TableEntry axes b h K s → ℕ) (T : Fin (R+1) → PinStart gen n w) : Prop :=
  ∀ u, Nonempty ((T u).Prefix id)

/-- The full tuple of returning preparations already certifies joint support.
Thus restricting the stronger local post-route certificates to supported exteriors
retains every genuine pre-call path. -/
noncomputable def PinStart.supportedPrefixes {X : Type} (U : X → Fin (R+1) → PinStart gen n w)
    (S : {x : X // jointSupport id (U x)} → Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (S x u).start=U x.val u) :
    JointBeforeCells S ≃ ((x : X) × ((u : Fin (R+1)) → (U x u).Prefix id)) := by
  let transfer (x : {x : X // jointSupport id (U x)}) :=
    Equiv.piCongrRight (fun u => Equiv.cast (congrArg (fun z : PinStart gen n w => z.Prefix id) (same x u)))
  let forget : ((x : {x : X // jointSupport id (U x)}) × ((u : Fin (R+1)) → (U x.val u).Prefix id)) ≃
      ((x : X) × ((u : Fin (R+1)) → (U x u).Prefix id)) :=
    ⟨fun a => ⟨a.1.val,a.2⟩,fun a => ⟨⟨a.1,fun u => ⟨a.2 u⟩⟩,a.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Equiv.sigmaCongrRight transfer).trans forget

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteNativeGuardInput

/-! # Binding the native group-budget guard to the real compacted source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical

/-- Renumber the finite data inventory while retaining each receiving cell and width. -/
theorem PhysicalImage.comp {l : Layout} {orig : ℕ → ℕ} {n blocks b K h : ℕ} {decl : LengthDeclaration n l.groups}
    {label : Fin l.cells → Label (n+1) l.groups} {A B : Type*} [Fintype A] [Fintype B]
    {recv : A → Fin l.cells} {width : A → ℕ} (im : PhysicalImage l orig blocks b K h decl label recv width)
    (order : B ≃ A) : PhysicalImage l orig blocks b K h decl label (recv ∘ order) (width ∘ order) :=
  { im with demands := fun c => (im.demands c).trans (order.sum_comp (fun i => if recv i=c then width i else 0)).symm }

end Cube.GroupWeights

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeHeaderInstall CubeArena GroupWeights
open TeamContraction.JointHeader Finset

/-- The real compact data directory, decoded header and label-prefix run construct every numerical
and state input required by the table capacity theorem. In particular, the receiving owner is
read at the actual published cell of each positive-width source row. -/
theorem native_guard_inventory {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame) (a : CubeArena.Layout)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (m : Memory w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) (rows : List Packing.Directory.Row) (selected : Memory w) {es mid}
    (labelRun : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m es mid selected) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let axis := Fin.ofNat (a.n+1) (readCode (a.n+1) rawDecl.1)
    let D : LengthDeclaration a.n a.header.d := ⟨axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j)⟩
    let dir := LabelIndex.layout frame (readings m)
    let wl := weightLayout a frame axis.val
    let tl := teamLayout a R
    let orig := powerHeaderImage a f.dst (readings selected)
    let group := fun g : Fin a.header.d => TeamNative.owner R (wl.weight orig) g.val
    let owner := a.receivingOwner frame axis R orig
    BootPins pub f ext raw m → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings m) → readings m (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → declarationInRange rawDecl →
      (∑ i ∈ range a.header.d, wl.weight orig i) < 2^w → dir.deliveryCount=rows.length →
      (∀ i : Fin rows.length, LabelIndex.deliveryAt dir (readings m) i.val=(rows[i.val].cell,rows[i.val].width)) →
      ∃ (label : Fin a.cells → Label (a.n+1) a.header.d) (recv : Fin rows.length → Fin a.cells),
        PhysicalImage wl orig a.header.blocks a.b a.K a.h D label recv (fun i => rows[i.val].width) ∧
        CheckedFrame wl tl orig w X ∧ (∀ i : Fin rows.length, (recv i).val=rows[i.val].cell ∧
          owner rows[i.val].cell=group (label (recv i) axis)) ∧
        ∀ {t mt fs}, Runs pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) reg m fs t mt →
          ScheduleResult wl tl orig (readings mt) ∧ ∀ x : Fin a.header.d, readings mt (a.ownerBase+x.val)=(group x).val := by
  intro frame raw physical ext axis D dir wl tl orig group owner pins shape low copied positive blocks bank fit labels cells
    teams reserved budget million scaled valid mass rowCount cols
  have axisEq : axis.val=readCode (a.n+1) rawDecl.1 := Nat.mod_eq_of_lt valid.1
  obtain ⟨tr,t,ms,first,_,atLabel,kept,seven⟩ := groupPrefix_of_arena pub f a old fresh gates outputs width off ell
    mac reg m G claims pad rawDecl R X pins shape low copied positive blocks bank fit labels cells teams reserved budget million scaled
  have terminal := (first.unique_of_deterministic (by decide) labelRun).2.2
  subst ms
  have preserved := (kept (frame+11) (by have := header_le_publicBase a; omega)).trans cells
  have actualMass : (∑ i ∈ range a.header.d, (weightLayout a frame (readCode (a.n+1) rawDecl.1)).weight orig i) < 2^w := by
    rw [← axisEq]
    exact mass
  have setup := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac t selected G claims pad rawDecl
    R X atLabel shape low copied preserved teams reserved budget positive blocks bank fit million scaled valid actualMass
  have boot := publicBoot_pinned a old fresh gates outputs width off ell mac t G claims pad rawDecl atLabel shape low copied
    positive blocks bank fit
  obtain ⟨_,out,mout,_,_,decoded⟩ := boot.complete valid
  have alphaFit : a.alphabet < 2^w := by
    have large : a.alphabet ≤ a.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,stop⟩ := a.writer_order
    omega
  let label := directoryLabel (l := wl) (dir := dir) (before := readings m) cells.symm positive labels.endpoints a.n
  let recv := directoryRecv (l := wl) (dir := dir) (before := readings m) cells.symm labels.endpoints
  let order := finCongr rowCount.symm
  let size := fun i : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) i.val).2
  have image : PhysicalImage wl orig a.header.blocks a.b a.K a.h D label recv size :=
    groupImage_pinned pub mac f a old fresh G.length gates outputs width off ell reg m pins labelRun labels fit alphaFit
      cells positive axis rawDecl (.ofWords out mout) decoded
  have eqWidth : size ∘ order=fun i : Fin rows.length => rows[i.val].width := by
    funext i
    exact congrArg Prod.snd (cols i)
  have eqCell (i : Fin rows.length) : (recv (order i)).val=rows[i.val].cell := congrArg Prod.fst (cols i)
  refine ⟨label,recv ∘ order,eqWidth ▸ image.comp order,?_,?_,?_⟩
  · change CheckedFrame (weightLayout a frame axis.val) tl orig w X
    rw [axisEq]
    exact setup
  · intro i
    refine ⟨eqCell i,?_⟩
    change TeamNative.owner R (wl.weight orig) (wl.symbol orig rows[i.val].cell)=TeamNative.owner R (wl.weight orig) (label (recv (order i)) axis).val
    rw [← eqCell i,image.symbol_eq]
  · intro t' mt fs prefixRun
    obtain ⟨sched,scanner,_⟩ := ((seven (fun _ => actualMass)).sound prefixRun).2
    constructor
    · change ScheduleResult (weightLayout a frame axis.val) tl orig (readings mt)
      rw [axisEq]
      exact sched
    · intro x
      change readings mt (a.ownerBase+x.val)=(TeamNative.owner R ((weightLayout a frame axis.val).weight orig) x.val).val
      rw [axisEq]
      exact scanner.owners x

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
