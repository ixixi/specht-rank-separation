module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0453
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0441B
public import OAI.Computability.BorderVNP.PlaneProof.S0435
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0408
public import OAI.Computability.BorderVNP.PlaneProof.S0451
public import OAI.Computability.BorderVNP.PlaneProof.S0449
public import OAI.Computability.BorderVNP.PlaneProof.S0410
public import OAI.Computability.BorderVNP.PlaneProof.S0455B
public import OAI.Computability.BorderVNP.PlaneProof.S0449B
public import OAI.Computability.BorderVNP.PlaneProof.S0436

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryNativePlaces

/-! # Typed cell placements at the two marker ranges of the actual terminal emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords VPVNP.BurstRAM RoutingISA CellPacket

variable {a C p d dest H : ℕ} {O E : Type} (G : SiteWords.Directory (Fin a) O C) (ptr : O → E)
variable (hf : C+G.words.length+C≤2^p) (hs : C+(Schema.coords (G.referenceRows ptr).length).length+C≤2^d)
variable (mem : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
variable (ext scratch burst : Fin C → ℕ) (external : Fin C → List Bool)

/-- The placement constructed from the true public and descriptor ranges of
the same terminal output. External and scratch arenas come from the native task table. -/
def atRanges (c : Fin C) : Placed O :=
  let pub := sectionRange mem dest (Markers.start hf c) (Markers.stop hf c)
  let tab := sectionRange mem (descriptorBank dest p) (Markers.start hs c) (Markers.stop hs c)
  G.placed c H slot fs pub.1 tab.1 (ext c) (scratch c) (burst c) (external c)

theorem atRanges_shape : TypedBatch.SourceShape
    (atRanges (dest := dest) (H := H) G ptr hf hs mem slot fs ext scratch burst external) G :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- The same concrete placements provide the complete prepass metadata inputs
and source-shape fields used by dispatch and the signed cell observation. -/
theorem Published.places {arg : E → ℕ} (published : Published G p d dest H ptr arg mem)
    (address : ∀ j, arg (ptr j)=slot j) :
    ∃ hf : C+G.words.length+C≤2^p, ∃ hs : C+(Schema.coords (G.referenceRows ptr).length).length+C≤2^d,
      let places := atRanges (dest := dest) (H := H) G ptr hf hs mem slot fs ext scratch burst external
      TypedBatch.SourceShape places G ∧
      ∀ c, CellMemory (places c) ((places c).publicBase+((Supplement.prefixParts (places c)).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+mem (descriptorBank dest p+(2^d+(Markers.stop hs c).val))) mem := by
  obtain ⟨f,s,cell⟩ := published.cells slot fs address
  exact ⟨f,s,atRanges_shape G ptr f s mem slot fs ext scratch burst external,
    fun c => cell c (ext c) (scratch c) (burst c) (external c)⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorGeometryFieldRuntime

/-! # Field pointer pins on the shared saved-history input and the real placement RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports RoutingISA

variable {a m n C k w d entries A : ℕ} {σ H O : Type} [Fintype σ] [Fintype H]
    (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)

/-- The public terminal bus supplies all field pins, alongside the independently
saved historical row tape of the native geometry emitter. -/
noncomputable def liveFrame : Frame (σ ⊕ H) (Spare.Field C g digits (Fin entries) × Fin w) :=
  PackedHistoryCircuit.Retained.lift (frame F boxes entry arena stride gap desc g digits)

/-- Adding the saved-history pin bus preserves every selected field bit. -/
theorem liveFrame_eval (x : σ → Bool) (tape : H → Bool) (p : Spare.Field C g digits (Fin entries) × Fin w) :
    (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x tape) p =
      (frame F boxes entry arena stride gap desc g digits).eval x p :=
  PackedHistoryCircuit.Retained.lift_eval _ x tape p

/-- The saved-history input bus requires no further gates for the finite field words. -/
theorem liveFrame_size :
    (liveFrame (H:=H) F boxes entry arena stride gap desc g digits).size =
      (frame F boxes entry arena stride gap desc g digits).size :=
  PackedHistoryCircuit.Retained.lift_size _

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sid : N.Site ↪ Fin a) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    {x : σ → Bool} (physical : Represents N cell aux sid edge port F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (host : Fin entries → N.Site) (sites : ∀ i, entry i=sid (host i)) (live : Fin A → P)
    (head origin : ℕ) (before placed mem : ℕ → ℕ)
local notation "pl" => RoutingOutputs.privateLayout head origin m C entries desc gap

include physical code fit sites in
/-- The finite emitter's original-site word agrees with the physical RAM reader,
including the global placement row and the absolute receiving-bank address. -/
theorem pointer_runtime (tape : H → Bool)
    (geo : RoutingOutputs.Image F (sid ∘ host) (port ∘ live) x origin before)
    (image : (pl).Image before entries placed) (bounds : (pl).Fits w before)
    (i : Fin entries) (ptr : mem (head+64)=(pl).raw)
    (row : Directory.ISA.placement mem (pl).raw i=Directory.ISA.placement placed (pl).raw i)
    (receive : mem (mem (head+72)+2*(cell (host i)).val+1)=arena+stride*(cell (host i)).val)
    (room : opaqueFrameSlot mem head i < 2^w) :
    value (fun b => (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x tape)
      (pointerField g digits i,b))=opaqueFrameSlot mem head i := by
  simpa only [liveFrame_eval,frame,Frame.select_eval,transpose,pointerField,SignedFields.pointer_bits,
    SignedFields.pointers,Frame.subst_eval] using
    OpaqueSlots.fromBank_runtime F N cell aux sid edge port physical code fit entry host sites live head origin
      arena stride gap desc before placed mem boxes geo image bounds i ptr row receive room

end CellPacketGeometry.History.Native.FiniteFields

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords VPVNP.BurstRAM RoutingISA CellPacket
open Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s : Shape} {n C d k w t J : ℕ} {Z H R B : Type} [Fintype Z] [Fintype H] [Fintype R] [Fintype B]
    (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
    (boxes : Fin s.sites → List (Source.Box (Fin J)))
    (old : Frame (Z ⊕ H) (FrozenTape.Pins R B t))
    (entry : Fin J → Fin s.sites) (arena stride gap desc g digits : ℕ) (valid : Z)
    (z : Z → Bool) (saved : H → Bool)

local notation3 (prettyPrint := false) "src" => liveFrame (H:=H) F boxes entry arena stride gap desc g digits
local notation3 (prettyPrint := false) "feed" => Terminal.feeds (s:=s) F occupied portUsed boxes old src valid
local notation3 (prettyPrint := false) "args" => (feed).arguments (Sum.elim z saved)
local notation3 (prettyPrint := false) "slot" => fun j : Fin J => value (fun b => (frame F boxes entry arena stride gap desc g digits).eval z (pointerField g digits j,b))

variable {a : ℕ} {I : Type} (T : LiveWords.Template (Spare.Field C g digits (Fin J)) I (Fin J) a (C+1))
    (read : Fin a → I → ℕ)
local notation3 (prettyPrint := false) "ref" => (fun j : Fin J => Sum.inl (Sum.inr j) : Fin J → T.Fields)

/-- The dynamic input read by each opaque reference is the actual finite-field
pointer selected by the address circuit. This identity includes zero and
does not require the factor body at this key to pass its later checks. -/
theorem sourcePointer (i : Fin J) : T.arguments args read (ref i) = slot i := by
  apply congrArg value
  funext b
  exact liveFrame_eval F boxes entry arena stride gap desc g digits z saved (pointerField g digits i,b)


open CellAddressPhysical CellAddresses RoutingOutputs

variable {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sid : N.Site ↪ Fin s.sites)
    (edge : N.Edge ↪ Fin s.edges) (port : P ↪ Fin n) (physical : Represents N cell aux sid edge port F z)
    (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (host : Fin J → N.Site) (sites : ∀ i, entry i=sid (host i)) (live : Fin ports → P)
    (head origin : ℕ) (before placed mem : ℕ → ℕ)
local notation3 (prettyPrint := false) "layout" => privateLayout head origin s.edges C J desc gap

include physical code fit sites in
/-- The opaque reference in the emitted directory points to the address actually read
by the native receiver, including its physical cell bank and original row offset. -/
theorem sourcePointer_runtime (i : Fin J)
    (geo : Image F (sid ∘ host) (port ∘ live) z origin before)
    (image : (layout).Image before J placed) (bounds : (layout).Fits w before)
    (ptr : mem (head+64)=(layout).raw)
    (row : Directory.ISA.placement mem (layout).raw i=Directory.ISA.placement placed (layout).raw i)
    (receive : mem (mem (head+72)+2*(cell (host i)).val+1)=arena+stride*(cell (host i)).val)
    (room : opaqueFrameSlot mem head i < 2^w) :
    T.arguments args read (ref i) = opaqueFrameSlot mem head i := by
  have actual := pointer_runtime F boxes entry arena stride gap desc g digits N cell aux sid edge port
    physical code fit host sites live head origin before placed mem saved geo image bounds i ptr row receive room
  have reported := sourcePointer F occupied portUsed boxes old entry arena stride gap desc g digits valid z saved T read i
  exact reported.trans ((congrArg (ParseBatchSort.value (w:=w))
    (funext (fun bit => (liveFrame_eval F boxes entry arena stride gap desc g digits z saved (pointerField g digits i,bit)).symm))).trans actual)

end CellPacketGeometry.History.Native.FiniteFields

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSelectedPreRead

/-! # Exact sparse program image on every selected physical epoch input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape EnrichedOuter ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

private theorem endpoints_at_names {D l d V E w : ℕ} {P K B : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) l) (p' : PlacedPack D P bits K (Cube D) d)
    (dir : Directory p V E) (dir' : Directory p' V E) (level : l = d) (hp : HEq p p') (hd : HEq dir dir')
    (y : WorkWords.SavedPins B V E w → Bool)
    (ready : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (fun z => y (.inr (.inr z))))
    (live : ∀ i, y (.inl i) = true ↔ i ∈ Set.range dir.cables) :
    PublicEndpoints.Represents p'.pack.layout dir'.sites dir'.cables dir'.dummy (fun z => y (.inr (.inr z))) ∧
      ∀ i, y (.inl i) = true ↔ i ∈ Set.range dir'.cables := by
  subst d
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hd
  exact ⟨ready,live⟩

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
    (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

local notation3 "comp" => C.atLevel t ht
local notation3 (prettyPrint := false) "W" => (comp).widthPre rfl ports fit
local notation3 (prettyPrint := false) "input" => fun z : Fin (fan S) × Boundary.OuterWidthPins S start (boundaryShape S start) w t => x (z.1,.inl z.2)
local notation3 "shape₀" => boundaryShape S start t
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "outFmt" => ProgramSchemas.stage S start w base t 0
local notation3 "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

/-- The checked subdividing gate output contains exactly the raw route's occupied hops
and its true new endpoint rows. This identifies the actual leaf with its public source
before the private-program transport at that same leaf. -/
theorem pre_names (geometry : ∀ i, (fun j => x (i,.inl (.inl j))) = (c i).val.words) (i : Fin (fan S)) :
    let p := (c i).val.pack
    let route := routes deep ht c i
    let names := (c i).val.rows.siteRoutes route S.radius
    let y := fun z => (W).eval input (i,.inl z)
    PublicEndpoints.Represents (route.subdivided S.radius).layout names.site names.edge
      (RouteRows.stripeDummy p route (c i).val.rows (c i).val.dummy) (fun z => y (.inr (.inr z))) ∧
      ∀ j, y (.inl j) = true ↔ j ∈ Set.range names.edge := by
  intro p route names y
  let a := (comp).input c
  let z := (a.flat i).val
  have childEq : (fun j : Fin (fan S) × Boundary.Pins S start (boundaryShape S start) w t =>
      x (j.1,.inl (.inl j.2))) = childWords c := funext fun j => congrFun (geometry j.1) j.2
  have same : y = z.words := by
    funext j
    have hj := (comp).widthPre_geo rfl ports fit (fun u v => x (u,.inl v)) i j
    exact hj.trans ((congrArg (fun f => (comp).pre.eval f (i,j)) childEq).trans (congrFun (a.initialWords i) j))
  let original := RouteRows.initialDirectory p route (c i).val.rows (c i).val.dummy S.radius_pos
  have loc := RouteRows.actual_initial S.radius_pos z.placed (a.initialSites i) p route
    (S.start_level (offset S start t)) (a.originalPack i) (a.originalRoutes i)
  have chk := endpoints_at_names z.placed (route.initialPlacedPack S.radius_pos) z.names original
    (S.start_level (offset S start t)) loc (a.names i) z.words
    (a.flat i).property.reads.geometry.names (a.flat i).property.reads.present
  rw [same]; exact chk

variable (port : Port (fan S) P t ↪ Fin (portSlots S start t 0))
    (seedNum : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
local notation3 (prettyPrint := false) "privateRows" => (comp).program.privateSiteRows port seedNum

/-- Every real named child at the first inner stage receives the complete executable
row sequence of its genuine installed program, with no geometry-specific tape input. -/
theorem tapePre_image (i : Fin (fan S))
    (geometry : ∀ j, (fun z => x (j,.inl (.inl z))) = (c j).val.words)
    (widths : ∀ v b, value (fun j => x (i,.inl (.inr ((c i).val.rows.site v,b,j)))) =
      if b then (old i v).program.size else (old i v).program.work)
    (previous : (Fmt).schema.Image (fun z => x (i,.inr z)) ((c i).val.rows.site.trans Fin.valEmbedding)
      (fun v => (old i v).program))
    (portOK : ports.Reads (c i).val.pack.layout (c i).val.rows.site port)
    (widthFit : ∀ j, ports.width j < 2^w) (one : 1 < 2^w)
    (oldFit : ∀ v, incoming (c i).val.pack.layout v < 2^w)
    (newFit : ∀ z, incoming ((routes deep ht c i).subdivided S.radius).layout z < 2^w)
    (room : ∀ v, (old i v).program.size + incoming ((routes deep ht c i).subdivided S.radius).layout (.inl v) < 2^w) :
    (outFmt).schema.Image (fun z => (tapePre C base t ht ports fit).eval x (i,.inr z))
      ((((comp).epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => ((comp).epoch.installedPrivatePrograms privateRows c old i v).program) := by
  let row := (c i).val.rows
  let rt := routes deep ht c i
  let p := (c i).val.pack
  let next := row.siteRoutes rt S.radius
  let raw := priorEndpoints (S := S) (start := start) (w := w) t
  have original : PublicEndpoints.Represents p.layout row.site row.edge (c i).val.dummy
      (fun z => x (i,.inl (.inl (raw z)))) := by
    have read : (fun z => x (i,.inl (.inl (raw z)))) =
        (fun z => (c i).val.words (.inr (.inr z))) := funext fun z => congrFun (geometry i) (raw z)
    rw [read]
    exact (c i).property.ready.names
  obtain ⟨endpoints,alive⟩ := pre_names C base t ht ports fit c x geometry i
  have img := PrepBatch.batch_image (B := leafB) (extra := interiors S) (s := shape₀) Fmt raw ports fit W x i
    p.layout (rt.routes S.radius) row (Rows.route_interior_le rt S.radius) port (c i).val.dummy
    (RouteRows.stripeDummy p rt row (c i).val.dummy) (old i)
    original endpoints alive portOK widthFit (Subdivision.Gates.siteRoutes_length rt S.radius) widths previous oldFit newFit room one
  exact (comp).installedTape_image privateRows c old i rfl (outFmt).schema
    (fun z => (tapePre C base t ht ports fit).eval x (i,.inr z)) img

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSelected

/-! # The physical width compiler for the entire selected processor schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (C : Compiled bits deep budget cap w) (p : WorkWords.Ports np) (port : P ↪ Fin np)
variable (ranges : WidthRanges S start T w)
variable (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
variable (number : e.Entry → ℕ) (B : ℕ)

/-- The static exterior header and the true expanded budget on a state reached by the
outer recursion. -/
def WidthInvariant (t : ℕ)
    (a : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t) (pr : Site.Programs a.val.pack.layout) : Prop :=
  (p.outer S start t).Reads a.val.pack.layout a.val.rows.site (privatePorts S port t) ∧
    SiteCap a.val.route pr.bankFields true (S.publicProgramFactor^t*B)

/-- Every wrapped selected node has the required root readback and propagates the outer
invariant. A single word bound at the full horizon pays for all internal depth budgets. -/
theorem widthFrames_innerReads (small : (PortTable.mk np port p).Widths bits w)
    (room : 2*(S.publicProgramFactor^T*B) < 2^w) :
    (C.widthFrames p ranges).InnerReads (C.privateSiteRows port seeds) number
      (WidthInvariant (S := S) (bits := bits) (budget := budget) (start := start) (w := w) p port B) := by
  intro t ht c old y child q
  let A := C.atLevel t ht
  let childB := S.publicProgramFactor^t*B
  let stageB := widthBudget S childB
  have childCaps (i) : SiteCap (c i).val.route (old i).bankFields true childB := (child i).1.2
  have childPort (i) : (p.outer S start t).Reads (c i).val.pack.layout (c i).val.rows.site
      (privatePorts S port t) := (child i).1.1
  have hB : 0 < childB :=
    (Nat.add_pos_left (by decide : 0<1) _).trans_le (childCaps ⟨0,pow_pos S.positiveFanIn _⟩ 1)
  have fits (j) (hj : j ≤ S.rounds) : 2*stageB j < 2^w :=
    (Nat.mul_le_mul_left 2 (widthBudget_horizon S B ht hj)).trans_lt room
  have leafFits : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*childB < 2^w := by
    have h := fits 0 (Nat.zero_le _)
    simp only [stageB,widthBudget,pow_zero,one_mul] at h
    omega
  have leafBound : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*childB ≤ stageB 0 := by
    simp only [stageB,widthBudget,pow_zero,one_mul,le_refl]
  have read := A.widthInner_read (header := p.outer S start t) (port := privatePorts S port t)
    (seedNum := seeds t) (number := number) (hv := rfl) (fit0 := ranges.initial t ht)
    (rect := width_rectangle S deep ht) (fits := ranges.successor t ht) (c := c) (old := old) (y := y)
    (bound := stageB) (B := childB) (p.outer_widths port S start small t) (fun i => (child i).2)
    childPort childCaps leafBound leafFits (fun i => widthBudget_pos S hB i.val)
    (widthBudget_step S childB) (fun i => fits _ i.isLt) q
  refine ⟨⟨?_,?_⟩,⟨read.geometry,read.widths⟩⟩
  · exact A.widthReturn_ports c q _ _ read.ports
  · have bound := A.epoch.privatePrograms_bankCap (C.privateSiteRows port seeds t ht)
      number c old true childB childCaps q
    simpa only [childB,pow_succ',Nat.mul_assoc] using bound

variable {σ : Type} [Fintype σ]
    (base : Frame σ (Boundary.OuterWidthPins S start (boundaryShape S start) w 0)) (x : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (old : Site.Programs seed.val.pack.layout)

/-- Evaluating the literal width-bearing selected tree computes the geometry and the
work or complete extent of every actual terminal site program, with zero in every hole. -/
theorem terminal_widths (small : (PortTable.mk np port p).Widths bits w)
    (room : 2*(S.publicProgramFactor^T*B) < 2^w)
    (basePorts : p.Reads seed.val.pack.layout seed.val.rows.site port)
    (baseCap : SiteCap seed.val.route old.bankFields true B)
    (baseRead : Boundary.WidthReads seed.val old (base.eval x))
    (q : (packHistory seed C.machine.epoch T).Index) :
    let a := ((packHistory seed C.machine.epoch T).term q).val
    let y := output (C.widthFrames p ranges).steps T le_rfl (repeatLeaf (fan S) base T) x
      (C.machine.packBits seed T le_rfl q)
    y ∘ Sum.inl = a.words ∧ ∀ b, WorkWords.Covers a.rows.flatten.site
      (fun v => let pr := (C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) number seed old q v).program
                if b then pr.size else pr.work) (assignedColumn b) y := by
  let inv := WidthInvariant (S := S) (bits := bits) (budget := budget) (start := start) (w := w) p port B
  have first : inv 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x) :=
    ⟨⟨basePorts,by simpa only [pow_zero,one_mul] using baseCap⟩,baseRead⟩
  exact (C.widthFrames p ranges).terminal_read (C.privateSiteRows port seeds) number inv base x seed old first
    (C.widthFrames_innerReads p port ranges seeds number B small room) q

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end
