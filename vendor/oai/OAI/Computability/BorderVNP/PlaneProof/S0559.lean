module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0550
public import OAI.Computability.BorderVNP.PlaneProof.S0518B
public import OAI.Computability.BorderVNP.PlaneProof.S0523B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedPinExecution

/-! # The signed column from the booted machine, issued cells and protected finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ChosenReader

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots JointHeader
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.CellDispatch CellMacro.Generator
open VPVNP.BurstRAM BorderVNP.Cube Physical NativeAssignments Packing.BottomReports Packing.CellAddresses DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000

variable {F : Type} [Field F] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity F D m}
    {aux : ι → F} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField G aux q k s ord} {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w pin exp : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
    {t link inner : ℕ} {Edge : Type} {cn cd cb ch cK cs width reserve cap : ℕ}
    (id : TableEntry cn cb ch cK cs → ℕ)
    (wire : Wiring R r t ((pairedTableParameters (k+1) s+2)*pin) link inner (k+1) Edge)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (limit burst : ℕ) (privateSize : TeamScales.width (k+1) (1/2) ≤ burst)

local notation "I" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation "dim" => pairedTableParameters (k+1) s + Fintype.card (G.Entry ⊕ ι)

variable {P Hist : Type} [Fintype P] [Fintype Hist] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ}
    (B : ∀ h,CoreDirectory (N h) cn cd (blocks h) cb ch cK R)
    (port : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Ports bits)
    (observed : ∀ h, Fin (B h).siteRows → ℕ) (original : ∀ h, Fin (B h).cells → List Bundle)
    (shape : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (h : Hist) → (B h).Route cs → Fin (R+1) → ReportLayout)
    (rows : ∀ i h v, ReceivedRows (shape i h v) (B h).cells)
    (owner : ∀ h, (B h).Route cs → Fin (B h).cells → Fin (R+1))
    (owned : ∀ i h v u (a : Fin ((rows i h v).cells u).length), owner h v ((rows i h v).order ⟨u,a⟩)=u)
    (siteOwner : ∀ h x, observed h ((B h).siteID x)=((B h).cell x).val)
    (legal : ∀ h x, ((B h).programs x).birth.Local ∧ ((B h).programs x).program.Schema ∧
      ((B h).programs x).program.RelativeBoxes ∧ ((B h).programs x).program.SignFree)
    {Term : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Hist → Type} [∀ i h, Fintype (Term i h)]
    (decode : ∀ i h, {v : (B h).Route cs × (B h).Bank // (B h).Guard (port i) v} ≃ Term i h)
    (assigned : ∀ i, (Σ h,Term i h) → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)
    (fields : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (h : Hist) → (B h).Route cs × (B h).Bank →
      PositiveFields reserve cn cd cap (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) width)
    (j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r))

local notation3 (prettyPrint := false) "live" => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "reported" => CoreDirectory.Proposals B shape rows
local notation3 (prettyPrint := false) "fType" => PreparedFields I Hist (Fin ((R+1)*dim*width) → Bool) (fun h => (B h).Route cs) reported
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock (k+1))

/-- Every value on the left is an execution of the original fixed program on
this live pin and exterior wiring. The inputs on the right of the construction
are the actual reached pre-call directories and protected canonical finishes.
The packet decoder need only invert the guarded source at a single public
history. Complete exterior bijectivity, all private signs and the live reader
image are supplied by the physical execution in this construction. -/
noncomputable def executionOfIssuedCells
    (boot : (x : {z // PositiveExterior wire args live w z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub reg args live x.val u)
    (used : ∀ x u,(boot x u).used≤limit) :
    let active := PinStart.preCallSupport (fun z u => (boot z u).start) id
    ∀ next : (x : {ext // PositiveExterior wire args live w ext ∧ active ext}) → (u : Fin (R+1)) →
      let a := boot ⟨x.val,x.property.1⟩ u
      PositiveContinuation id SparseExterior.driver (k+1) (pub u) mac a.start.bank a.memory a.pins a.used limit,
    let S := BootedPinStart.supportedTeam id boot limit burst privateSize next
    ∀ (prep : JointBeforeCells S ≃ fType) (base : fType → Fin (R+1) → ℕ)
      (table : ∀ (f : fType) u, let p := prep.symm f
        OwnerTable (S p.1 u).pub ((S p.1 u).postMemory (p.2 u)) ⟨u.val,base f u,(B f.2.1).cells⟩
          (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)))
      (issued : ∀ f, CoreDirectory.Issued B port observed original shape rows S prep f),
    let actual := CoreDirectory.preparedRoutedRows B port observed original shape rows S prep owner owned base table issued
    (∀ i h v (ok : (B h).Guard (port i) v), let A := (actual i h v).candidate
      ∃ H : A.Completion (fields i h v), Nonempty (reader.CompletedPacket wire A H i live) ∧
        ∀ c, ∑ u,H.rows u c=∑ u,DiagonalTallyRAM.tallyRow ((assigned i ⟨h,decode i h ⟨v,ok⟩⟩).numberScalars
          (Fintype.equivFin (G.Entry ⊕ ι))) u c) →
    reader.WiredPinExecution id SparseExterior.driver wire args mac pub reg limit burst (fun i => Σ h,Term i h) assigned j := by
  intro active next S prep base table issued actual returned
  let sizes := fun h c => externalBase (N h) (B h).cell c (placedSize (N h) (B h).programs)
  let count := fun h => (B h).cells
  let room := CoreDirectory.issuedWidths B port observed original shape rows S prep owner owned base table issued
  let joined := PreparedOwned.join S prep count owner base table
  let banks := PreparedOwned.bank S prep count owner base table sizes room
  let guarded := fun i h => (B h).Guard (symbols:=cs) (port i)
  have sound := fun i h v => CoreDirectory.preparedRoutedSound B port observed original shape rows S prep
    owner owned base table issued i h v (siteOwner h) (legal h)
  choose H evidence using returned
  apply reader.executionOfBoots id SparseExterior.driver wire pub reg args limit burst privateSize _ assigned j boot next used joined
  exact NativeColumnFiber.ofCompletedPackets reader S joined prep banks actual fields guarded sound H decode assigned wire j
    (fun i h v ok => (evidence i h v ok).1.some) (fun i h v ok => (evidence i h v ok).2)

end Diagonal.ChosenReader

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedDispatch

/-! # Native issuance through the positive scheduler's actual dispatch table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)

variable {dims digits k w : ℕ} {id : TableEntry cn cb ch cK sym → ℕ}
    (S : X → Fin (R+1) → PositiveTeam id SparseExterior.driver k w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))

local notation3 (prettyPrint := false) "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
  (fun q => (B q).Route sym) (Proposals B shape received)


open RoutingISA.CompactMachine VPVNP.BurstRAM
variable (f : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
    (fun q => (B q).Route sym) (Proposals B shape received))
local notation3 (prettyPrint := false) "access" => prep.symm f
local notation3 (prettyPrint := false) "net" => N f.2.1
local notation3 (prettyPrint := false) "core" => B f.2.1
local notation3 (prettyPrint := false) "rr" => received f.1 f.2.1 f.2.2.1
local notation3 (prettyPrint := false) "native" => order(f.1,f.2.1,f.2.2.1,(fun _ _ => false)) f.2.2.2.2
local notation3 (prettyPrint := false) "actualCall" =>
  (rr).sourceCall net (core).cell (core).siteID (core).edgeID (core).portID (core).programs (core).owners (core).slot
    (pin f.1) (reported f.2.1) (bundles f.2.1) f.2.2.1.val (fun _ _ => false) native
/-- The real sparse cell read on the chosen issuing team identifies the native
zero-bank call at its compact ordinal. The dispatcher checks the reached owner
before consulting the source's logical field. -/
noncomputable def issuedFromDispatch
    (who : Fin (core).cells → Fin (R+1))
    (owned : ∀ u (i : Fin ((rr).cells u).length), who ((rr).order ⟨u,i⟩)=u)
    (published : Fin (R+1) → ℕ → CellInput) (base : Fin (R+1) → ℕ)
    (table : ∀ u,OwnerTable (S (access).1 u).pub ((S (access).1 u).postMemory ((access).2 u))
      ⟨u.val,base u,(core).cells⟩ (PositiveTeam.ownerWord who))
    (read : ∀ u, let p := (access).2 u
      let T := S (access).1 u
      let row := Frame.ofMemory T.pub (T.postMemory p)
      ∀ c<row.count,readings (T.postMemory p) (row.address c)=row.team → (T.generated p).cell c=published u c)
    (seen : ∀ u (i : Fin ((rr).cells u).length), published u ((rr).order ⟨u,i⟩).val=actualCall u i) :
    Issued B pin reported bundles shape received S prep f := by
  apply ReceivedRows.NativeCallInputs.ofSourceCall
  intro u i
  let c := (rr).order ⟨u,i⟩
  let row := Frame.ofMemory (S (access).1 u).pub ((S (access).1 u).postMemory ((access).2 u))
  have frame : row=⟨u.val,base u,(core).cells⟩ := (table u).frame
  have size : c.val<row.count := by rw [frame]; exact c.isLt
  have tag := (table u).atRow c.val c.isLt
  have whoAt : who c=u := owned u i
  rw [PositiveTeam.ownerWord,dite_eq_left c.isLt,whoAt] at tag
  have owner : readings ((S (access).1 u).postMemory ((access).2 u)) (row.address c.val)=row.team := by
    rw [frame]
    exact tag
  exact (read u c.val size owner).trans (seen u i)

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedFactFamily

/-! # The native source family retained together with its issued facts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)



set_option maxHeartbeats 1200000 in
/-- Select the booted native source from the same original packet that retains
the owner and placement evidence. This family is available before continuing. -/
noncomputable def PreparedHistoryDecoder.issuedNativeFamily
    (record : Issued → (z : Bare) → Inputs(z) → Type*)
    (packet : ∀ f : Issued, Σ native : Inputs(front(f)), record f (front(f)) native) : NativeSources id B :=
  let data := fun (z : Bare) (ss : Inputs(z)) => record (decoder.issuedEquiv routed z) z ss
  let make : ∀ f : Issued, Σ ns : Inputs(front(f)), data (front(f)) ns := fun f =>
    ⟨(packet f).1,(congrArg (fun g => record g (front(f)) (packet f).1)
      ((decoder.issuedEquiv routed).apply_symm_apply f).symm).mp (packet f).2⟩
  fun x p => (decoder.supportedIssuedSources routed data make x p).1

variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

set_option maxHeartbeats 1400000 in
/-- Recover the simultaneous stored data on the very same native family at
every selected supported positive prefix. -/
noncomputable def PreparedHistoryDecoder.issuedFamilyFacts
    (record : Issued → (z : Bare) → Inputs(z) → Type*)
    (packet : ∀ f : Issued, Σ native : Inputs(front(f)), record f (front(f)) native) (f : Issued) :
    let a := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨a.1.val,a.1.property.1⟩,a.2⟩
    record f z (decoder.issuedNativeFamily routed record packet a.1 a.2) :=
  decoder.supportedIssuedFacts routed limit burst privateSize next record packet f

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
