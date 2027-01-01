module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0524B
public import OAI.Computability.BorderVNP.PlaneProof.S0482B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedPrefixInputs

/-! # Issued physical inputs on every bare and supported native tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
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
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val

/-- Reindex a physical receipt from each original issued report tuple to all
chronological pre-call tuples. The dependent carrier may refer to the team
states, returned RAM, complete report tape and any source produced there. -/
noncomputable def PreparedHistoryDecoder.issuedInputs (Data : Bare → Sort*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (z : Bare) : Data z :=
  (Equiv.piCongrLeft' Data decode).symm assembled z

/-- The construction retains the source value and its dependent physical
witnesses at the exact inverse image of the issued fields. -/
theorem PreparedHistoryDecoder.issuedInputs_symm (Data : Bare → Sort*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (f : Issued) :
    decoder.issuedInputs routed Data assembled ((decode).symm f)=assembled f :=
  congrFun ((Equiv.piCongrLeft' Data decode).apply_symm_apply assembled) f

variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) node.start.bank node.memory node.pins node.used limit)
local notation3 (prettyPrint := false) "forget" =>
  PinStart.positivePrefixes U (fun x => PinStart.preCallSupport_iff (id:=id) U x.val x.property)
    (supportedTeam id B limit burst privateSize next) (supportedTeam_start id B limit burst privateSize next)
local notation3 (prettyPrint := false) "rest" f =>
  (decoder.supported limit burst privateSize next Route Report routed).val.symm f

/-- The same physical construction on the supported team tuple agrees with the
bare source even when its dependent state or ownership table varies with the
returned pins and report guesses. -/
theorem PreparedHistoryDecoder.issuedInputs_supported (Data : Bare → Type*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (f : Issued) :
    (⟨forget (rest f),decoder.issuedInputs routed Data assembled (forget (rest f))⟩ : Sigma Data) =
      ⟨(decode).symm f,assembled f⟩ := by
  rw [PreparedHistoryDecoder.supported_bare_symm gen id G pub reg pin L headerWidth code args fixed hw size base fit B routed decoder limit burst privateSize next f]
  exact congrArg (Sigma.mk ((decode).symm f)) (decoder.issuedInputs_symm routed Data assembled f)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentTaskDirectoryRoom

/-! # Typed task-builder windows at the actual returned stable bucket memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SignedTaskArena TypedTaskBuilder DiagonalTallyAllocation
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0480B (before_order)

variable {w u v k team frame offsets ctl : ℕ} {a : SignedTaskArena.Layout} {f : Layout} {m : Memory w}
    {fit : f.Fits w (readings m)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f m fit cells)
local notation "old" => readings m
local notation "nowMem" => readings e.output
local notation "task" => a.tasks team frame offsets ctl

/-- Physical marker and supply bounds before native fragment emission. The
signed allocation locates the descriptor inverse rows below the receiving bank
and the report-tail counts above the fragment arena. -/
structure TaskSourceGeometry (a : SignedTaskArena.Layout) (frame offsets ctl : ℕ) (mem : ℕ → ℕ)
    (team : Option ℕ := none) : Prop where
  banks : frame+112 ≤ a.cube.hostDirectory
  offsetsLow : frame+112 ≤ offsets
  offsetsEnd : offsets+2*a.cube.cables+a.cube.cells ≤ ctl
  inverseEnd : a.p.sorted+2*a.p.padded ≤ a.cube.cellBank
  inverseControl : ctl+37 ≤ a.p.sorted ∨ a.p.sorted+2*a.p.padded ≤ ctl
  markers : a.cube.cells ≤ a.p.stops ∧ a.p.stops+a.cube.cells ≤ a.p.padded
  ranks : ∀ c < a.cube.cells, mem (a.p.sorted+a.p.padded+c)<a.p.padded ∧
    mem (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded
  /-- The sparse emitter overwrites one low word at `ctl+29`. A
  team-specific bound is valid whenever its physical owner table survives
  that write. A uniform bound works for any placement of the controller. -/
  extents :
    let fits := fun c => mem (offsets+2*a.cube.cables+c)+mem (a.before.tailWidths+c) ≤ a.cube.cellStride
    let allFit := ∀ c<a.cube.cells, fits c
    match team with
    | none => allFit
    | some u => allFit ∨
        ((∀ c<a.cube.cells, a.cube.hostDirectory+2*c ≠ ctl+29) ∧
          ∀ c<a.cube.cells, mem (a.cube.hostDirectory+2*c)=u → fits c)

/-- A source with a bound on every cell also bounds each team's owned cells. -/
theorem TaskSourceGeometry.atTeam {mem : ℕ → ℕ} (g : TaskSourceGeometry a frame offsets ctl mem) (t : ℕ) :
    TaskSourceGeometry a frame offsets ctl mem (some t) :=
  ⟨g.banks,g.offsetsLow,g.offsetsEnd,g.inverseEnd,g.inverseControl,g.markers,g.ranks,Or.inl g.extents⟩

/-- A true marker/supply geometry and the signed arena's single address ceiling
give every field of the native task-builder room certificate on the actual
returned bucket memory. -/
theorem SparseEmission.task_room_owned (control : f.control=ctl) (place : a.SparsePlacement frame ctl)
    (g : TaskSourceGeometry a frame offsets ctl old (some team)) (high : a.endAddress w u v k < 2^w) :
    (task).Room nowMem w := by
  have before := place.beforeControl
  have banks := place.beforeBank
  have host := a.open_table_order.2.1
  have cellsCap : a.cube.cells ≤ a.before.bound.cells := place.cells
  have first := place.primary
  have offLo := g.offsetsLow
  have offEnd := g.offsetsEnd
  have invEnd := g.inverseEnd
  obtain ⟨lowStop,stopFrag,_,_,_,_⟩ := a.sparse_order place.cells
  have frags : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have tailBase : a.before.tailWidths=a.fragments.limit := rfl
  have tailStop : a.before.tailWidths+a.cube.cells ≤ a.before.limit := by
    obtain ⟨_,_,_,_,_,_,_,_⟩ := before_order a.before
    change a.before.start+a.cube.cells ≤ a.before.limit
    have first : a.before.start+a.before.bound.cells=a.before.supplement := rfl
    omega
  have low (a₀ : ℕ) (ne : a₀≠ctl+29) (hi : a₀<a.cube.cellBank) : (nowMem) a₀ = old a₀ :=
    e.original _ (control ▸ ne) (.inl (hi.trans_le (lowStop.trans stopFrag)))
  have rank (c : ℕ) (hc : c<a.cube.cells) : (nowMem) (a.p.sorted+a.p.padded+c)<a.p.padded ∧
      (nowMem) (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded := by
    have mk := g.markers
    have separate := g.inverseControl
    rw [low _ (by omega) (by omega),low _ (by omega) (by omega)]
    exact g.ranks c hc
  have ext (c : ℕ) (hc : c<a.cube.cells) (belongs : (task).owner nowMem c=team) :
      (nowMem) (offsets+2*a.cube.cables+c)+(nowMem) (a.before.tailWidths+c) ≤ a.before.limit := by
    rw [low _ (by omega) (by omega),e.original _ (by rw [control]; omega) (.inr (by omega))]
    have size : old (offsets+2*a.cube.cables+c)+old (a.before.tailWidths+c) ≤ a.cube.cellStride := by
      obtain allFit | ⟨separate,ownedFit⟩ := g.extents
      · exact allFit c hc
      · apply ownedFit c hc
        change (nowMem) (a.cube.hostDirectory+2*c)=team at belongs
        rw [low _ (separate c hc) (by omega)] at belongs
        exact belongs
    have single := Nat.mul_le_mul_right a.cube.cellStride (show 1 ≤ a.cube.cells by omega)
    rw [Nat.one_mul] at single
    change a.cube.cellBank+a.cube.cells*a.cube.cellStride ≤ a.fragments.start at stopFrag
    omega
  have inputs : (task).InputBounds nowMem a.before.limit := by
    refine ⟨?_,?_,?_,g.markers,rank,ext⟩
    · change frame+112 ≤ _ ∧ ctl+28 ≤ _; omega
    · change a.cube.hostDirectory+2*a.cube.cells ≤ _ ∧ offsets+2*a.cube.cables+a.cube.cells ≤ _ ∧
        a.before.tailWidths+a.cube.cells ≤ _ ∧ a.p.sorted+2*a.p.padded ≤ _
      omega
    · change frame+112 ≤ a.cube.hostDirectory ∧ frame+112 ≤ offsets ∧ frame+112 ≤ a.before.tailWidths ∧ frame+112 ≤ a.p.sorted
      have := g.banks; omega
  have endFit : a.after.start < 2^w := by
    have last : a.after.start ≤ a.after.localBase := by rw [AfterTasks.localBase,a.after.footprint]; omega
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,DiagonalResidueRAM.gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits] at high
    omega
  exact windows_room task nowMem a.before.limit a.p.scratchStride a.p.burstStride w inputs endFit

/-- The original fully bounded source can likewise be used at any team. -/
theorem SparseEmission.task_room (control : f.control=ctl) (place : a.SparsePlacement frame ctl)
    (g : TaskSourceGeometry a frame offsets ctl old) (high : a.endAddress w u v k < 2^w) :
    (task).Room nowMem w :=
  e.task_room_owned control place (g.atTeam team) high

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDecodedOwnerTables

/-! # The controller's returned owner table on every recovered positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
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
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

open CellDispatch

/-- Transfer each complete owner table read from the physical route's final argument RAM
to the exact supported returned prefix used by the private compiler. This preserves the count,
global numbering and every owned or unowned control row, including empty rows. -/
theorem PreparedHistoryDecoder.supported_owner_tables
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (C : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (C q) → Fin (R+1))
    (baseWord : (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) →
      Fin (R+1) → ℕ)
    (sourceRows : ∀ i q v claim (rows : Report i q v) u,
      let source := (routed i q claim).symm ⟨v,rows⟩
      OwnerTable (pub u) (source.2.2 u).val.2.2 ⟨u.val,baseWord ⟨i,q,v,claim,rows⟩ u,C q⟩
        (PositiveTeam.ownerWord (owner q v))) :
    let team := supportedTeam id B limit burst room next
    let prep := (decoder.supported limit burst room next Route Report routed).val
    ∀ (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) u,
      let z := prep.symm f
      OwnerTable (team z.1 u).pub ((team z.1 u).postMemory (z.2 u)) ⟨u.val,baseWord f u,C f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)) := by
  intro team prep f u
  obtain ⟨i,q,v,claim,rows⟩ := f
  let z := prep.symm ⟨i,q,v,claim,rows⟩
  have cut := (decoder.supported limit burst room next Route Report routed).property i q v claim rows
  have finalMemory := congrArg Prod.snd (congrArg Prod.snd ((cut.2 u).1))
  change OwnerTable (pub u) (z.2 u).2.val.2.2 _ _
  rw [finalMemory]
  exact sourceRows i q v claim rows u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
