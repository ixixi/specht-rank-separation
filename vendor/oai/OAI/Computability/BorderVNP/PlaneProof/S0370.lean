module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0361
public import OAI.Computability.BorderVNP.PlaneProof.S0338
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0261
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0359
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0362

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionPayload

/-! # Decoding the actual transmitted words of the cube declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins
variable {a q blocks K h b s : ℕ}

/-- The physical declaration and owner words in the actual shared writer's
input memory. One team suffices because the common scheduler agrees on rows. -/
structure SymbolFrame (g : SharedRows.Layout) (mem : ℕ → ℕ) (blocks K h : ℕ)
    (decl : LengthDeclaration a q) (group : Fin q → Fin (R+1)) : Prop
    extends SharedRows.DeclarationFields g mem blocks K h decl where
  /-- The owner word for every group is the one read by the emitter. -/
  owners : ∀ x : Fin q, mem (g.owners+x.val) = (group x).val

/-- Before validating a selector, the owners are already the exact greedy
assignment on the advertised weights read by the native group schedule. -/
theorem SymbolFrame.of_schedule {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before mem : ℕ → ℕ} {decl : LengthDeclaration a l.groups}
    (result : GroupWeights.ScheduleResult l teams before mem)
    (declared : SharedRows.DeclarationFields g mem blocks K h decl) (aligned : g.owners = teams.owners) :
    SymbolFrame g mem blocks K h decl (fun x => TeamNative.owner teams.r (l.weight before) x.val) :=
  ⟨declared,fun x => aligned ▸ result.owners x.val x.isLt⟩

/-- The actual native group-weight and least-load schedule supplies the owners
of the specific passing packet selector tuple. -/
theorem SymbolFrame.of_greedy {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before mem : ℕ → ℕ} {decl : LengthDeclaration a l.groups} {A : Type*} [Fintype A]
    (result : GroupWeights.ScheduleResult l teams before mem)
    (select : Packet a l.groups blocks → Selector a K h) (pass : passesLengths b s select decl)
    (label : Fin l.cells → Label (a+1) l.groups) (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h decl label recv dataWidth)
    (declared : SharedRows.DeclarationFields g mem blocks K h decl) (aligned : g.owners = teams.owners) :
    SymbolFrame g mem blocks K h decl (greedyOwner teams.r b s label recv dataWidth select) :=
  ⟨declared, fun x => aligned ▸ greedyOwner_stored result select pass label recv dataWidth image x⟩

/-- One raw word per strict unordered pair, read from its lower group's actual
returned memory using the physical scheduler's original width and address. -/
def ReturnedDelivery.receivedRows (f : Delivery) (g : SharedRows.Layout)
    (group : Fin q → Fin (R+1)) (p : Symbols q) : List Bool :=
  receivedWord (H (group p.val.1)).history.val.2.2 (g.view p.val.1 p.val.2)
    (f.row (g.rowIndex p.val.1 p.val.2)).width

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The actual original table row has the declaration's two owners and exact
selector-plus-cut width, and both ordered banks contain its complete raw word. -/
theorem SharedWriters.declaredRows (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (p : Symbols q) :
    let x := p.val.1
    let y := p.val.2
    let row := f.row (g.rowIndex x y)
    let raw := f.receivedRows g group p
    row.first = (group x).val ∧ row.second = (group y).val ∧
    raw.length = SharedRows.reserved blocks K h decl p ∧
    Resident (pairRegion g) (H (group x)).history.val.2.2 (g.view x y) raw ∧
    Resident (pairRegion g) (H (group y)).history.val.2.2 (g.view y x) raw := by
  intro x y row raw
  have ylt : y.val < g.groups := frame.groups ▸ y.isLt
  obtain ⟨first,second,width⟩ := writer.fields anchor p.property ylt
  have fx := first.trans (frame.owners x)
  have fy := second.trans (frame.owners y)
  exact ⟨fx,fy,(receivedWord_length ..).trans (width.trans (frame.toDeclarationFields.width p)),
    writer.pair_resident (group x) (group y) p.property ylt fx fy⟩

/-- The checked selector prefixes and pair declarations force a unique physical
payload for all received RAM words simultaneously. No choice is made per
ordered endpoint. -/
theorem SharedWriters.decode_received (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (selectors : ∀ p : Symbols q, (decodeSelectors a K h (packetVisits blocks decl.1 p).length
      ((f.receivedRows g group p).take (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)))).isSome)
    (declaration : ∀ select : Packet a q blocks → Selector a K h,
      (∀ p : Symbols q, (f.receivedRows g group p).take
        (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)) = commonSelectors select decl.1 p) →
      passesLengths b s select decl) :
    ∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group := by
  apply (sharedWords_iff decl _).mp
  exact ⟨fun p => (writer.declaredRows frame p).2.2.1,selectors,declaration⟩

/-- The two successive inputs to an owned strict-row packet and singleton
scatter are resident at their actual ordered pair address in its team's RAM.
The supplied and singleton words may contain arbitrary private values. -/
theorem SharedWriters.physical_streams (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) :
    let x := p.val.1
    let y := p.val.2
    let u := if high then group y else group x
    let base := if high then g.view y x else g.view x y
    let sel := commonSelectors select decl.1 p
    Resident (pairRegion g) (H u).history.val.2.2 base sel ∧
      Resident (pairRegion g) (H u).history.val.2.2 (base+sel.length)
        (commonCrossings b decl.1 p select supply single) := by
  intro x y u base sel
  let cross := commonCrossings b decl.1 p select supply single
  have resident : Resident (pairRegion g) (H u).history.val.2.2 base (f.receivedRows g group p) := by
    have pair := (writer.declaredRows frame p).2.2.2
    cases high
    · exact pair.1
    · exact pair.2
  have raw : sel++cross = f.receivedRows g group p := by
    rw [show cross = (rowCrossKeys b s select decl.1 p).map (rowCrossValue supply single) from commonCrossings_eq_keys ..]
    exact congrFun emits p
  rw [← raw] at resident
  constructor
  · simpa only [List.length_nil,Nat.add_zero] using
      Resident.slice [] sel cross (by simpa only [List.nil_append] using resident :
        Resident (pairRegion g) (H u).history.val.2.2 base ([]++sel++cross))
  · exact Resident.slice sel cross [] (by simpa only [List.append_nil] using resident)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionAssignedProgram

/-! # Forward routing from the populated pre-scheduler RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

/-- The real scheduler supplies its own image and initialized physical bank. On the
assigned exterior every local slot word then indexes exactly one return of the whole
route, including the two validation stages and every remote data comparison. -/
theorem assigned_route_from_input (u : Fin (R+1)) (ib hb sb dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (before : Memory w)
    (tab : TableLayout) (row : ℕ → TableRow) (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (ordered : tab.Ordered) (fit : tab.RowsFit w row)
    (base : (pub 0).val = tab.frame) (fields : tab.frameFields (readings before)) (records : tab.recordsMatch row (readings before))
    (frame : (G.transferFrame u L.header dst).At (readings pub) (readings before))
    (fitFrame : (G.transferFrame u L.header dst).Fits w (pub 0).val)
    (capacity : ∀ x y, L.header+legLoad al.teamCount (tab.widthMatrix row) x y+
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header dst).capacity)
    (physical : (G.processorFields u pin ext ib hb sb).ContainsInput before)
    (inputBefore : (G.processorFields u pin ext ib hb sb).header.length ≤ tab.records)
    (written : WrittenPlacement tab row before pub D pp lp owner origin stride (G.pinLayout u ib hb sb))
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u ib hb sb) (guess u) before)
    (subBefore : ib+(G.pinLayout u ib hb sb).count ≤ tab.records)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    ∃ mt : Memory w, (∃ log t', Runs pub mac scheduleTable s before log t' mt) ∧
      tab.Image row (readings before) (readings mt) ∧
      let rows := tableRange tab mt
      let team := directoryFrame pub mt 0
      ∃ E : LocalSlots rows pub mt ≃ Returns route pub mac s before, ∀ b,
        (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
        (E b).val.2.2 = tableMemory rows team pub mt (decodeChoices rows team (List.ofFn b)) tab.count ∧
        traceCost (E b).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header dst) +
          256*(1+tab.count+∑ i ∈ Finset.range tab.count, (rows i).incident team) ∧
        ∀ e ∈ (E b).val.1, e.sign = .plus := by
  obtain ⟨log,t',mt,scheduled,_,_,image⟩ := scheduleTable_image pub mac s before tab row al fit base fields records
  change tab.Image row (readings before) (readings mt) at image
  let A := TransferBank.ofScheduled pub u ib hb sb dst teams widths image al ordered base fields frame fitFrame capacity
    physical inputBefore
  have room : (G.processorFields u pin ext ib hb sb).header.length ≤ origin := by
    obtain ⟨_,rec,ws,off,use⟩ := ordered
    have after := written.after
    omega
  have prepared : Pins.SubstitutionAt (G.pinLayout u ib hb sb) (guess u) mt := by
    intro x hx
    have h := image.before_records ordered (by omega : ib+x < tab.records)
    exact (Fin.ext h).trans (sub x hx)
  exact ⟨mt,⟨log,t',scheduled⟩,image,A.assigned_slot_returns teams widths al ordered fit base fields records frame capacity mac s scheduled
    written room guess shared prepared checks⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCellsPost

/-! # Shared state after the finite-field cell stage

The signed validator may admit several private branch strings. Every
returning cell stage leaves the same register bank and the same pair of
chronologically written memory images, so its continuation can read the
original scalar column and frame in their allocated regions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder

variable {w n : ℕ} {F : Type*} [Fintype F]
variable (X : Inputs F) {pub : Arg → Word w} {m : Memory w}

/-- Exact memory image of the signed packet stores followed by the scalar stores. -/
def Inputs.post (mem : Memory w) : Memory w :=
  FiniteScalarBatch.written (TypedBatch.written mem X.tasks X.count) X.rows X.count

/-- Both writes preserve all words below the scratch arena and outside the published call table. -/
theorem post_outside {codec : Codec} (h : Prepared X pub m n codec) {a : ℕ} (below : a<X.layout.scratch)
    (apart : a<X.layout.calls ∨ X.layout.calls+3*X.layout.cells≤a) : X.post m a=m a := by
  unfold Inputs.post
  rw [FiniteScalarBatch.written_below _ _ _ _ (fun j hj => by
    have start := (h.arenas.starts j hj).2.1
    change (X.rows j).task.cell.scratchBase = _ at start
    omega)]
  exact TypedBatch.preserve m X.tasks (i:=0) (Nat.zero_le _) a
    (fun j _ hj => TypedTaskBuilder.below X.layout X.publicMem h.arenas hj below apart)

/-- Any word in a protected source column survives the entire stage. -/
theorem post_source {codec : Codec} (h : Prepared X pub m n codec) {base len i : ℕ}
    (range : X.layout.SourceRange base len) (hi : i<len) : X.post m (base+i)=m (base+i) :=
  post_outside X h (by have := range.end_le; omega) (by rcases range.calls with hl|hr <;> omega)

/-- Every word of the 112-word frame survives the entire stage. -/
theorem post_frame {codec : Codec} (h : Prepared X pub m n codec) {i : ℕ} (hi : i<112) :
    X.post m ((pub 0).val+i)=m ((pub 0).val+i) := by
  rw [h.pointer]
  exact post_outside X h (by have := h.arenas.calls; have := h.room.outputs.1; omega)
    (.inl (by have := h.room.outputs.1; omega))

/-- Erasing only the private events exposes the common terminal registers and memory
of any two actual returning runs, even with different private signs and tapes. -/
theorem same_post {mac : TeamOpcode.Macros w 8} {s es t mt fs z mz}
    (left : Runs pub mac code s m es t mt) (right : Runs pub mac code s m fs z mz) : t=z ∧ mt=mz := by
  obtain ⟨_,a⟩ := left.eraseCalls
  obtain ⟨_,b⟩ := right.eraseCalls
  exact (a.unique_of_deterministic (by decide) b).2

/-- On every returning branch, the literal validator and scalar opcodes perform
exactly the specified chronological writes to the live shared memory. -/
theorem post_memory_for [Field F] (codec : Codec) (h : Prepared X pub m n codec) {s es z mz}
    (r : Runs pub (TeamSiteEvents.macros (library F codec) (CompactMachine.nativeClock n)) code s m es z mz) :
    mz=X.post m := by
  let mac := TeamSiteEvents.macros (w:=w) (library F codec) (CompactMachine.nativeClock n)
  let after := TypedBatch.written m X.tasks X.count
  have frameFit : (pub 0).val+90 < 2^w := by rw [h.pointer]; have := h.room.frame; omega
  have source : (m ((pub 0).val+89)).val = X.layout.tasks := h.pointer ▸ h.fields.outer.2.2.2.2.2.2.1
  have space : X.layout.tasks+7*X.count ≤ 2^w := by
    have count := X.layout.before_le X.publicMem X.layout.cells
    have bound := h.room.tasks
    unfold Inputs.count
    omega
  have rooms (i : ℕ) (hi : i<X.count) : (X.tasks i).callRow+2 < 2^w ∧ (X.tasks i).cell.Room w := by
    refine ⟨?_,task_room X.layout X.publicMem h.room h.arenas hi⟩
    rw [(h.arenas.starts i hi).1,Layout.call]
    have one := (global_spec X.layout X.publicMem hi).1
    have bound := h.room.calls
    omega
  obtain ⟨_,t,entry,_,_⟩ := TypedBatch.entry_run pub mac s m X.tasks frameFit (h.pointer ▸ h.width)
    source (h.pointer ▸ h.countWord) space (allocated X.layout X.publicMem h.room h.arenas)
    (fun i hi => ⟨h.stored i hi,h.data i hi⟩) rooms
  obtain ⟨v,mv,_,_,_,first,last⟩ := Runs.seq_iff.mp r
  obtain ⟨u,mu,_,_,_,head,dispatch⟩ := Runs.seq_iff.mp first
  obtain ⟨_,rfl,rfl⟩ := entry.unique_of_deterministic (by decide) head
  have frame : CellDispatch.Frame.ofMemory pub m = ⟨X.layout.team,X.layout.calls,X.layout.cells⟩ := by
    have f := h.fields.outer
    change CellDispatch.Frame.mk _ _ _ = _
    rw [h.pointer]
    exact (congrArg (fun t => CellDispatch.Frame.mk t _ _) f.1).trans
      (congrArg₂ (CellDispatch.Frame.mk _) f.2.2.1 f.2.2.2.1)
  have saved := (control X.layout X.publicMem h.room h.arenas h.pointer frame).survives.1
  have capacity : (CellDispatch.Frame.ofMemory pub after).base+3*(CellDispatch.Frame.ofMemory pub after).count ≤ 2^w := by
    rw [show CellDispatch.Frame.ofMemory pub after = _ from saved,frame]
    exact h.room.calls.le
  obtain ⟨_,_,_,_,_,rfl⟩ := CellDispatch.directory_decode (by omega) capacity dispatch
  obtain ⟨_,_,_,_,_,_,_,only⟩ := FiniteScalarBatch.prepared_field F (CompactMachine.siteLibrary codec.driver)
    (fun _ => signedReturn) pub v m X.layout X.publicMem X.rows X.digits X.claim h.pointer
    h.fields h.width h.countWord h.room h.arenas h.control h.tails h.ids h.stored h.data h.bank h.tail h.stream
    h.scalarClock h.placed.cap
  exact (only _ _ _ last).2.2

/-- The dense private input returns the same chronological packet and scalar stores. -/
theorem post_memory [Field F] (h : Prepared X pub m n) {s es z mz}
    (r : Runs pub (TeamSiteEvents.macros (library F) (CompactMachine.nativeClock n)) code s m es z mz) :
    mz=X.post m :=
  post_memory_for X .dense h r

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeReadSet

/-! # Physical memory words needed by the field cube lookup

The dynamic reference addresses and limits are reconstructed from the live
triples and fixed recipes. The frame entries used by this lookup exclude
the count word written by the owned-cell task builder.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {F : Type*} [Fintype F] {n b h K s w : ℕ}
variable (P : Inputs n b h K s F) {pub : Arg → Word w} {mem mt : Memory w}

/-- Indices of the primary words read by the reference and scalar programs. -/
def frameWords : List ℕ := [45,46,47,71,78,79,80,81,82,83,84]

/-- All address intervals needed by the complete cube lookup. -/
inductive ReadAt (P : Inputs n b h K s F) (pub : Arg → Word w) : ℕ → Prop
  | frame (j : ℕ) (needed : j ∈ frameWords) : ReadAt P pub ((pub 0).val+j)
  | zero : ReadAt P pub P.frame.zeroAddr
  | one : ReadAt P pub P.frame.oneAddr
  | recipe (j : ℕ) (bound : j < (CubeConstants.recipes n b h K s).length) : ReadAt P pub (P.frame.recipes+j)
  | value (j : ℕ) (bound : j < 2^argumentWidth n b h K s) : ReadAt P pub (P.table+j)
  | triple (j : ℕ) (bound : j < 3*P.frame.count) : ReadAt P pub (P.frame.triples+j)
  | bank (i : Fin P.frame.count) (j : ℕ) (bound : j < bankWidth n b h K s) : ReadAt P pub ((P.visits i).base+j)

omit [Fintype F] in
/-- Transport the dynamic lookups using the actual immutable frame, triple
words and packet banks, together with the fixed recipe and scalar tables. -/
theorem word_transfer_of_tables {id : TableEntry n b h K s → ℕ} (original : WordPrepared P id pub mem)
    (fields : ∀ j ∈ frameWords, mt ((pub 0).val+j)=mem ((pub 0).val+j))
    (records : ∀ j < 3*P.frame.count, mt (P.frame.triples+j)=mem (P.frame.triples+j))
    (bank : ∀ i, ∀ j < bankWidth n b h K s, mt ((P.visits i).base+j)=mem ((P.visits i).base+j))
    (recipes : P.frame.recipeAt (readings mt) n b h K s)
    (zero : (mt P.frame.zeroAddr).val=0) (one : (mt P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, (mt (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) id k) : WordPrepared P id pub mt := by
  have field (j : ℕ) (hj : j ∈ frameWords) := congrArg Fin.val (fields j hj)
  have orig := original.frame
  dsimp only [Frame.resident,readings] at orig
  obtain ⟨ct,tr,rec,refs,desc,lit0,lit1,wd,vs⟩ := orig
  have frame' : P.frame.resident (readings pub) (readings mt) :=
    ⟨(field 46 (by decide)).trans ct,(field 78 (by decide)).trans tr,(field 79 (by decide)).trans rec,
      (field 80 (by decide)).trans refs,(field 45 (by decide)).trans desc,(field 81 (by decide)).trans lit0,
      (field 82 (by decide)).trans lit1,(field 83 (by decide)).trans wd,(field 84 (by decide)).trans vs⟩
  have triple (i : Fin P.frame.count) (j : ℕ) (hj : j<3) :
      readings mt (P.frame.triples+3*i.val+j)=readings mem (P.frame.triples+3*i.val+j) := by
    rw [Nat.add_assoc]
    exact congrArg Fin.val (records _ (by have := i.isLt; omega))
  have triples (i : Fin P.frame.count) : (P.visits i).tripleAt (readings mt) (P.frame.triples+3*i.val) := by
    obtain ⟨a,b,c⟩ := original.triples i
    exact ⟨(triple i 0 (by decide)).trans a,(triple i 1 (by decide)).trans b,(triple i 2 (by decide)).trans c⟩
  have banks (i : Fin P.frame.count) :
      VertexAt mt (P.visits i).base (P.visits i).selector (P.visits i).vertex (P.visits i).ends (P.visits i).supply := by
    have keep (j : ℕ) (hj : j < bankWidth n b h K s) :=
      congrArg Fin.val (bank i j hj)
    have lower : selectorWidth n K h ≤ bankWidth n b h K s := by unfold bankWidth supplyBase; omega
    refine ⟨fun j => (keep j.val (j.isLt.trans_le lower)).trans ((original.banks i).selector j),
      fun e attached j => (keep _ ((demandOffset_range e j).2.trans_le (Nat.le_add_right _ _))).trans ((original.banks i).demand e attached j),
      fun e incident j => (keep _ (supplyOffset_range (P.visits i).selector e j).2).trans ((original.banks i).supply e incident j)⟩
  have fit := original.fits
  have fit' : Frame.Fits P.frame (readings mt) w (pub 0).val := by
    refine ⟨fit.frameBefore,fit.triplesBefore,?_,fit.outputs,fit.room,?_,?_⟩
    · intro i hi j hj
      have a := triple ⟨i,hi⟩ 1 (by decide)
      have b := triple ⟨i,hi⟩ 2 (by decide)
      simpa only [Frame.recipeAddr,a,b] using fit.recipesBefore i hi j hj
    · intro k hk
      have positive : 0<P.frame.width := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
      have i : k/P.frame.width < P.frame.count := (Nat.div_lt_iff_lt_mul positive).mpr hk
      have j := Nat.mod_lt k positive
      have split : k/P.frame.width * P.frame.width + k%P.frame.width=k := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
      let t : Fin P.frame.count := ⟨k/P.frame.width,i⟩
      have old := (P.visits t).generatedRef P.frame (readings mem) t.val original.recipe (original.triples t) j
      have new := (P.visits t).generatedRef P.frame (readings mt) t.val recipes (triples t) j
      have eq := new.trans old.symm
      change P.frame.refValue (readings mt) (k/P.frame.width*P.frame.width+k%P.frame.width) =
        P.frame.refValue (readings mem) (k/P.frame.width*P.frame.width+k%P.frame.width) at eq
      rw [split] at eq
      exact eq ▸ fit.digit k hk
    · intro i hi
      have a := triple ⟨i,hi⟩ 1 (by decide)
      have b := triple ⟨i,hi⟩ 2 (by decide)
      simpa only [a,b] using fit.slice i hi
  exact ⟨frame',fit',recipes,triples,banks,zero,one,original.below,
    (field 47 (by decide)).trans original.tableWord,(field 71 (by decide)).trans original.dstWord,
    deck,original.tableFit,original.separate,original.room⟩

/-- The same physical relocation with the finite scalar deck's framed one-hot entries. -/
theorem transfer_of_tables (original : Prepared P pub mem)
    (fields : ∀ j ∈ frameWords, mt ((pub 0).val+j)=mem ((pub 0).val+j))
    (records : ∀ j < 3*P.frame.count, mt (P.frame.triples+j)=mem (P.frame.triples+j))
    (bank : ∀ i, ∀ j < bankWidth n b h K s, mt ((P.visits i).base+j)=mem ((P.visits i).base+j))
    (recipes : P.frame.recipeAt (readings mt) n b h K s)
    (zero : (mt P.frame.zeroAddr).val=0) (one : (mt P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, (mt (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) (fun e => CubeWord.encode (P.entry e)) k) : Prepared P pub mt :=
  word_transfer_of_tables P original fields records bank recipes zero one deck

omit [Fintype F] in
/-- Complete cube operands transfer across any native stage preserving their actual words. -/
theorem WordPrepared.transfer {id : TableEntry n b h K s → ℕ} (original : WordPrepared P id pub mem)
    (same : ∀ a, ReadAt P pub a → mt a=mem a) : WordPrepared P id pub mt := by
  apply word_transfer_of_tables P original (fun j h => same _ (.frame j h)) (fun j h => same _ (.triple j h))
    (fun i j h => same _ (.bank i j h))
  · obtain ⟨width,vertices,read⟩ := original.recipe
    refine ⟨width,vertices,fun u v j hj => ?_⟩
    let i : Fin (argumentWidth n b h K s) := ⟨j,(recipe_length u v b s) ▸ hj⟩
    have small : (CubeConstants.recipeIndex u v i).val < (CubeConstants.recipes n b h K s).length := by
      simpa only [CubeConstants.recipes,List.length_ofFn] using (CubeConstants.recipeIndex u v i).isLt
    have keep := congrArg Fin.val (same _ (.recipe _ small))
    have atWord := read u v j hj
    rw [vertices,width,Nat.add_assoc P.frame.recipes _ j] at atWord ⊢
    rw [CubeConstants.recipeIndex_val] at keep
    exact keep.trans atWord
  · exact (congrArg Fin.val (same _ .zero)).trans original.zero
  · exact (congrArg Fin.val (same _ .one)).trans original.one
  · exact fun k hk => (congrArg Fin.val (same _ (.value _ hk))).trans (original.deck k hk)


/-- Complete framed finite-field operands survive stages preserving their live words. -/
theorem Prepared.transfer (original : Prepared P pub mem) (same : ∀ a, ReadAt P pub a → mt a=mem a) :
    Prepared P pub mt := WordPrepared.transfer P original same

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorBatchRun

/-! # Execution of the full owned sparse external input preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Physical state after precisely the first `i` compact task rows have been encoded. -/
def written (l : Layout) (owned : ℕ → Owned) (initial : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => initial
  | i+1 => (owned i).image l i (written l owned initial i)

/-- All operands read by one native iteration, including the addressed interval
data and the raw count-and-use suffix in the original dense physical bank. -/
def Owned.Source (o : Owned) (l : Layout) (i a : ℕ) : Prop :=
  a ∈ o.addresses l i ∨
    (l.triples+3*o.first ≤ a ∧ a < l.triples+3*(o.first+o.field.spans.length)) ∨
    (o.dense+o.field.width ≤ a ∧ a < o.dense+o.field.width+o.field.tail.length) ∨
    ∃ r ∈ o.field.spans, r.source ≤ a ∧ a < r.source+r.bits.length

/-- An address not mutated by this iteration's encoded bits or three publications. -/
def Owned.Outside (o : Owned) (l : Layout) (i a : ℕ) : Prop :=
  (a<o.dest l ∨ o.dest l+o.field.bytes.length ≤ a) ∧
  a≠l.tasks+7*i+2 ∧ a≠l.tasks+7*i+3 ∧ a≠l.counts+o.global

/-- Exact entry-level row, original physical live inputs and every word-fit test. -/
structure Owned.Initial (o : Owned) (l : Layout) (i : ℕ) (m : Memory w) : Prop where
  row : o.Stored l i (readings m)
  inputs : Native.Stored m (l.triples+3*o.first) (o.dense+o.field.width) o.field.spans o.field.tail
  fits : o.Fits l i w
  ordered : Ordered o.field.width 0 o.field.spans
  room : Native.Room w (l.triples+3*o.first) (o.dense+o.field.width) (o.dest l) o.field.bytes.length o.field.spans o.field.tail

/-- Any live address outside earlier result regions has its exact original value. -/
theorem written_preserve (l : Layout) (owned : ℕ → Owned) (m : ℕ → ℕ) {i j : ℕ} (ij : i ≤ j)
    (a : ℕ) (safe : ∀ k, i ≤ k → k < j → (owned k).Outside l k a) :
    written l owned m j a=written l owned m i a := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases last : i=j+1
    · rw [last]
    · obtain ⟨outside,t₁,t₂,ct⟩ := safe j (by omega) (by omega)
      rw [written,Owned.image,Function.update_of_ne ct,Function.update_of_ne t₂,
        Function.update_of_ne t₁,putDigits_outside _ _ _ _ outside]
      exact ih (by omega) fun k hk hk' => safe k hk (by omega)

/-- Transport an original row's verified data through preceding disjoint cell writes. -/
theorem Owned.Initial.congr {l : Layout} {o : Owned} {i : ℕ} {m mt : Memory w} (h : o.Initial l i m)
    (same : ∀ a, o.Source l i a → readings mt a=readings m a) : o.Initial l i mt := by
  have scalar (a : ℕ) (ha : a ∈ o.addresses l i) := same a (.inl ha)
  have hdr := h.row
  have row : o.Stored l i (readings mt) := by
    constructor <;> apply Eq.trans (scalar _ (by simp [Owned.addresses]))
    all_goals first | exact hdr.number | exact hdr.width | exact hdr.base | exact hdr.size | exact hdr.start | exact hdr.length
  refine ⟨row,⟨?_,?_,?_⟩,h.fits,h.ordered,h.room⟩
  · intro j
    have old := h.inputs.rows j
    have atRow (k : ℕ) (hk : k<3) :
        readings mt (l.triples+3*o.first+3*j.val+k) = readings m (l.triples+3*o.first+3*j.val+k) := by
      apply same _ (.inr (.inl ?_))
      have := j.isLt
      omega
    exact ⟨(atRow 0 (by decide)).trans old.logical,(atRow 1 (by decide)).trans old.physical,(atRow 2 (by decide)).trans old.length⟩
  · intro r hr k hk
    exact (same (r.source+k) (.inr (.inr (.inr ⟨r,hr,by omega,by omega⟩)))).trans (h.inputs.sources r hr k hk)
  · intro k hk
    exact (same (o.dense+o.field.width+k) (.inr (.inr (.inl ⟨by omega,by omega⟩)))).trans (h.inputs.reports k hk)

/-- Total per-row allowance, including the counted-loop guard. -/
def Owned.charge (o : Owned) (w : ℕ) := 1+readOwned.slots+(4+Native.ticks w o.field.spans o.field.tail)+publish.slots

private theorem step_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (initial : o.Initial l i m) :
    ∃ es t mt, Runs pub mac step s m es t mt ∧ traceCost es+1 ≤ o.charge w ∧
      l.Ready (i+1) (readings t) ∧ readings mt=o.image l i (readings m) := by
  obtain ⟨a,u,read,ha,caller,ptr,past,logical,tail,num,dst,task,dest,counter⟩ :=
    readOwned_run (pub:=pub) (mac:=mac) s m l o i ready initial.row initial.fits
  have endEq : readings u 22=(l.triples+3*o.first)+3*o.field.spans.length := by rw [past]; ring
  obtain ⟨b,v,mv,write,hb,out⟩ := Native.write_run (pub:=pub) (mac:=mac) u m (l.triples+3*o.first)
    o.field.width (o.dense+o.field.width) o.field.spans o.field.tail (by have := initial.fits.constants; omega)
    ptr endEq logical tail num initial.ordered initial.inputs (dst ▸ initial.room)
  have held (j : Reg) (hj : 40 ≤ j.val) : readings v j=readings u j := congrArg Fin.val (write.keepsReg (Native.keeps_high j hj))
  have keep : l.Ready i (readings v) := by
    simp only [Layout.Ready,held 40 (by decide),held 41 (by decide),held 42 (by decide),held 43 (by decide),
      held 44 (by decide),held 45 (by decide),held 46 (by decide),held 47 (by decide),held 48 (by decide),held 53 (by decide)]
    exact caller
  obtain ⟨c,z,mz,pubRun,hc,done,mem⟩ := publish_run (pub:=pub) (mac:=mac) v mv l o i keep
    ((held 49 (by decide)).trans task) ((held 51 (by decide)).trans dest) ((held 52 (by decide)).trans counter)
    (out.cursor.trans (congrArg (·+o.field.bytes.length) dst)) initial.fits
  have effect : readings mv=putDigits (readings m) (o.dest l) o.field.bytes := out.memory.trans (congrArg (fun d => putDigits _ d _) dst)
  refine ⟨_,_,_,read.seq (write.seq pubRun),?_,done,?_⟩
  · rw [show traceCost (a++(b++c))=traceCost a+(traceCost b+traceCost c) from by simp [traceCost,VPVNP.RAMBuckets.cost_append]]
    dsimp only [Owned.charge]
    omega
  · change readings mz=_ at mem
    rw [mem,effect]; rfl

private theorem loop_run (l : Layout) (owned : ℕ → Owned) (m : Memory w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (i : ℕ) (hi : i ≤ l.count) (s : Bank w) (mi : Memory w)
    (ready : l.Ready i (readings s)) (current : readings mi=written l owned (readings m) i) :
    ∃ es t mt, Runs pub mac (.whileLt 48 40 step) s mi es t mt ∧
      traceCost es ≤ (∑ j ∈ Ico i l.count, (owned j).charge w)+1 ∧ readings mt=written l owned (readings m) l.count := by
  have cursor := ready.2.2.2.2.2.2.2.2.1
  by_cases last : i=l.count
  · have guard : ¬s 48 < s 40 := show ¬readings s 48<readings s 40 by rw [cursor,ready.1,last]; omega
    exact ⟨_,s,mi,.whileDone guard,by change 1≤_; omega,current.trans (congrArg (written l owned (readings m)) last)⟩
  · have lt : i<l.count := by omega
    have guard : s 48<s 40 := show readings s 48<readings s 40 by rwa [cursor,ready.1]
    have input := (initial i lt).congr (mt:=mi) fun a h => by
      rw [current]; exact written_preserve l owned (readings m) (i:=0) (Nat.zero_le i) a (fun k _ hk => safe i lt k hk a h)
    obtain ⟨x,u,mu,run,hx,ready',img⟩ := step_run (pub:=pub) (mac:=mac) s mi l (owned i) i ready input
    have next : readings mu=written l owned (readings m) (i+1) := by rw [img,current,written]
    obtain ⟨y,t,mt,tail,hy,hm⟩ := loop_run l owned m initial safe (i+1) lt u mu ready' next
    refine ⟨_,_,_,.whileStep guard run tail,?_,hm⟩
    change 1+traceCost (x++y) ≤ _
    rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..,sum_eq_sum_Ico_succ_bot lt]
    omega
termination_by l.count-i

/-- The actual frame-driven owned scan, including every write of the compressed
external arguments and their pointers, at a linear cost in the true per-row data. -/
theorem prepare_run (s : Bank w) (m : Memory w) (l : Layout) (owned : ℕ → Owned)
    (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) :
    ∃ es t mt, Runs pub mac prepare s m es t mt ∧
      traceCost es ≤ setup.slots+(∑ i ∈ range l.count, (owned i).charge w)+1 ∧
      readings mt=written l owned (readings m) l.count ∧ (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) := by
  obtain ⟨x,u,head,hx,ready⟩ := setup_run (pub:=pub) (mac:=mac) s m l fp loaded frame header
  obtain ⟨y,t,mt,tail,hy,hm⟩ := loop_run (pub:=pub) (mac:=mac) l owned m initial safe 0 (Nat.zero_le _) u m ready rfl
  have all := head.seq tail
  refine ⟨_,_,_,all,?_,hm,all.unsigned_events (by decide)⟩
  rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at hy
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalRetainedReturn

/-! # Actual retained-terminal execution, original routing fields, and the compact packet address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM ParseBatchSort

variable {X Y V Z H : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
variable {s m n C d k w J P o W active reserve v : ℕ}

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z) (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H)

/-- Relabeling the additional inputs gives a comparison circuit with the
same number of gates as the actual rest program. -/
noncomputable def wiresOnly (extra : H → Z) : Frame Z (Outputs o w) := rest.subst (Frame.initial (Sum.elim id extra))

theorem emitter_size_relative (extra : H → Z) :
    (emitter F hk old ports rest src keep).size =
      keep.size+(terminalEmitter F hk old ports (wiresOnly rest extra) src).size := by
  rw [emitter_size]
  simp [terminalEmitter,full,wiresOnly]
  omega

/-- The fixed profile interpretation on the real public input and its checked
terminal output pins. -/
noncomputable def branch (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
    (x : X → Bool) (word : Fin reserve → Bool) : ((X ⊕ Fin reserve) ⊕ V) → Bool :=
  Sum.elim (Sum.elim x word) (fun j => history.eval (Sum.elim x (readProfile order fit word)) (.inl j))

variable (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool)
local notation3 "y₀" => branch history order fit x word

/-- For proofs about the ordinary routing arrays the concrete, retained
execution can use the established exporter with the very same numerical outputs. -/
theorem emitted_eq :
    emittedWords history order fit (emitter F hk old ports rest src keep) x word =
      emittedWords history order fit (terminalEmitter F hk old ports (atExtra rest (keep.eval y₀)) src) x word := by
  funext i
  apply congrArg value
  funext j
  exact (emitter_eval F hk old ports rest src keep y₀ (i,j)).trans (by simp [terminalEmitter,branch])

variable {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : Bank W} {mem result : Memory W}
variable {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}

/-- The same native execution returns its routing image and every true joined
packet value. The output addresses are those used by the existing row producers. -/
theorem routing_return (width : w≤W)
    (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords history order fit (emitter F hk old ports rest src keep) x word) es after result) :
    Image F old ports (src.eval y₀) dest (readings result) ∧
      ∀ i : Fin o, result (dest+m*3+RoutingOutputs.count m C J P+i.val) =
        DiagonalResidueRAM.word W (value fun j => rest.eval (Sum.elim (src.eval y₀) (keep.eval y₀)) (.inl (i,j))) := by
  rw [emitted_eq] at run
  obtain ⟨_,_,image,other,_⟩ :=
    GeometryReturn.routing_image history order fit F hk width old ports (atExtra rest (keep.eval y₀)) src x word run
  exact ⟨image,fun i => (other i).trans (by simp [branch])⟩

/-- First RAM word of the actual packet output, following the fixed routing,
private-view and control words. -/
def packetBase (origin m C J P v : ℕ) := controlsBase origin m C J P+v

variable (B : Fields s m n C d k w (Z ⊕ Bool)) (controls : Fin v → Fin (2^w))
variable (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))

/-- The native placement stage returns the real packet words at the exact
following contiguous segment. Both current geometry and the old tape are
read on the same reserved profile branch. -/
theorem packet_return (width : w≤W)
    (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords history order fit
        (emitter B hk old ports (privateControls B old controls packet) sewn keep) x word) es after result) :
    Image B old ports (sewn.eval y₀) dest (readings result) ∧
      ∀ i : Fin o, readings result (packetBase dest m C J P v+i.val) =
        value (fun j => packet.eval (Sum.elim (sewn.eval y₀) (keep.eval y₀)) (.inl (i,j))) := by
  obtain ⟨img,other⟩ := routing_return B hk old ports (privateControls B old controls packet) sewn keep
    history order fit x word width run
  refine ⟨img,fun i => ?_⟩
  have raw := other (Fin.natAdd (C+(J+C)) (Fin.natAdd v i))
  simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_rest,Fin.val_natAdd] at raw
  have addr : packetBase dest m C J P v+i.val =
      dest+m*3+RoutingOutputs.count m C J P+(C+(J+C)+(v+i.val)) := by
    dsimp [packetBase,controlsBase,bases,RoutingOutputs.count]; omega
  rw [addr]
  exact (congrArg Fin.val raw).trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width)))

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteHistoryFieldDirectories

/-! # Reading the actual modeled site programs as field directories

A history's edge rows, port rows, scalar dictionary, and current sparse
programs supply the field directory consumed by the packet expansion. The
flat version uses the physical port reindex of the last adaptive step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Shortening Shortening.Adaptive Packing Packing.Inherited
open scoped Classical

variable {D ne np : ℕ} {F : Type*} [Field F] {P : Type} [Fintype P] {bits : P → ℕ}

/-- Form the raw-assignment directory from the current executable programs and
their proven field invariant at the actual row numbers. -/
noncomputable def ofPrograms (p : Pack D P bits F) (edges : p.layout.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → F)
    (h : Site.Programs.FieldModels p edges ports programs values) : FieldSiteDirectory p.layout p.table where
  edgeCapacity := ne
  portCapacity := np
  edgeID := edges
  portID := ports
  site v := (programs v).program
  values := values
  incoming v := (programs v).size
  models v := (h v).2

/-- Flattening the terminal port labels gives the same executable private
programs, with the flat port ordinals and the true flattened field tables. -/
noncomputable def ofFlatPrograms {k : ℕ} (n : ℕ) [Fintype (Port k P n)] (p : Pack D (Port k P n) (width bits k n) F)
    (edges : p.layout.Edge ↪ Fin ne) (ports : Port k P n ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → F)
    (h : Site.Programs.FieldModels p edges ports programs values) :
    FieldSiteDirectory (flattenPack n p).layout (flattenPack n p).table where
  edgeCapacity := ne
  portCapacity := np
  edgeID := edges
  portID := Flat.portRows n ports
  site v := (programs v).program
  values := values
  incoming v := (programs v).size.trans (Flat.incoming_eq n p v).symm
  models v := Site.Models.flattenPack n p edges ports v (programs v).program (programs v).size
    (fieldWeight values) (h v).2

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFlatCompilerRows

/-! # Compiler bounds of the flattened private programs returned by an epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {K : Type*} {P : Type} [Fintype P] {bits : P → ℕ} {X : Type*} (leaf : X → Pack D P bits K)

/-- Flattening the input site banks in row-major order preserves every
pointwise property of their current executable programs. -/
theorem nestedPrivatePrograms_forall (Q : Site → Prop) (n : ℕ) (flat : Fin (k^n) → X)
    (initial : ∀ i, Site.Programs (leaf (flat i)).layout) (h : ∀ i v, Q (initial i v).program) :
    ∀ v, Q ((nestedPrivatePrograms leaf n flat initial v).program) := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rintro ⟨j,v⟩
    exact ih (fun z => flat (copyIndex k n (j,z))) (fun z => initial (copyIndex k n (j,z)))
      (fun z => h (copyIndex k n (j,z))) v

namespace Program

variable {m rounds : ℕ} [NeZero D] {K : Type} [Field K] {I : Type} [Fintype I]
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
    (flat : Fin (k^rounds) → A 0) (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)

/-- All flattened output programs meet the fixed compiler row bounds of the
paid identity when the actual independent input banks do. -/
theorem flatPrivatePrograms_compilerRows (base : ∀ i v, (initial i v).program.CompilerRows e) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.CompilerRows e :=
  F.replayPrivatePrograms_compilerRows store rows number rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) (fun s => s.CompilerRows e) _ flat initial base) q

/-- Local scalar fields and global IDs retain their separate uniform scales
through the actual dense save and flattening at the end of the epoch. -/
theorem flatPrivatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (ids : ∀ z, number z ≤ U) (base : ∀ i v, (initial i v).program.SplitFields V U) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.SplitFields V U :=
  F.replayPrivatePrograms_splitFields store rows number localSize ids rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) (fun s => s.SplitFields V U) _ flat initial base) q

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomTapeNames

/-! # Native cursor binding inside the cell's actual compact report tape

The gadget count words come first. Earlier retained bundles occupy precisely
their actual marked-copy counts. The next row is read at its source-major,
copy-minor position even when an earlier bundle has no marked entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports

private theorem uses_length (bs : List ReportBundle) :
    (bs.flatMap (fun b => List.ofFn b.uses)).length = (bs.map ReportBundle.useCount).sum := by
  simp only [List.length_flatMap,List.length_ofFn]
  rfl

private theorem counts_length {l : ReportLayout} (c : ReportCell l) :
    ((List.ofFn fun g => List.ofFn (c.counts g)).flatten).length = l.gadgets*l.countWidth := by
  simp [List.length_flatten,List.map_ofFn,List.ofFn_const,Function.comp_def]

private theorem at_append {α : Type} (xs ys : List α) (i : ℕ) :
    (xs++ys)[xs.length+i]? = ys[i]? := by
  rw [List.getElem?_append_right (by omega : xs.length ≤ xs.length+i)]
  simp

/-- Direct indexed read of one typed operand bit from the exact cell tape. -/
theorem bundle_tape_get {l : ReportLayout} (c : ReportCell l) (before after : List ReportBundle)
    (b : ReportBundle) (order : c.bundles = before++b::after) (i : Fin b.useCount) :
    c.bits[l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum+i.val]? = some (b.uses i) := by
  rw [ReportCell.bits,order,List.flatMap_append,List.flatMap_cons,← counts_length c,← uses_length before,
    Nat.add_assoc,at_append,at_append,List.getElem?_append_left (by simpa only [List.length_ofFn,ReportBundle.useCount] using i.isLt),
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn,ReportBundle.useCount] using i.isLt),List.getElem_ofFn]
  rfl

/-- Reading a compact suffix placed in the private cell bank binds every
source name at the actual cursor obtained from all preceding bundles. -/
theorem namedAt_report_tape {l : ReportLayout} (c : ReportCell l) (before after : List ReportBundle)
    (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (order : c.bundles = before++(physicalBundle h body original bank)::after)
    (unique : ((sidecar h.orig original).map Prod.fst).Nodup) (i : Fin h.copies)
    (tailAt : ∀ k < c.bits.length, bank (c.privateWires+c.supplied+k) = (c.bits[k]?).getD false) :
    NamedAt bank (bundleUse h body original bank i) h.copies i.val
      (c.privateWires+c.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum)
      (sidecar h.orig original) := by
  rw [namedAt_iff]
  intro r
  let rank : Fin (positions h.orig original).length := ⟨r.val,by simpa using r.isLt⟩
  let k := finProdFinEquiv (rank,i)
  have hk : k.val = r.val*h.copies+i.val := by change i.val+h.copies*r.val = _; ac_rfl
  have read := bundle_tape_get c before after _ order k
  rw [hk] at read
  have bound := List.getElem?_eq_some_iff.mp read
  have hb := tailAt _ bound.choose
  rw [read] at hb
  rw [bundleUse_row h body original bank i unique r]
  calc
    _ = (physicalBundle h body original bank).uses k := by
      simpa only [Nat.add_assoc,Option.getD_some] using hb
    _ = _ := congrArg (physicalBundle h body original bank).uses (Fin.ext rfl)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end
