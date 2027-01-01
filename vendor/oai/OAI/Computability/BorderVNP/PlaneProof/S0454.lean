module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0447B
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0446
public import OAI.Computability.BorderVNP.PlaneProof.S0384
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0314

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRawArenaSides

/-! # Inverting the two raw scatter calls on an actual arena view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter DiagonalResidueRAM OwnedStages OwnedVertex CellDispatch

/-- Physical checker pointers computed from the installed arena. -/
def Layout.checkAddresses (a : Layout) : CheckAddresses :=
  ⟨a.powerBase,a.header.header,a.header.packetBase,a.header.header+13,a.header.header+13+a.header.entries⟩

variable {a : Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mu : Memory w} {r u : Bank w} {es : List (TeamRAM.Event w)}

/-- Read the selector bank of an arbitrary returning strict call in either real directed
orientation. The prefix words and their physical interval are the only routed data required. -/
theorem Layout.RawInputs.strictSide (P : a.RawInputs frame team decl copies owner pub original)
    (p : Symbols a.header.d) (high : Bool) (raw : List Bool) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    let out := a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
    let v := a.checkAddresses
    owner (oriented p high).1 = team →
    (∀ x ∈ src, m x = original x) → readings r 7 = out →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    raw.length = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h →
    Resident src m (l.view q) raw →
    Runs pub mac (OwnedStages.strictSide a.n a.b a.h a.K a.s) r m es u mu →
    CheckWords a.header.blocks a.b a.h a.K a.s v pub decl p.val.1 p.val.2 u mu ∧
      (∀ x ∈ src, mu x = m x) ∧ (∀ j, Control j → j ≠ 7 → u j = r j) ∧
      u 36 = word w (l.view q+raw.length) ∧ readings u 7 = out+(2*a.header.blocks*(a.header.d.choose 2)^a.n)*(3*2^a.n) ∧
      ∃ S : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h,
        raw = commonSelectors S decl.1 p ∧ ∀ z : {z : Packet a.n a.header.d a.header.blocks // z.1.1 decl.1 = p},
          SelectorRead.Stored (readings mu) (v.bank+packetIndex z.val*bankWidth a.n a.b a.h a.K a.s) (S z.val) := by
  intro l q src out v owned same cursor prep len bits run
  let A := a.addressData decl.1 copies
  have room := strict_prefix_room (l := l) P.capacity p high owned
  have before : a.vertexBase ≤ out := Nat.le_add_right ..
  have baseStop : a.vertexBase ≤ a.publicBase := (Nat.le_add_right ..).trans P.capacity
  have singleLow : a.singleBank ≤ a.vertexBase := (Nat.le_add_right ..).trans P.allocation.orderSingles
  have pktLow : a.header.packetBase ≤ a.singleBank := (Nat.le_add_right ..).trans P.allocation.orderPackets
  have curr := P.seed.transfer same
  have fr : (pub 0).val = l.frame := P.seed.frame
  obtain ⟨en,group⟩ := strict_entry P.seed p high r prep
  have sel : r 36 = word w (l.view q) := by
    apply Fin.ext
    exact prep.selectorCursor.trans (word_val _ _ (prep.selectorCursor ▸ (r 36).isLt)).symm
  have space : RawSideSpace a.header.blocks a.b a.h a.K a.s v a.singleBank out decl.1 p pub src := by
    refine ⟨fr ▸ P.allocation.packets,fr ▸ P.allocation.singles,fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase),
      ⟨fr ▸ primary (by decide),fr ▸ primary (by decide)⟩,?_,fun x y j hj => (P.allocation.singleDest baseStop x y hj).1,
      P.allocation.orderPackets,P.allocation.orderPackets.trans (singleLow.trans before),room.trans_lt P.allocation.endFit,?_,P.checker⟩
    · intro z _ x hx
      by_contra! bad
      have off : x-A.packetAddr z < bankWidth a.n a.b a.h a.K a.s := by
        change x-bankAt v.bank _ z < _; omega
      have outside := (P.allocation.packetDest baseStop z off).1
      have le : A.packetAddr z ≤ x := bad.1
      exact outside ((Nat.add_sub_of_le le).symm ▸ hx)
    · intro x hx
      rcases P.allocation.outside hx with low | hi
      · exact .inl (low.trans_le (pktLow.trans (singleLow.trans before)))
      · exact .inr (room.trans hi)
  exact rawStrict_return v decl p high a.singleBank (l.view q) out src raw en group sel cursor curr.loaded
    (P.image.transfer same) (fr ▸ curr.labels) (fr ▸ curr.singles) space len bits run

/-- The real diagonal singleton scatter supplies the public table and endpoint registers
for its checker. The observed private singleton choices are unrestricted. -/
theorem Layout.RawInputs.diagonalSide (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    (∀ x ∈ source l a.powerBase a.n, m x = original x) →
    TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m) →
    Runs pub mac (OwnedStages.diagonalSide a.n) r m es u mu →
    CheckWords a.header.blocks a.b a.h a.K a.s a.checkAddresses pub decl g g u mu := by
  intro l same prep run
  let A := a.addressData decl.1 copies
  let D := A.single g g (l.view (key (g,g))) (l.crossing (key (g,g)))
  have room := (Nat.le_add_right ..).trans P.capacity
  have ready := diagonal_ready P.seed P.allocation g r room same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  exact diagonal_check_words a.checkAddresses decl g D rfl rfl rfl ready.entry ready.selector ready.crossing
    ready.loaded (fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase)) P.checker (P.image.transfer same) ready.prepared
    ready.fields.1 ready.fields.2 ready.labels ready.bank ready.room run

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedReturnedAssignment

/-! # Recovering one routed assignment from all actual team returns

The shared words determine the public selectors and their common cut bits.
Extend each team's actual finite private tape by zeroes, read the expected
number of keys, and replay that assignment from the original machine states.
Native return uniqueness forces each complete actual tape, trace and memory
to equal its replay. In particular, the original tape lengths are recovered
from the runs and the final endpoint banks carry this one assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.NativeAssignments Scatter Scatter.Assignment Padding.Banks HostAddress
open RoutingISA RoutingISA.Owned DiagonalResidueRAM VPVNP.BurstRAM

/-- Complete native owned-group returns at all teams of a single execution. -/
structure Returns (Team : Type*) (ar : CubeArena.Layout) (w : ℕ) where
  /-- Physical public input registers of each team. -/
  pub : Team → Arg → Word w
  /-- Instruction-table macro environment of each original run. -/
  macros : Team → TeamOpcode.Macros w 8
  /-- Register bank after installation and before ownership scanning. -/
  initialRegs : Team → Bank w
  /-- Physical memory before each ownership traversal. -/
  input : Team → Memory w
  /-- Chronological native events emitted by the original machines. -/
  events : Team → List (TeamRAM.Event w)
  /-- Register banks returned by the original traversals. -/
  finalRegs : Team → Bank w
  /-- Returned physical memories containing vertex and endpoint banks. -/
  output : Team → Memory w
  path : ∀ t, Runs (pub t) (macros t) (ownedGroups ar.n ar.b ar.h ar.K ar.s)
    (initialRegs t) (input t) (events t) (finalRegs t) (output t)

variable {Team : Type*} [DecidableEq Team] {w : ℕ} (ar : CubeArena.Layout)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Team)
variable (code : Team ↪ ℕ) (F : Returns Team ar w)

/-- Chronological private bits of the original returning machine, including every local choice. -/
def Returns.tape (t : Team) : List Bool := (F.events t).flatMap TeamRAM.Event.choices

/-- The actual scanner at one team for the common declared coordinate. -/
def Returns.layout (decl : LengthDeclaration ar.n ar.header.d) (t : Team) : TeamRowPrepare.Layout :=
  ar.scanner (readings (F.pub t) 0) (code t) decl.1.val ar.rowSelectorBits

/-- A complete record of what all returned machines observed. -/
def Returns.observed (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool) :
    Routed.Words ar.n ar.header.d Team := ⟨decl,raw,F.tape ar⟩

/-- Real state and input-bank consequences for the one recovered assignment,
including actual vertex counts, protected inputs, and every owned vertex read. -/
structure Recovered (decl : LengthDeclaration ar.n ar.header.d) (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    Prop where
  traces : ∀ t, TraceOK (F.events t)
    (Routed.dispatchWord owners code (F.layout ar code decl) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q t)
    (F.events t).length
  costs : ∀ t, traceCost (F.events t) ≤ 4+(ticks (F.layout ar code decl t) (wordOwner (code ∘ owners q.1))
    (physicalCostAt (F.layout ar code decl t) ar.header.blocks ar.b ar.h ar.K ar.s (chosen ar.b ar.s q.1))+11)
  completion : ∀ t, PhysicalCompletion (l := F.layout ar code decl t)
    (bankData q.2 ar.header.packetBase ar.singleBank) (code ∘ owners q.1) ar.powerBase ar.vertexBase
    (F.input t) (fun _ _ => True) (F.finalRegs t) (F.output t)
  endBanks : EndBanks (chosen ar.b ar.s q.1) (owners q.1) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank)
    (fun t => readings (F.output t)) (fun x => lookup q.2 (.inl x)) (demands q.2) ar.K ar.s

/-- From an actual decoded common payload and all returning programs recover
the exact physical private lengths and exactly one routed assignment with the
original machine memories as its endpoint and vertex banks. -/
theorem Returns.recover (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (shared : DeclaredShared ar.header.blocks ar.b ar.h ar.K ar.s decl) (emits : sharedWords decl shared = raw)
    (room : ∀ t, ar.ReplayRoom w (readings (F.pub t) 0)) (width : 0 < w)
    (words : ∀ t, ar.ScannerWords (readings (F.pub t) 0) (code t) decl.1.val (code ∘ owners shared.1.val)
      (readings (F.pub t)) (readings (F.input t)) decl.2)
    (received : ∀ t, ar.RawViews (readings (F.pub t) 0) (code t) decl.1.val (code ∘ owners shared.1.val) raw (F.input t)) :
    (∀ t, (F.tape ar t).length = (teamPrivateKeys ar.b ar.s shared.1.val decl.1 (owners shared.1.val) t).length) ∧
      ∃! q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners, q.1 = shared.1.val ∧
        Routed.Realizes owners code (F.layout ar code decl) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q
          (F.observed ar decl raw) ∧ Recovered ar owners code F decl q := by
  let l := F.layout ar code decl
  let count t := (teamPrivateKeys ar.b ar.s shared.1.val decl.1 (owners shared.1.val) t).length
  let pad t := ChoiceTape.segment (ChoiceTape.extend (F.tape ar t)) 0 (count t)
  let candidate : Routed.Words ar.n ar.header.d Team := ⟨decl,raw,pad⟩
  have sizes (t : Team) : (pad t).length = count t := by simp [pad,ChoiceTape.segment]
  obtain ⟨q,⟨select,real⟩,unique⟩ := Routed.unique_dispatch_of_decoded owners code l (fun _ => ar.header.packetBase)
    (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) candidate shared emits sizes
  let A := bankData q.2 ar.header.packetBase ar.singleBank
  have prescribed (t : Team) : choices (l t) (wordOwner (code ∘ owners q.1)) (A.privateTapeAt (l t)) = pad t :=
    congrFun real.2.2 t
  have each (t : Team) :
      TraceOK (F.events t) (choices (l t) (wordOwner (code ∘ owners q.1)) (A.privateTapeAt (l t))) (F.events t).length ∧
      traceCost (F.events t) ≤ 4+(ticks (l t) (wordOwner (code ∘ owners q.1))
        (physicalCostAt (l t) ar.header.blocks ar.b ar.h ar.K ar.s A.axis)+11) ∧
      PhysicalCompletion (l := l t) A (code ∘ owners q.1) ar.powerBase ar.vertexBase
        (F.input t) (fun _ _ => True) (F.finalRegs t) (F.output t) := by
    have installed := ar.replaySetup owners code q t (F.pub t) (F.input t) decl raw real.1 real.2.1
      (room t) (select ▸ words t) (select ▸ received t)
    obtain ⟨fs,r,m,run,trace,budget,done⟩ := ownedGroups_physical_run installed (F.macros t) (F.initialRegs t)
    obtain ⟨suffix,other,compatible⟩ := ChoiceTape.compatible (F.tape ar t) (count t)
    have agreement := (congrArg (· ++ suffix) (trace.2.1.trans (prescribed t))).trans compatible
    obtain ⟨he,hr,hm⟩ := unique_returns (ownedGroups_native ar.n ar.b ar.h ar.K ar.s) run (F.path t) agreement
    rw [he] at trace budget
    rw [hr,hm] at done
    exact ⟨trace,budget,done⟩
  have tapes : pad = F.tape ar := funext fun t => (prescribed t).symm.trans (each t).1.2.1.symm
  have eqn : candidate = F.observed ar decl raw := Routed.Words.ext rfl rfl tapes
  have banks := A.endBanks_of_views width (owners q.1) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) F.output
    (fun t x own => (each t).2.2.views x (congrArg code own))
  have singles : (fun x : SingleSlot ar.n ar.header.d ar.header.blocks (ar.h*ar.b) => A.value x.1.val x.2) =
      (fun x => lookup q.2 (.inl x)) := by
    funext x
    exact SingleRowData.extendSlots_apply (fun v => lookup q.2 (.inl v)) x
  rw [singles] at banks
  refine ⟨fun t => (congrArg List.length (congrFun tapes t)).symm.trans (sizes t),
    q,⟨select,eqn ▸ real,⟨fun t => (each t).1,fun t => (each t).2.1,fun t => (each t).2.2,banks⟩⟩,?_⟩
  intro q' hq'
  exact unique q' ⟨hq'.1,eqn ▸ hq'.2.1⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank

/-! # Charging the physical work compiler's actual wired-verifier birth programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Packing.Inherited.WorkWords
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar SelectedSchedule Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d copies : ℕ} {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring teams r time pins link inner n Edge}
variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "degree" => Fintype.card (Direction axes)
local notation "a" => seedState S G d order position copies table words
local notation "pr" => seedBirthPrograms S order position W tag sites edges ports table words

/-- The actual persistent birth programs fit their expanded field account. A public
descriptor uses at most the full stored syntax and its private work uses at most
the expanded payload of the very same routed seed. -/
theorem seedBirthPrograms_bankCap (dB : ℕ)
    (hcap : SiteCap (a).route (seedBirthFields W position tag sites edges ports copies dB true) true
      (baseMass degree (seedBoxCapacity n r axes d degree) (seedChannelWidth n r axes d) copies dB)) :
    SiteCap (a).route (pr).bankFields true
      (baseMass degree (seedBoxCapacity n r axes d degree) (seedChannelWidth n r axes d) copies dB) := by
  let fields := seedBirthFields W position tag sites edges ports copies dB
  intro tile
  have physical := bankRecords_le (a).pack.layout pr (fields true) true
    (fun v => ⟨(pr v).program.publicNodes_le_staticNodes,Nat.le_add_right _ _⟩)
    (fun v => reduceMove (depth S (d+1) 0) ((a).route.origin v) = tile)
  exact (Nat.add_le_add_left physical 1).trans (hcap tile)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedStartupExtension

/-! # The same 81 startup words for the signed tasks, geometric packet and cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots GeometryAdvice

variable {w : ℕ} (l : Layout) (raw team subtotal : ℕ) (old : Fin 81 → Word w)

/-- Every statically selected cube word is already installed in the signed task
frame. The other positions retain their actual signed and residue operands. -/
theorem Layout.cube_extension_signed :
    l.cube.extension (l.extension raw team subtotal old) = l.extension raw team subtotal old := by
  funext i
  by_cases selected : l.cube.operand (31+i.val) = none
  · exact l.cube.extension_other _ i selected
  · have separate : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ) := by
      intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> exact selected (by rw [h]; rfl)
    rw [l.extension_cube raw team subtotal old i separate]
    simp only [CubeArena.Layout.extension]
    cases h : l.cube.operand (31+i.val) with
    | none => exact (selected h).elim
    | some _ => rfl

private theorem sameWord (v : Word w) : TeamTapeInputEmit.word w v.val = v :=
  Fin.ext (Nat.mod_eq_of_lt v.isLt)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
/-- Writing the seven bootstrap scalars and eleven geometry words before or
after the signed task operands gives the identical literal read by the processor. -/
theorem Layout.extension_joint (fresh profile gates outputs width off ell d n blocks b h s : ℕ) :
    CubeHeaderInstall.jointFields (l.extension raw team subtotal old) fresh profile gates outputs width off ell d n blocks b h s =
      l.extension raw team subtotal (CubeHeaderInstall.jointFields old fresh profile gates outputs width off ell d n blocks b h s) := by
  funext i
  fin_cases i <;> first | rfl | exact (sameWord _).symm

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedSiteOperands

/-! # Placing the shared frame and fixed Fourier-entry pointer in actual signed site literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots

variable {R r reg w a d : ℕ}

/-- Initialize the non-startup public operand positions of every actual
processor, retaining its independently chosen program and starting state. -/
noncomputable def withOrdinary (S : SiteData R r reg 32 w a) (l : Fin (R+1) → Layout)
    (A : StartupArena) (cable plan u v gates : Fin (R+1) → ℕ) : SiteData R r reg 32 w a :=
  { S with publicWords := fun t ↦ (l t).ordinary A (cable t) (plan t) (u t) (v t) (gates t) (S.publicWords t) }

/-- In the real combined site installation the public bank still contains the
entry address chosen by the reader allocation and the complete routing and call
pointers. Installing private literals and the two separate advice stripes cannot
change any of these six public words. -/
theorem joint_ordinary (S : SiteData R r reg 32 w a) (l : Fin (R+1) → Layout)
    (A : StartupArena) (cable plan u v gates : Fin (R+1) → ℕ)
    (B : Fin (R+1) → PacketOperands) (D : Packing.Directory.Layout) (start : ℕ)
    (p : Fin (R+1) → ReferencePacket w d) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (t : Fin (R+1)) :
    let trueSites := ((withOrdinary S l A cable plan u v gates).withOperands B).joint D start p boot geom bootBits geomBits strings
    let pub := trueSites.publicWords t
    pub 7=TeamTapeInputEmit.word w (cable t) ∧ pub 9=TeamTapeInputEmit.word w A.next ∧
      pub 13=TeamTapeInputEmit.word w (l t).cube.records ∧ pub 15=TeamTapeInputEmit.word w (l t).before.limit ∧
      pub 16=TeamTapeInputEmit.word w (l t).cube.cells ∧ pub 20=TeamTapeInputEmit.word w ((l t).entry w (u t) (v t) (gates t)) :=
  (l t).ordinary_receipts A (B t) (cable t) (plan t) (u t) (v t) (gates t) (S.publicWords t)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
