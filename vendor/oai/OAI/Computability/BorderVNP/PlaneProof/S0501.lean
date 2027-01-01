module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0495B
public import OAI.Computability.BorderVNP.PlaneProof.S0481
public import OAI.Computability.BorderVNP.PlaneProof.S0251
public import OAI.Computability.BorderVNP.PlaneProof.S0440B
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0496B
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public import OAI.Computability.BorderVNP.PlaneProof.S0334

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativePositiveSupport

/-! # Joint reachability of the complete pre-call stage on the signed exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube

variable {dim box lanes selectors symbols n w R : ℕ} {gen : Fragment IO}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
local notation "groups" => scheduleGroups dim (Tally.selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)

/-- Every genuinely accepting evaluation has a complete returning pin and public
preparation. This extraction is independent of the evaluator clock or reader value. -/
noncomputable def prefixOfBody (U : PinStart gen n w)
    (body : Returns (signedBody id) U.pub (install gen n U.routines) U.bank U.memory) : U.Prefix id := by
  let mac := install gen n U.routines
  let parts := (evaluateReturnEquiv U.pub mac epochPlacement groups args signedOccurrences U.bank U.memory U.pins).symm body
  let pin := U.pins parts.1
  let rest := (expansionReturnEquiv U.pub mac pin.val.2.1 pin.val.2.2 epochPlacement groups args signedOccurrences).symm parts.2.1
  exact ⟨parts.1,rest.1⟩

/-- On the joint support any complete local preparation can be used in a full
tuple of genuine preparations at the same exterior. Its report need not agree
with the later private checker or the broadcast subtotal. -/
theorem jointSupport_extend (U : Fin (R+1) → PinStart gen n w) (supported : jointSupport id U)
    (u : Fin (R+1)) (localPrefix : (U u).Prefix id) :
    ∃ all : (v : Fin (R+1)) → (U v).Prefix id, all u=localPrefix := by
  classical
  exact ⟨Function.update (fun v => (supported v).some) u localPrefix,Function.update_self ..⟩

/-- The upper-bound hypothesis for the actual argument return can be established
by considering it in a full tuple on the same supported exterior. -/
theorem jointSupport_extend_arguments (U : Fin (R+1) → PinStart gen n w) (supported : jointSupport id U)
    (u : Fin (R+1)) (b : Fin (U u).guessWidth → Bool) :
    let T := U u
    let mac := install gen n T.routines
    ∀ pre : Returns (beforeRoute epochPlacement groups) T.pub mac (T.pins b).val.2.1 (T.pins b).val.2.2,
    ∀ routeRun : Returns route T.pub mac pre.val.2.1 pre.val.2.2,
    ∀ input : Returns args T.pub mac routeRun.val.2.1 routeRun.val.2.2,
      ∃ all : (v : Fin (R+1)) → (U v).Prefix id,
        (all u).2.val.1 = pre.val.1++(routeRun.val.1++input.val.1) ∧
        (all u).2.val.2=input.val.2 := by
  intro T mac pre routeRun input
  let tail := routeRun.property.seq input.property
  have full := (Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program,groups]) (b := [route,args])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mpr (pre.property.seq tail)
  let joinedPrefix : T.Prefix id := ⟨b,⟨(pre.val.1++(routeRun.val.1++input.val.1),input.val.2),full⟩⟩
  obtain ⟨all,eqn⟩ := jointSupport_extend id U supported u joinedPrefix
  exact ⟨all,eqn ▸ rfl,eqn ▸ rfl⟩

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator
open BorderVNP.Cube PackedHistoryCircuit

variable {dim box lanes selectors symbols R r t d link inner n w : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)

/-- A team with no complete pre-call prefix contributes zero to the positive signed
product for every cutoff. The proof extracts the prefix from any accepted machine path.
It does not require a cost bound on malformed received packet bytes. -/
theorem positiveMasked_zero_of_prefix_empty (u : Fin (R+1)) (ticks burst clock : ℕ)
    (U : PinStart gen n w) (trace : List (TeamRAM.Event w)) (z : Bank w) (saved : Memory w) :
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    Runs (pub u) mac JointHeader.bootHeader (reg u) (processorMemory F w) trace z saved →
    f.Stable (readings z) → (saved f.dst).val ≠ 0 →
    U.pub=pub u → U.routines=mac → U.bank=Function.update z 10 (saved f.dst) → U.memory=saved →
    ¬ Nonempty (U.Prefix id) → positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u=0 := by
  intro ad F f boot stable positive publicEq routines start memory empty
  by_cases tag : modeTag (w := w) G args pin ext u=0
  · exact ite_eq_left tag
  rw [positiveMaskedNativeValue,ite_eq_right tag]
  let M := processorMachine (signedProgram id) (pub u) mac (reg u) F
  have impossible : IsEmpty (NativePath M ticks burst clock) := by
    constructor
    intro path
    obtain ⟨⟨v,mv,run⟩,_⟩ := (signedProgram_execute_iff id).mp path.property.1
    obtain ⟨z',mz,first,head,_,initial,copy⟩ := Runs.seq_iff.mp boot
    obtain ⟨bs,_,body⟩ := (evaluation_startup_iff f (signedBody id) initial copy stable positive).mp run
    apply empty
    apply Nonempty.intro ∘ U.prefixOfBody id
    refine ⟨(bs,v,mv),?_⟩
    rw [publicEq,routines,start,memory,←siteLibrary_installed gen n]
    exact body
  change nativeValue M ticks burst clock=0
  simp [nativeValue]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteRawHistogram

/-! # Every in-range raw candidate has a fitted weight accumulator before its capacity check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical Finset

/-- Summing over the real cell table counts each physical source delivery exactly once. -/
theorem PhysicalImage.sum_demands {l : Layout} {m : ℕ → ℕ} {n blocks b K h : ℕ}
    {D : LengthDeclaration n l.groups} {label : Fin l.cells → Label (n+1) l.groups}
    {A : Type*} [Fintype A] {recv : A → Fin l.cells} {size : A → ℕ} (im : PhysicalImage l m blocks b K h D label recv size) :
    ∑ c ∈ range l.cells, m (l.demands+c) = ∑ i, size i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [im.demands]
  rw [sum_comm]
  simp

end Cube.GroupWeights

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeHeaderInstall CubeArena GroupWeights
open TeamContraction.JointHeader Finset Transmission Packing.Directory

variable {w : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- Reconstruct the entire incoming column and the decoded declaration directly from the slotted
geometry. This bound applies before any capacity guard or row checker runs, including at false
declarations whose values fit the header cap. -/
theorem SlottedWriter.raw_histogram_room (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ) (mac : TeamOpcode.Macros w 8)
    (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let frame := (pub 0).val
    let rows := D.directory pp lp
    let m := ISA.publish slotted frame base rows
    let raw := padded (spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs bitWidth w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs bitWidth off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) decl.1
    let wl := weightLayout a frame index
    BootPins pub f ext raw m → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings m) → readings m (frame+11)=a.cells → 0 < D.processors → 0 < D.block → D.fields ≤ 2 →
      1000000*(a.stop+3*D.teams*(D.processors*D.literal))+2*a.stop < 2^w →
      ∀ {fs out selected}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m fs out selected →
        declarationInRange decl → ∑ s ∈ range a.header.d, wl.weight (powerHeaderImage a f.dst (readings selected)) s < 2^w := by
  intro frame rows m raw physical ext index wl boot shape low copied positive blocks stride arenaFit fit count
    processors block two room es out selected labelRun valid
  obtain ⟨tr,r,ms,first,_,_,_,decodedTest⟩ := labelBoot_pinned pub f a old fresh gates outputs bitWidth off ell
    mac reg m G claims pad decl boot shape low copied positive blocks stride arenaFit fit
  have memEq := (first.unique_of_deterministic (by decide) labelRun).2.2
  subst ms
  obtain ⟨_,z,mz,_,_,decoded⟩ := decodedTest.complete valid
  let dir := LabelIndex.layout frame (readings m)
  let axis := Fin.ofNat (a.n+1) index
  have alphaFit : a.alphabet < 2^w := by
    have bound : a.alphabet ≤ a.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,stop⟩ := a.writer_order
    omega
  have image := groupImage_pinned pub mac f a old fresh G.length gates outputs bitWidth off ell reg m boot
    labelRun fit arenaFit alphaFit count positive axis decl (.ofWords z mz) decoded
  obtain ⟨nrows,columns⟩ := P.guard_columns arenaFit
  let order := finCongr (show dir.deliveryCount=rows.length from nrows).symm
  let size := fun i : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) i.val).2
  have volume : (∑ i, size i) = (rows.map Row.width).sum := by
    rw [← order.sum_comp size]
    have col (i : Fin rows.length) : size (order i)=rows[i.val].width := congrArg Prod.snd (columns i)
    simp_rw [col]
    conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
    rfl
  have source := D.populated_width pp lp processors P.fields block P.tailRoom
  have data : ∑ c ∈ range a.cells, readings mz (a.demands+c) ≤ 3*D.teams*(D.processors*D.literal) := by
    rw [show readings mz=powerHeaderImage a f.dst (readings selected) from decoded.1]
    have sumD : (∑ c ∈ range a.cells, powerHeaderImage a f.dst (readings selected) (a.demands+c))=∑ i, size i := image.sum_demands
    rw [sumD,volume]
    calc
      _ ≤ D.teams*((D.fields+1)*(D.processors*D.literal)) := source
      _ ≤ D.teams*(3*(D.processors*D.literal)) := by gcongr; omega
      _ = _ := by ring
  have rawCap := rawHistogram_le a (readings pub) f.dst frame index decl (readings selected) (.ofWords z mz) decoded
    valid valid.1 positive
  change (∑ s ∈ range a.header.d, wl.weight (readings mz) s) ≤ 1000000*(a.stop+∑ c ∈ range a.cells,
    readings mz (a.demands+c))+2*a.stop at rawCap
  rw [← (show readings mz=powerHeaderImage a f.dst (readings selected) from decoded.1)]
  exact rawCap.trans_lt ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left data _)) _).trans_lt room)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepOwnedPhysical

/-! # Genuine all-team ownership at the output of transmission and the constant installer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0487 (declaredTeam_eq)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

/-- These premises consist of the true routed buffers, the installed constant operands,
and the decoded declaration and least-coordinate checks. The program itself constructs
every assignment's native history and recovers the original assignment on every return. -/
noncomputable def SharedWriters.physicalOwnedEquiv (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs out final}
    (decode : Runs p mc HeaderDecode.program reg m es u mu)
    (minimum : Runs p mc CubeLengths.minimum u mu fs out final)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = ar.header.d) (axes : dyn.a = ar.n+1)
    (bounds : CubeLengths.Fits w (readings p) (readings mu))
    (claimed : (CubeLengths.layout (readings p) (readings mu)).claimed=dyn.dense)
    (totals : (CubeLengths.layout (readings p) (readings mu)).totals=dyn.totals)
    (coords : (CubeLengths.layout (readings p) (readings mu)).coordinates=dyn.a)
    (chosen : (CubeLengths.layout (readings p) (readings mu)).chosen=decl.1.val)
    (stored : CubeLengths.StoredRows (readings mu) dyn.dense decl.2) :
    OwnedRuns ar pub mac (fun u => (installed u).val.2.1) (fun u => (installed u).val.2.2) ≃
      Matching ar owners decl (f.receivedRows g group) := by
  let regs u := (installed u).val.2.1
  let mem u := (installed u).val.2.2
  apply ownedEquiv ar owners decl (f.receivedRows g group) pub mac regs mem
  · intro z
    let F := ownedHistory ar pub mac regs mem z
    have handoff : OwnedHandoff f g src ar decl group template id count F :=
      ⟨fun _ => rfl,fun _ => rfl,banks,spacing,room,table,fp,source,fit,fields,
        fun u => ⟨_,(installed u).property⟩⟩
    obtain ⟨⟨q,obs,_⟩,_⟩ := writer.recover_owned_family ar decl label recv dataWidth group F
      scheduled symbols handoff copies labels packets dyn decode minimum fits atFrame primary header
      totalsRoom separate sumRoom radix axes bounds claimed totals coords chosen (claimed.symm ▸ stored)
    exact ⟨q,obs.allocation.symm ▸ obs⟩
  · intro q u
    have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property.1
    have equal := declaredTeam_eq (R := R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv dataWidth
      (Routed.physicalShared owners q.val)
    have assigned : group=owners q.val.1 := scheduled.trans
      ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans equal)
    have emits := (Routed.encode_shared owners q.val).symm.trans q.property.2
    obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
      banks spacing (room u) (table u) (fp u) (source u) (fit u) (fields u) (installed u).property
    exact ar.replaySetup owners Fin.valEmbedding q.val u (H u).pub (mem u) decl (f.receivedRows g group)
      shape emits (room u) (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using words)
      (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using views)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedPrefixDomain

/-! # The public domain of jointly returning native preparations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped BigOperators Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X : Type} {positive : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)

/-- A shared exterior has pre-call support if it agrees at startup and every
team can finish its preparation on the physical banks supplied by that startup. -/
def preCallSupport (id : TableEntry axes b h K s → ℕ) (x : X) : Prop :=
  ∃ hx : positive x, jointSupport id (U ⟨x,hx⟩)

/-- Extract the local returning prefixes on the supported part of the
ordinary exterior type used to index the evaluated column. -/
theorem preCallSupport_iff (x : X) (hx : positive x) :
    preCallSupport U id x ↔ jointSupport id (U ⟨x,hx⟩) :=
  ⟨fun ⟨_,r⟩ => r,fun r => ⟨hx,r⟩⟩

/-- On a shared exterior that passes startup and lacks joint support, the
native product vanishes as soon as each missing prefix excludes an accepting
run on its team. This criterion includes all prefixes with zero reader value. -/
theorem product_zero_off_support (x : X) (hx : positive x) (bad : ¬ preCallSupport U id x)
    (value : Fin (R+1) → ℤ)
    (missing : ∀ u, ¬ Nonempty ((U ⟨x,hx⟩ u).Prefix id) → value u = 0) : ∏ u, value u = 0 := by
  classical
  have empty : ¬ ∀ u, Nonempty ((U ⟨x,hx⟩ u).Prefix id) :=
    fun all => bad ((preCallSupport_iff U x hx).2 all)
  obtain ⟨u,none⟩ := not_forall.mp empty
  exact Finset.prod_eq_zero (Finset.mem_univ u) (missing u none)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenProfileTable

/-! # Canonical histories and returned words of the fixed-address frozen table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "w" => 60*logWidth r n
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "source" => plan.frozenStart G order position σ
local notation3 (prettyPrint := false) "geo" => (plan.execute G order position σ).choose
local notation3 (prettyPrint := false) "seed" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation "header" => WorkWords.grouped (CoverScale.sites (Cube D) (d+1))
  (copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < «m»)
    {reserve outs field : ℕ} (widths : ℕ → ℕ)
    (slots : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan S) widths T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins S (d+1) (60*logWidth r n)
      (Boundary.seedFormat G order position copies) T) (Fin outs × Fin field))
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "steps" => plan.compiled.tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "hist" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "ord" => broadcastOrder (fan S) widths slots T
local notation3 (prettyPrint := false) "code" => (M).nativeCode seed geo x rfl widths slots fits
local notation3 (prettyPrint := false) "tab" ceiling => reservedGeometryTable hist ord fits emit x ceiling

/-- The physical fixed-address table accepts exactly one original history code.
Quantification includes every unused broadcast bit and every failed inner guard. -/
theorem frozenProfile_valid (ceiling : ℕ) (word : Fin reserve → Bool) :
    GeometryOutput.validBit (tab ceiling) (Sum.elim word Fin.elim0)=true ↔
      ∃! q : (packHistory seed (M).epoch T).Index, (code q).val=word := by
  have same := Boundary.seedTapeFrame_geometry S plan G order position geo x
  exact ((reserved_semantics hist ord fits emit x ceiling word).1).trans
    (plan.compiled.tapeCode_valid fmt header key wr hm source geo x same seed rfl widths slots fits word)

/-- On the unique accepted history, the interpreter reads the emitter on the
complete augmented terminal state for that very history. This includes all
immutable rows, private array widths and returned sparse public fields. -/
theorem frozenProfile_words (ceiling : ℕ) (q : (packHistory seed (M).epoch T).Index) :
    nativeTableWords (tab ceiling) (code q).val = fun i => ParseBatchSort.value (fun j =>
      emit.eval (Sum.elim (Sum.elim x (code q).val)
        (output steps T le_rfl (repeatLeaf (fan S) source T) x ((M).packBits seed T le_rfl q))) (i,j)) := by
  have words := (reserved_semantics hist ord fits emit x ceiling (code q).val).2
  unfold emittedWords at words
  rw [(M).nativeCode_readProfile seed geo x rfl widths slots fits q] at words
  exact words

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
