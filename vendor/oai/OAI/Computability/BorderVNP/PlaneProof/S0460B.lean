module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0454
public import OAI.Computability.BorderVNP.PlaneProof.S0408B
public import OAI.Computability.BorderVNP.PlaneProof.S0300
public import OAI.Computability.BorderVNP.PlaneProof.S0451
public import OAI.Computability.BorderVNP.PlaneProof.S0451B
public import OAI.Computability.BorderVNP.PlaneProof.S0453B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRawArenaRoles

/-! # Native returning roles preserve the raw scan's actual source and cursors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter OwnedStages CellDispatch

variable {a : Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- Actual received selector-prefix words in every directed view incident with the team. -/
def Layout.RawPrefixes (a : Layout) {w : ℕ} (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (owner : Fin a.header.d → ℕ) (raw : Symbols a.header.d → List Bool) (original : Memory w) : Prop :=
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  ∀ p high, owner (oriented p high).1 = team →
    (raw p).length = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h ∧
      Resident (source l a.powerBase a.n) original (l.view (key (oriented p high))) (raw p)

private theorem strictRoleReturn (P : a.RawInputs frame team decl copies owner pub original)
    {raw : Symbols a.header.d → List Bool} (views : a.RawPrefixes frame team decl owner raw original)
    (p : Symbols a.header.d) (high : Bool) (owned : owner (oriented p high).1 = team) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) → readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (strictRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n a.header.d a.header.blocks ∧
      readings t 22 = q ∧ readings t 23 = a.header.d*a.header.d := by
  intro l q src same cursor prep run
  obtain ⟨_,u,mu,_,_,side,checker⟩ := seq_split run
  obtain ⟨len,bits⟩ := views p high owned
  obtain ⟨z,keep,ctrl,_,out,S,_,stored⟩ := P.strictSide p high (raw p) owned same cursor prep len (bits.congr same) side
  let v := a.checkAddresses
  have test := (LocalRow.strictChecked_run pub mac u mu (v.layout a.header.d a.header.blocks a.b a.h) decl.1 p
    a.b a.h a.K a.s v.actual v.claimed S decl.2 z.loaded z.actual z.claimed z.table z.space rfl
    P.labelsFit P.packetFit P.capFit stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checker
  have ret := test.2
  refine ⟨fun x hx => (Fin.ext (ret.outside x (P.checkSafe x hx))).trans (keep x hx),?_,
    ret.cursor.trans ((congrArg Fin.val (ctrl 22 (by decide) (by decide))).trans prep.cursor),
    ret.bound.trans ((congrArg Fin.val (ctrl 23 (by decide) (by decide))).trans prep.bound)⟩
  have restore : readings t 7 = readings u 7 := ret.vertex
  rw [restore,out,cursor]
  simp only [l,q,strictVertices,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

private theorem diagonalRoleReturn (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (g,g)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) → TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (diagonalRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = a.header.d*a.header.d := by
  intro l q src same prep run
  let A := a.addressData decl.1 copies
  have ready := diagonal_ready P.seed P.allocation g r ((Nat.le_add_right ..).trans P.capacity) same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  obtain ⟨_,vert,cur,bound,_,_,safe,_⟩ := diagonal_role_recover (l := l) (A := A) g ready
    (fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase)) (P.image.transfer same) P.checker P.labelsFit P.capFit P.afterScratch
    P.allocation.orderSingles P.checkSafe run
  exact ⟨safe,vert,cur.trans prep.cursor,bound.trans prep.bound⟩

/-- Invert the real branch selected by the quotient and remainder. Both directed
orientations are included, even when a single team owns both symbols. -/
theorem Layout.RawInputs.visit (P : a.RawInputs frame team decl copies owner pub original)
    {raw : Symbols a.header.d → List Bool} (views : a.RawPrefixes frame team decl owner raw original)
    (q : Fin (a.header.d*a.header.d)) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let src := source l a.powerBase a.n
    wordOwner owner (q.val/l.d) = team → (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q.val →
    TeamRowPrepare.ReadyRow l (readings m) q.val (.ofWords r m) →
    Runs pub mac (if q.val/l.d = q.val%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+(if q.val/l.d = q.val%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) ∧
      readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
  intro l src owned same cursor prep run
  let v := pairAt a.header.d q
  have keyAt : key v = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have digits := key_digits v
  rw [keyAt] at digits
  change wordOwner owner (q.val/a.header.d) = team at owned
  have owns : owner v.1 = team := by simpa only [digits.1,wordOwner,dite_eq_left v.1.isLt] using owned
  have eqn : q.val/l.d = q.val%l.d ↔ v.1 = v.2 := by
    change q.val/a.header.d = q.val%a.header.d ↔ _
    rw [digits.1,digits.2]; exact ⟨Fin.ext,congrArg Fin.val⟩
  have strict (p : Symbols a.header.d) (high : Bool) (order : oriented p high = v) (different : v.1 ≠ v.2) :
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
        readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
    have ho := order.symm ▸ owns
    have k : key (oriented p high) = q.val := (congrArg key order).trans keyAt
    have path := (ite_eq_right (different ∘ eqn.mp)) ▸ run
    have ret := strictRoleReturn P views p high ho same (k.symm ▸ cursor) (k.symm ▸ prep) path
    exact ⟨ret.1,ret.2.1,ret.2.2.1.trans k,ret.2.2.2⟩
  rcases lt_trichotomy v.1 v.2 with lo | eq | hi
  · rw [ite_eq_right (lo.ne ∘ eqn.mp)]
    exact strict ⟨v,lo⟩ false rfl lo.ne
  · rw [ite_eq_left (eqn.mpr eq),Nat.add_zero]
    have k : key (v.1,v.1) = q.val := by rw [eq,show (v.2,v.2) = v from Prod.ext eq.symm rfl]; exact keyAt
    have path := (ite_eq_left (eqn.mpr eq)) ▸ run
    have ret := diagonalRoleReturn P v.1 same (k.symm ▸ prep) path
    exact ⟨ret.1,ret.2.1,ret.2.2.1.trans k,ret.2.2.2⟩
  · rw [ite_eq_right (hi.ne' ∘ eqn.mp)]
    exact strict ⟨v.swap,hi⟩ true rfl hi.ne'

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalChosenSignedExtension

/-! # Actual boot operands shared by the cube and signed residue reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP.BurstRAM RoutingISA Branch Crossing TeamContraction TeamContraction.ProcessorSlots
open ResidueBox ResiduePins GeometryAdvice DiagonalResidueRAM PackedHistoryCircuit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0290 (PinClear.read)

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally w width : ℕ}
variable (reader : ChosenReader chart (teams+1) r multBits tally w width)
variable (l : SignedTaskArena.Layout) (A : StartupArena) (valuation entry totals raw team subtotal : ℕ)
    (old : Fin 81 → Word w) (fresh profile gates outputs bits off ell d n blocks b h t : ℕ)
local notation "signed" => l.extension raw team subtotal old
local notation "overlay" => fun v => CubeHeaderInstall.jointFields v fresh profile gates outputs bits off ell d n blocks b h t
local notation "initial" => CubeHeaderInstall.pinFields signed (Allocation.stop fresh profile gates outputs bits w)
  d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h t)
local notation "ext" => Allocation.fields initial fresh profile gates outputs bits off ell
local notation "packet" => reader.packetAt (ReaderPlacement.inArena A valuation entry totals ext)

/-- The actual stripe allocation and signed task directory define one reference
packet. On this packet the pinned cube fields have exactly the table used by
the cube checker and the residue reader has its required full extension. -/
theorem ChosenReader.signedStartup_packet :
    (packet).extension = overlay (l.cube.extension signed) ∧
    packet = reader.nativePacket valuation entry A.ibase A.hbase totals (l.extension raw team subtotal (overlay old)) := by
  constructor
  · rw [l.cube_extension_signed raw team subtotal old]
    rfl
  · exact congrArg (reader.nativePacket valuation entry A.ibase A.hbase totals)
      (l.extension_joint raw team subtotal old fresh profile gates outputs bits off ell d n blocks b h t)

/-- On every real post-boot memory the copied primary fields and common header
satisfy the cube checker and the same 81 words give all signed task controls. -/
theorem ChosenReader.signedStartup_boot {L : Pins.Layout}
    {F : Pins.ProcessorFields L} {f : BroadcastFrame} {loc : AdviceLayout}
    {pub : Arg → Word w} {header : List Bool} {reg : Bank w} {mem : Memory w}
    (boot : JointHeader.BootHeaderState F f loc packet pub header reg mem) :
    LocalRow.BootPins pub f (overlay (l.cube.extension signed)) header mem ∧
    ∀ j : Fin 81, mem ((pub 0).val+31+j.val) = l.extension raw team subtotal (overlay old) j := by
  have installed := reader.signedStartup_packet l A valuation entry totals raw team subtotal old
    fresh profile gates outputs bits off ell d n blocks b h t
  refine ⟨⟨boot.frame.broadcast.1,boot.frame.broadcast.2.1,boot.frame.broadcast.2.2.2.2.2.2,
    fun j => (boot.extension j).trans (congrFun installed.1 j),boot.header⟩,?_⟩
  intro j
  exact (boot.extension j).trans (congrArg (fun p => ReferencePacket.extension p j) installed.2)

/-- After the guessed pin writes and arbitrary successful geometry reconstruction,
the actual whole lower bank (including the residue advice), indexed cube operands
and signed tally operands still come from the one common boot. -/
theorem ChosenReader.signedStartup_afterGeometry {u : Fin A.teams} {adviceOffset : ℕ}
    {f : BroadcastFrame} {loc : AdviceLayout} {pub : Arg → Word w} {header : List Bool} {reg : Bank w}
    {F : Pins.ProcessorFields (A.operands u adviceOffset packet).layout}
    {before after : Memory w} (boot : JointHeader.BootHeaderState F f loc packet pub header reg before)
    (guess : ℕ → Bool) (sameFrame : (pub 0).val=A.frame)
    (copyEnd : f.dst+header.length ≤ A.ibase)
    (keep : ∀ i < A.next, after i = Pins.preparedMemory (A.operands u adviceOffset packet).layout guess before
      (A.operands u adviceOffset packet).layout.count i) :
    (∀ i < A.ibase, after i = before i) ∧
    LocalRow.BootPins pub f (overlay (l.cube.extension signed)) header after ∧
    ∀ j : Fin 81, after ((pub 0).val+31+j.val) = l.extension raw team subtotal (overlay old) j := by
  have clear : PinClear (A.operands u adviceOffset packet).layout 0 A.ibase := by
    refine ⟨Or.inl (Nat.zero_add _).le, Or.inl ?_⟩
    change 0+A.ibase ≤ A.ibase+A.count
    omega
  have low : ∀ i < A.ibase, after i = before i := by
    intro i hi
    have room : A.ibase ≤ A.next := by unfold StartupArena.next StartupArena.hbase; omega
    exact (keep i (hi.trans_le room)).trans (by simpa only [Nat.zero_add] using PinClear.read clear guess before i hi)
  have frameRoom : (pub 0).val+112 ≤ A.ibase := by
    rw [sameFrame]
    unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  obtain ⟨pins,fields⟩ := reader.signedStartup_boot l A valuation entry totals raw team subtotal old
    fresh profile gates outputs bits off ell d n blocks b h t boot
  exact ⟨low,pins.below frameRoom copyEnd (fun i hi => congrArg Fin.val (low i hi)),fun j =>
    (low _ (by have := j.isLt; omega)).trans (fields j)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenBoundaryProjection

/-! # All-word geometry of the initial, prepared and returned frozen frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (t : ℕ) (ht : t<T)

local notation3 "geo" j => S.source.StatePins S.last (S.high (offset S start t))
  (fun z => (before S start t z).sites) (fun z => (before S start t z).edges) w j
local notation3 "outer" j => Boundary.Pins S start (boundaryShape S start) w j
local notation3 "full" j => outerPins S start w base j

/-- Every geometry bit entering the inner history is the original subdivision
bit, for arbitrary child words including all padding and tape payloads. -/
theorem tapePre_geometry (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)
    (x : Fin (fan S) × (full t) → Bool) (i : Fin (fan S)) (j : geo 0) :
    (R.tapePre base t ht ports fit).eval x (i,.inl (.inl j)) =
      (R.machine t ht).pre.eval (fun z => x (z.1,.inl (.inl z.2))) (i,j) :=
  (R.tapePre_width base t ht ports fit x i (.inl j)).trans
    ((R.atLevel t ht).widthPre_geo rfl ports fit (fun i z => x (i,.inl z)) i j)

/-- The final placement uses exactly the original child and root geometry
for every input, including roots produced by rejected histogram words. -/
theorem tapePost_geometry (x : Fin (fan S) × (full t) → Bool) (y : stagePins S start w base t S.rounds → Bool)
    (j : outer (t+1)) :
    (R.tapePost base t ht).eval (Sum.elim x y) (.inl (.inl j)) =
      (R.machine t ht).post.eval (Sum.elim (fun z => x (z.1,.inl (.inl z.2))) (fun z => y (.inl (.inl z)))) j :=
  (forwardRoot_post (R.atLevel t ht).widthPost x y (.inl j)).trans
    ((R.atLevel t ht).widthPost_geo (fun z => x (z.1,.inl z.2)) (y ∘ Sum.inl) j)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch Shortening Packing Packing.Inherited Packing.Inherited.FrozenTape
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open SelectedSchedule TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable {σ : Type} [Fintype σ] (f : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*logWidth r n) 0))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
/-- The actual initialized tape and width fields project to the geometric
bottom frame on every public input assignment. -/
theorem seedTapeFrame_geometry (x : σ → Bool) :
    (seedTapeFrame S plan G order position f).eval x ∘ (fun j => .inl (.inl j)) = f.eval x := by
  have first : (seedTapeFrame S plan G order position f).eval x ∘ Sum.inl =
      (seedWidthFrame S plan f).eval x := funext fun j => parallelFrame_eval_inl ..
  have second : (seedWidthFrame S plan f).eval x ∘ Sum.inl = f.eval x := by
    unfold seedWidthFrame
    exact WorkWords.BottomPrep.frame_geometry ..
  exact (congrArg (· ∘ Sum.inl) first).trans second

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativePhysicalWindow

/-! # Phase charges on the actual signed evaluator after a positive common tag -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally

variable {dim box lanes selectors symbols w k : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
variable (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)

local notation "mac" => install gen n routines
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)

/-- Construct the residual window when the authenticating profile already includes the
charged startup and pins. This permits one measured bound for the initial geometry,
published directory, group scheduler and actual routing passes together. -/
def SignedStageWindow.ofJoinedCharges (used limit core beforeTicks argumentsCalls tallyTicks readerTicks : ℕ)
    (fits : core+beforeTicks+argumentsCalls+tallyTicks+readerTicks ≤ limit)
    (routeFit : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
        used+traceCost (pins b).val.1+traceCost p.val.1+traceCost z.val.1 ≤ core+beforeTicks)
    (arguments : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
      ∀ a : Returns args pub mac z.val.2.1 z.val.2.2,
        traceCost a.val.1+privateDirectoryTicks pub a.val.2.2 ≤ argumentsCalls)
    (tally : ∀ b (p : SignedPreps id pub routines gen n s m pins b)
      (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac c.val.2.1 c.val.2.2),
        traceCost z.val.1 ≤ tallyTicks)
    (reader : ∀ b (x : SignedExpansions id pub routines gen n s m pins b)
      (z : Returns leadEntry pub mac x.val.2.1 x.val.2.2), traceCost z.val.1 ≤ readerTicks) :
    SignedStageWindow id pub routines gen n s m pins used limit where
  tallyTicks := tallyTicks
  readerTicks := readerTicks
  tally := tally
  reader := reader
  fitted := by
    intro b p
    obtain ⟨pre,z,a,output,measured⟩ := preparation_charges epochPlacement groups args p
    rw [output,measured]
    have hz := routeFit b pre z
    have ha := arguments b pre z a
    omega

/-- Construct the actual residual window from measured before-route, core, argument/call,
tally and reader allowances. Each dependent state is the output of the preceding native
code. A prepared prefix still contributes to the finite prefix domain when a later test fails. -/
def SignedStageWindow.ofCharges (used limit core beforeTicks argumentsCalls tallyTicks readerTicks : ℕ)
    (fits : core+beforeTicks+argumentsCalls+tallyTicks+readerTicks ≤ limit)
    (before : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
        traceCost p.val.1 ≤ beforeTicks)
    (coreFit : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
        used+traceCost (pins b).val.1+traceCost z.val.1 ≤ core)
    (arguments : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
      ∀ a : Returns args pub mac z.val.2.1 z.val.2.2,
        traceCost a.val.1+privateDirectoryTicks pub a.val.2.2 ≤ argumentsCalls)
    (tally : ∀ b (p : SignedPreps id pub routines gen n s m pins b)
      (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac c.val.2.1 c.val.2.2),
        traceCost z.val.1 ≤ tallyTicks)
    (reader : ∀ b (x : SignedExpansions id pub routines gen n s m pins b)
      (z : Returns leadEntry pub mac x.val.2.1 x.val.2.2), traceCost z.val.1 ≤ readerTicks) :
    SignedStageWindow id pub routines gen n s m pins used limit :=
  SignedStageWindow.ofJoinedCharges id pub routines gen n s m pins used limit core beforeTicks argumentsCalls tallyTicks readerTicks
    fits (fun b p z => by have hp := before b p; have hz := coreFit b p z; omega) arguments tally reader

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
