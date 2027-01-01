module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0457
public import OAI.Computability.BorderVNP.PlaneProof.S0459B
public import OAI.Computability.BorderVNP.PlaneProof.S0398
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0460
public import OAI.Computability.BorderVNP.PlaneProof.S0402
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0440B
public import OAI.Computability.BorderVNP.PlaneProof.S0458B
public import OAI.Computability.BorderVNP.PlaneProof.S0460B
public import OAI.Computability.BorderVNP.PlaneProof.S0390
public import OAI.Computability.BorderVNP.PlaneProof.S0412
public import OAI.Computability.BorderVNP.PlaneProof.S0435B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativePositivePacket

/-! # Positive teams at the actual post-broadcast signed packet state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open BorderVNP.Cube CellMacro.Generator

variable {dim box lanes selectors symbols w d : ℕ}

/-- Boot information carried into the positive program. The 31 scalar words,
81 extension words, packed entry circuit, reference index and copied common header
all come from the executed startup on the original processor fields. -/
structure PositivePacketBoot (L : Layout) (F : ProcessorFields L) (f : BroadcastFrame)
    (p : ReferencePacket w d) (pub : Arg → Word w) (a : UnitAddresses)
    (initial : Memory w) (used : ℕ) (saved : Memory w) : Prop where
  spent : used ≤ jointBudget a.advice.count w+f.readTicks+2
  input : F.ContainsInput saved
  frame : Frame L (readings pub) (readings saved)
  copied : ∀ j < a.header, readings saved (a.dst+j) = readings initial (f.addr f.partner j)
  packet : ∃ m, PacketFrame L f a.advice p.entry.length w (readings pub) (readings m) ∧
    (∀ i : Fin 81, m ((pub 0).val+31+i.val) = p.extension i) ∧
    DiagonalTallyBits.WordsAt m a.advice.dst (p.entry.map wordBits) ∧
    (∀ i : Fin d, m (a.starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
    (∀ i : Fin 31, m ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    readings saved = f.copied (readings m) f.header

/-- Exact cost, choice spelling and scratch memory of every true substituted pin
return used for the positive team's prefix dictionary. -/
def PositivePinOutputs {k : ℕ} (L : Layout) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (E : (Fin k → Bool) ≃ Pins.Return pub mac s m) : Prop :=
  ∀ b, (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
    traceCost (E b).val.1 ≤ pinSetup.slots+17*L.count+1 ∧
    (∀ e ∈ (E b).val.1, e.sign = .plus) ∧ Ready L L.count (E b).val.2.1 ∧
    (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count

/-- Measured continuation evidence on the actual startup and pin state. -/
structure PositiveContinuation (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (n : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {k : ℕ} (E : (Fin k → Bool) ≃ Pins.Return pub (install gen n mac) s m) (used limit : ℕ) where
  /-- Packed private inputs on the true native directory. -/
  cells : ∀ b (p : SignedPreps id pub mac gen n s m E b), GeneratedCells gen n pub p.val.2.2
  /-- Actual allocation of all rows read by private cell calls. -/
  room : ∀ b (p : SignedPreps id pub mac gen n s m E b), let f := CellDispatch.Frame.ofMemory pub p.val.2.2
    f.base+3*f.count ≤ 2^w
  /-- The real phase costs fit the original cutoff with the startup already charged. -/
  window : SignedStageWindow id pub mac gen n s m E used limit

/-- Every agreeing positive tag selects a real positive team, including when its
bounded body has signed value zero. The pin bijection is constructed by executing the
native pin code; the continuation evidence is evaluated in precisely this saved state. -/
theorem positiveMasked_team (physical : UniversalMachine.Program) {R r a link n e : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (cap : TeamScales.width n (1/2) ≤ S.burst.val) :
    let P := (withStartup (signedBody id)).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let ad := args u
    let f := G.transferFrame u ad.header ad.dst
    let L := G.pinLayout u ad.ibase ad.hbase ad.starbase
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let pub := S.publicWords u
    let initial := processorMemory F w
    let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    ad.Fitted G u (pack u) pub (adviceOffsetWith physical r 32 64 w n) →
    jointBudget ad.advice.count w+f.readTicks+2 ≤ S.limit.val →
    LoopFits w L → modeTag (w := w) G args pin ext u ≠ 0 → f.Agrees (readings initial) →
    (∀ used b mb, PositivePacketBoot L F f (pack u) pub ad initial used mb →
      ∀ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub (install gen n mac) b mb,
      PositivePinOutputs L pins → Nonempty (PositiveContinuation id gen n pub mac b mb pins used S.limit.val)) →
    ∃ T : PositiveTeam id gen n w,
      T.pub = pub ∧ T.routines = mac ∧ T.limit = S.limit.val ∧ T.burst = S.burst.val ∧
      T.guessWidth = L.guessWidth ∧ PositivePinOutputs L T.pins ∧
      PositivePacketBoot L F f (pack u) pub ad initial T.used T.memory ∧
      positiveMaskedNativeValue G (signedBody id) mac S.publicWords S.registers args pin S.limit.val
        S.burst.val (n^25) ext u =
        boundedValue (signedBody id) T.pub (install gen n T.routines) T.bank T.memory (T.limit-T.used) T.burst (n^25) := by
  intro P G ad f L F pub initial mac ready time fits tag good stages
  have replay := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext ad.header ad.dst
    ad.ibase ad.hbase ad.starbase pub mac (S.registers u) ad.advice (signedBody id) (signedBody_withoutAccept id)
    S.limit.val S.burst.val (n^25) ready.operands ready.physical ready.gather ready.extended
    ready.literalOffset ready.packet ready.reference tag time
  obtain ⟨used,b,mb,cost,input,frame,copy,packet,eq⟩ := replay.2 good
  have boot : PositivePacketBoot L F f (pack u) pub ad initial used mb := ⟨cost,input,frame,copy,packet⟩
  obtain ⟨stride,count,width,_⟩ := ready.pinRoom
  have regRoom : readings pub 0+24 < 2^w := by
    have before := ready.physical.frame
    have after := ready.physical.out
    change (pub 0).val+31 ≤ f.dst at before
    change f.dst+f.header < 2^w at after
    change (pub 0).val+24 < 2^w
    omega
  obtain ⟨pins,outputs⟩ := preparePins_exact L pub (install gen n mac) mb b frame regRoom
    (show 0<L.teams by change 0<R+1; omega) stride count width fits
  obtain ⟨c⟩ := stages used b mb boot pins outputs
  let T : PositiveTeam id gen n w :=
    ⟨pub,mac,b,mb,L.guessWidth,pins,used,S.limit.val,S.burst.val,cap,by change (pub 0).val+24 < 2^w at regRoom; omega,
      c.room,c.cells,c.window⟩
  refine ⟨T,rfl,rfl,rfl,rfl,rfl,outputs,boot,?_⟩
  rw [positiveMaskedNativeValue,ite_eq_right tag]
  change packetNative G (signedBody id) mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u =
    boundedValue (signedBody id) pub (install gen n mac) b mb (S.limit.val-used) S.burst.val (n^25)
  have installed : mac = install gen n mac := siteLibrary_installed gen n
  rw [← installed]
  exact eq

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepJoint

/-! # The actual joint route inside the signed preparations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0460 (prepared schedule_native preparation_iff cut)

variable {dim b h K sym w : ℕ} (id : TableEntry dim b h K sym → ℕ)

private noncomputable abbrev inputs := signedInputs id (TeamRows.ownedGroups dim b h K sym)

variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- At a valid fitted profile, erase its sole public return and separate the real
route from every subsequent local packet, report and private argument preparation. -/
noncomputable def fixedScheduleEquiv (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) :
    (Σ r : Returns route pub mac p.val.2.1 p.val.2.2, Returns (inputs id) pub mac r.val.2.1 r.val.2.2) ≃
      Returns (prepared id) pub mac s m := by
  let go (v : Σ r : Returns route pub mac p.val.2.1 p.val.2.2, Returns (inputs id) pub mac r.val.2.1 r.val.2.2) :
      Returns (prepared id) pub mac s m :=
    ⟨(p.val.1++(v.1.val.1++v.2.val.1),v.2.val.2),
      (preparation_iff id pub mac).mpr (p.property.seq (v.1.property.seq v.2.property))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨r,z⟩ ⟨r',z'⟩ eq
    have same : (p.val.1++(r.val.1++z.val.1),z.val.2) = (p.val.1++(r'.val.1++z'.val.1),z'.val.2) :=
      congrArg Subtype.val eq
    obtain ⟨head,last⟩ := Prod.mk.inj same
    obtain ⟨rfl,h⟩ := cut pub mac r r' (List.append_cancel_left head)
    exact congrArg (Sigma.mk r) (Subtype.ext (Prod.ext h last))
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨t,mt,a,rest,rfl,start,later⟩ := Runs.seq_iff.mp ((preparation_iff id pub mac).mp run)
    have same := congrArg Subtype.val (return_eq_of_empty pub mac (schedule_native ..) p ⟨(a,t,mt),start⟩ empty)
    change p.val = (a,t,mt) at same
    obtain ⟨u,mu,b,c,rfl,rt,localRun⟩ := Runs.seq_iff.mp later
    let routeReturn : Returns route pub mac p.val.2.1 p.val.2.2 :=
      ⟨(b,u,mu),by rw [same]; exact rt⟩
    let suffix : Returns (inputs id) pub mac routeReturn.val.2.1 routeReturn.val.2.2 := ⟨(c,z,mz),localRun⟩
    exact ⟨⟨routeReturn,suffix⟩,Subtype.ext (by change (p.val.1++(b++c),z,mz) = _; rw [same])⟩

/-- Reindex pointwise chosen routes and their continuations by one all-team
route family and one local continuation on each team's own post-route state. -/
private def simultaneous {U : Type*} {Route : U → Type*} {Local : ∀ u, Route u → Type*} :
    ((u : U) → Σ r : Route u, Local u r) ≃ Σ r : (u : U) → Route u, (u : U) → Local u (r u) where
  toFun p := ⟨fun u => (p u).1,fun u => (p u).2⟩
  invFun p u := ⟨p.1 u,p.2 u⟩
  left_inv p := by funext u; rfl
  right_inv _ := rfl

variable {U : Type*} {pubs : U → Arg → Word w} {macs : U → TeamOpcode.Macros w 8}
    {banks : U → Bank w} {mems : U → Memory w}

/-- For each actually routed assignment, the remaining fibers contain exactly
the local owned-group and report paths on its physically realized memory. -/
noncomputable def jointRouteCut (publicRun : ∀ u, Returns (schedule dim K h) (pubs u) (macs u) (banks u) (mems u))
    (empty : ∀ u, (publicRun u).val.1.flatMap TeamRAM.Event.choices=[]) :
    ((u : U) → Returns (prepared id) (pubs u) (macs u) (banks u) (mems u)) ≃
      (Σ z : (u : U) → Returns route (pubs u) (macs u) (publicRun u).val.2.1 (publicRun u).val.2.2,
        (u : U) → Returns (inputs id) (pubs u) (macs u) (z u).val.2.1 (z u).val.2.2) :=
  (Equiv.piCongrRight fun u => (fixedScheduleEquiv id (publicRun u) (empty u)).symm).trans simultaneous

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns

/-! # Per-execution physical header inversion, including zero-valued continuations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator ProcessorSlots Routing JointHeader

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
variable {L : WireLayout (R+1) r link}
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

/-- The actual initial reference word of a team is the bit in that very team's
reference-partner block. This read precedes all local path weights. -/
theorem modeTag_observed (args : Fin (R+1) → UnitAddresses) (u : Fin (R+1)) (hw : 0<w)
    {base : ℕ} (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (size : (args u).header = L.header) :
    ∃ (block : Block (R+1)) (positive : 0<L.header),
      modeTag (w:=w) G args pin ext u = ((L.exteriorEquiv ext).broadcast block ⟨0,positive⟩).toNat := by
  let f := G.transferFrame u (args u).header (args u).dst
  obtain ⟨ne,lt⟩ := f.partner_spec L.three
  let v : Fin (R+1) := ⟨f.partner,lt⟩
  have diff : u ≠ v := fun eq => ne (congrArg Fin.val eq.symm)
  let a := args u
  let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
  have bound := fit.branch.trans_eq size
  exact ⟨blockOf u v diff,bound,G.read_message_header L u v diff pin ext a.ibase a.hbase a.starbase
    (processorMemory F w) (F.containsInput_initial w) hw ⟨0,bound⟩⟩

/-- Every collection of actual returning header copies on the positive branch has
one parse. The conclusion is per execution and also applies to a zero-valued
residue continuation or to opposing signs elsewhere in the same coefficient. -/
theorem positive_prefix_parsed (header : ReturnedHeaders G pin ext L w) (args : Fin (R+1) → UnitAddresses)
    (u : Fin (R+1)) (base : ℕ) (hw : 0 < w) (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (size : (args u).header = L.header) (positive : modeTag (w:=w) G args pin ext u ≠ 0)
    (exactWidth : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally) :
    ∃! p : Fields, (∀ block, JointHeader.observed L ext block = p.bits) ∧
      ∀ i, let m := (header.returned i).val.2.2
        FlatAt m (header.dest i) p.bits ∧ PackedHistoryCircuit.profileRAM m (header.dest i) = p.profile ∧
        FlatAt m (header.dest i+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
        DiagonalTallyBits.WordsAt m (header.dest i+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords := by
  obtain ⟨fixed,room,bit⟩ := modeTag_observed (G:=G) (pin:=pin) (ext:=ext) args u hw fit size
  have on : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ = true := by
    cases z : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ with
    | false => exact (positive (bit.trans (congrArg Bool.toNat z))).elim
    | true => rfl
  have tag : (JointHeader.observed L ext fixed).head? = some true := by
    change (List.ofFn ((L.exteriorEquiv ext).broadcast fixed)).head? = some true
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn]
    exact congrArg some on
  obtain ⟨common,copied⟩ := JointHeader.observed_of_returns fixed header.ibase header.hbase header.starbase header.dest
    header.args header.macros header.regs header.input hw header.physical header.resident header.room header.returned
  obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse (JointHeader.observed L ext fixed)
    ((JointHeader.observed_length ..).trans exactWidth) tag
  refine ⟨p,⟨fun b => (congrArg List.ofFn (broadcast_eq common b fixed)).trans parse.symm,?_⟩,?_⟩
  · intro i m
    have read : FlatAt m (header.dest i) p.bits := parse.symm ▸ copied i
    exact ⟨read,p.copied hw read⟩
  · intro q h
    exact unique q (h.1 fixed).symm

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowGroupPrefix

/-! # Checked execution of the first seven public scheduling stages in the fixed arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader Finset

/-- From the physical primary words and copied declaration, execute label selection,
directed intervals, powers, the static and dynamic header, the first-minimum test and
checked group assignment. Surplus declaration codes reject before any group arithmetic. -/
theorem groupPrefix_of_arena {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (r X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelTicks := labelPrefixCost frame (readings m)
    let wl := weightLayout a frame (readCode (a.n+1) decl.1)
    let tl := teamLayout a r
    BootPins pub f ext raw m → a.header = physical → frame+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 0 < a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → LabelPrefixFits frame w (readings m) →
      readings m (frame+11) = a.cells → f.teams = r+1 → a.teams = r+1 → (old 0).val = X →
      1000000 < 2^w → 1000000*X*(r+1) < 2^w →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ BootPins pub f ext raw selected ∧
        (∀ x < a.publicBase, readings selected x = readings m x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner r (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        (declarationInRange decl → (∑ i ∈ range a.header.d, wl.weight input i) < 2^w) →
          TestRun pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) reg m
            ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
              (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
                (TeamBudget.setup.slots+(r+1)*(TeamBudget.row.slots+1)+1))))
            (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
            (fun z => GroupWeights.ScheduleResult wl tl input z.mem ∧
              a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1) groupNo (readings pub) z.mem rows ∧
              ∀ x < a.header.header, z.mem x = readings m x) := by
  intro frame raw physical ext labelTicks wl tl pins eq primary extent alpha blocks stride high fitted count teams reserved budget million scaled
  obtain ⟨es,mid,selected,run,cost,atLabel,groups⟩ := groupPrefix_pinned pub f a old fresh gates outputs width off ell
    mac reg m G claims pad decl pins eq primary extent alpha blocks stride high fitted
  obtain ⟨low,cell⟩ := labelPrefix_preserved pub mac fitted run
  have limit := pins.arenaOperand a old fresh G.length gates outputs width off ell (k := 48)
    (value := a.publicBase) rfl (by have := a.separated; omega)
  change readings m (frame+48) = a.publicBase at limit
  refine ⟨es,mid,selected,run,cost,atLabel,fun x h => low x (limit ▸ h),?_⟩
  intro input groupNo rows mass
  by_cases valid : declarationInRange decl
  · have assigned := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac mid selected
      G claims pad decl r X atLabel eq primary extent (cell.trans count) teams reserved budget
      alpha blocks stride high million scaled valid (mass valid)
    exact groups wl tl X rfl assigned (mass valid) rfl rfl rfl rfl
  · obtain ⟨_,_,_,_,_,_,_,first⟩ := labelBoot_pinned pub f a old fresh gates outputs width off ell
      mac reg m G claims pad decl pins eq primary extent alpha blocks stride high fitted
    refine ⟨fun h => (valid h.1).elim,?_⟩
    intro fs u mu path
    let initial := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
      install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]
    let remaining := [CubeLengths.minimum,GroupWeights.checkedSchedule]
    change Runs pub mac (.block (initial++remaining)) reg m fs u mu at path
    obtain ⟨_,_,_,_,_,early,_⟩ := Runs.seq_iff.mp
      ((Runs.block_append_iff (by simp [initial]) (by simp [remaining])).mp path)
    exact (valid (first.sound early).1).elim

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRawPhysicalScans

/-! # Recovering distributed selector scans from the actual returned team programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CubeArena Physical Physical.Owned Scatter TeamRowSources TeamRowPrepare VPVNP.BurstRAM

variable {a : CubeArena.Layout} {teams w : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → Fin teams} {frame : Fin teams → ℕ}
variable {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
variable {original : Fin teams → Memory w} {raw : Symbols a.header.d → List Bool}

/-- The native group returns, physical frame words and the raw delivered prefixes give
the complete distributed scan. Every preservation assertion in the row induction is
obtained from the genuine scatter and checker of the reached branch. -/
theorem RawScans.of_physical
    (input : ∀ team : Fin teams, a.RawInputs (frame team) team.val decl copies (fun g => (owner g).val) (pub team) (original team))
    (views : ∀ team : Fin teams, a.RawPrefixes (frame team) team.val decl (fun g => (owner g).val) raw (original team))
    (returns : ∀ team, ∃ r es t mt, Runs (pub team) (mac team) (ownedGroups a.n a.b a.h a.K a.s) r (original team) es t mt) :
    Nonempty (RawScans owner pub mac decl raw a.header.blocks a.b a.h a.K a.s) := by
  let l (team : Fin teams) := a.scanner (frame team) team.val decl.1.val a.rowSelectorBits
  let num := fun g : Fin a.header.d => (owner g).val
  let old (team : Fin teams) (m : Memory w) := ∀ x ∈ source (l team) a.powerBase a.n, m x = original team x
  let J (team : Fin teams) (q : ℕ) (v : Word w) (m : Memory w) :=
    old team m ∧ v.val = a.vertexBase+3*vertexPrefix (l team) (wordOwner num) a.n a.header.blocks q
  have inventory (team : Fin teams) (m : Memory w) (same : old team m) :
      (l team).Fields (readings m) ∧ readings m ((l team).frame+78) = a.vertexBase ∧
        ∀ g < (l team).d, readings m ((l team).ownerBase+g) = wordOwner num g :=
    source_inventory (l := l team) (input team).fields (input team).directory (input team).owners same
  have visit (team : Fin teams) (q : ℕ) (hq : q < (l team).d*(l team).d)
      (owned : wordOwner num (q/(l team).d) = (l team).teamID) (r : Bank w) (m : Memory w) (same : old team m)
      (cursor : readings r 7 = a.vertexBase+3*vertexPrefix (l team) (wordOwner num) a.n a.header.blocks q)
      (prep : ReadyRow (l team) (readings m) q (.ofWords r m)) (es t mt)
      (run : Runs (pub team) (mac team)
        (if q/(l team).d = q%(l team).d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt) :
      old team mt ∧ readings t 7 = readings r 7+(if q/(l team).d = q%(l team).d then 0 else 3*strictVertices a.n (l team).d a.header.blocks) ∧
        readings t 22 = q ∧ readings t 23 = (l team).d*(l team).d := by
    have obs := (input team).visit (views team) ⟨q,hq⟩ owned same cursor prep run
    exact ⟨fun x hx => (obs.1 x hx).trans (same x hx),obs.2⟩
  have advance (team : Fin teams) {q r m es t mt} (hq : q < (l team).d*(l team).d) (start : J team q (r 7) m)
      (prep : ReadyRow (l team) (readings m) q (.ofWords r m))
      (run : Visit (pub team) (mac team) (l team) (strictRole a.n a.b a.h a.K a.s)
        (diagonalRole a.n a.b a.h a.K a.s) q r m es t mt) : J team (q+1) (t 7) mt := by
    have bounded : q/(l team).d < (l team).d := (pairAt (l team).d ⟨q,hq⟩).1.isLt
    have word := (inventory team m start.1).2.2 _ bounded
    cases run with
    | skip miss =>
      have foreign : wordOwner num (q/(l team).d) ≠ (l team).teamID := fun h => miss (word.trans h)
      exact ⟨start.1,by simpa only [vertexPrefix,Finset.sum_range_succ,foreign,false_and,ite_false,Nat.add_zero] using start.2⟩
    | offDiagonal mine diff run =>
      have own := word.symm.trans mine
      have ret := visit team q hq own r m start.1 start.2 prep _ _ _ (by simpa only [ite_eq_right diff] using run)
      refine ⟨ret.1,?_⟩
      have v := ret.2.1
      change readings _ 7 = _
      rw [v,ite_eq_right diff,show readings r 7 = _ from start.2]
      simp only [vertexPrefix,Finset.sum_range_succ,own,diff,true_and,ne_eq,not_false_eq_true,ite_true,Nat.mul_add,Nat.add_assoc]
    | onDiagonal mine eq run =>
      have own := word.symm.trans mine
      have ret := visit team q hq own r m start.1 start.2 prep _ _ _ (by simpa only [ite_eq_left eq] using run)
      refine ⟨ret.1,?_⟩
      change readings _ 7 = _
      rw [ret.2.1,ite_eq_left eq,Nat.add_zero,show readings r 7 = _ from start.2]
      simp only [vertexPrefix,Finset.sum_range_succ,eq,ne_self_iff_false,and_false,ite_false,Nat.add_zero]
  have history (team : Fin teams) : ∃ z m rows gs u mu, J team 0 (z 7) m ∧ ReturnedRows (pub team) (mac team) (l team)
      (strictRole a.n a.b a.h a.K a.s) (diagonalRole a.n a.b a.h a.K a.s) 0 z m rows gs u mu := by
    obtain ⟨r,es,t,mt,run⟩ := returns team
    obtain ⟨H,zero,_⟩ := ownedGroups_return_induction a.n a.header.blocks a.b a.h a.K a.s
      (l team) (wordOwner num) (fun _ => old team) a.vertexBase (input team).fits (input team).seed.frame
      (fun _ _ => rfl) (fun _ => inventory team) (fun _ _ _ _ same => same) (visit team) run
    exact ⟨H.scanStart,original team,H.rows,H.rowEvents,H.afterScan,H.pre,⟨fun _ _ => rfl,by simpa [vertexPrefix,readings] using zero⟩,H.history⟩
  refine ⟨{
    scanLayout := l
    dimension := fun _ => rfl
    resident := J
    history := history
    advance := advance
    owns := ?_
    strict := ?_
    diagonal := ?_ }⟩
  · intro x y v m hs
    simpa only [wordOwner,dite_eq_left x.isLt,num,l,CubeArena.Layout.scanner] using (inventory (owner x) m hs.1).2.2 x.val x.isLt
  · intro p r m gs u mu start prep side
    let team := owner p.val.1
    have owned : num (oriented p false).1 = team.val := rfl
    obtain ⟨len,read⟩ := views team p false owned
    obtain ⟨word,_,_,_,_,S,eqn,stored⟩ := (input team).strictSide p false (raw p) owned start.1 start.2 prep
      len (read.congr start.1) side
    exact ⟨a.checkAddresses,word,S,eqn,stored⟩
  · intro g r m gs u mu start prep side
    exact ⟨a.checkAddresses,(input (owner g)).diagonalSide g start.1 prep side⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepReportTail

/-! # Physically prepared report assignments before private cell dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports BorderVNP.Cube

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- All real local continuations from the just-returned owned-group state. -/
abbrev LocalTail (s : Bank w) (m : Memory w) :=
  Σ d : Returns controls pub mac s m,
    Σ r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2, Returns arguments pub mac r.val.2.1 r.val.2.2

private theorem deterministic_eq {c : Code} {s m} (det : c.deterministic=true)
    (x y : Returns c pub mac s m) : x=y := by
  obtain ⟨ev,reg,mem⟩ := x.property.unique_of_deterministic det y.property
  exact Subtype.ext (Prod.ext ev (Prod.ext reg mem))

/-- Reindex the real continuation by the per-cell physical report assignments. A
report is retained precisely when the actual compact task serializer returns at
its own post-report state. Every such state and every chronological bit is kept. -/
noncomputable def checkedReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description) :
    let report := assignedReportReturnEquiv seed mac d.val.2.1
    LocalTail pub mac s m ≃ {rows : ReportAssignments cs //
      Nonempty (Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2)} := by
  intro report
  let localAt (y : Returns controls pub mac s m) :=
    Σ r : Returns prepareCellReports pub mac y.val.2.1 y.val.2.2, Returns arguments pub mac r.val.2.1 r.val.2.2
  let once : localAt d ≃ LocalTail pub mac s m := Equiv.ofBijective (Sigma.mk d) ⟨
    fun _ _ e => eq_of_heq (Sigma.mk.inj e).2,
    fun ⟨d',t⟩ => by
      obtain rfl := deterministic_eq pub mac (by decide) d d'
      exact ⟨t,rfl⟩⟩
  let chooseArgs : (Σ rows : ReportAssignments cs, Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2) ≃
      {rows : ReportAssignments cs // Nonempty (Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2)} :=
    { toFun x := ⟨x.1,⟨x.2⟩⟩
      invFun x := ⟨x.val,x.property.some⟩
      left_inv := fun ⟨r,a⟩ => congrArg (Sigma.mk r) (deterministic_eq pub mac (by decide) _ a)
      right_inv _ := rfl }
  exact once.symm.trans ((Equiv.sigmaCongrLeft' report.symm).trans chooseArgs)

/-- If the concrete post-report task buffers fit for every assignment, its physical
argument run closes the acceptance condition. This map retains every report once. -/
noncomputable def allReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description)
    (fitted : ∀ rows : ReportAssignments cs, let r := assignedReportReturnEquiv seed mac d.val.2.1 rows
      Nonempty (Returns arguments pub mac r.val.2.1 r.val.2.2)) :
    LocalTail pub mac s m ≃ ReportAssignments cs :=
  (checkedReportTailEquiv pub mac d seed).trans (Equiv.subtypeUnivEquiv fitted)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
