module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0451
public import OAI.Computability.BorderVNP.PlaneProof.S0251
public import OAI.Computability.BorderVNP.PlaneProof.S0453B
public import OAI.Computability.BorderVNP.PlaneProof.S0386

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepCoupling

/-! # Chronological choices of the signed pre-cell evaluation

Expose the actual states at the route, owned-group and bottom-report boundaries.
The geometry circuit's interpreter admits a free-input opcode in its static code.
On the physical table with zero free inputs its successful trace draws no bits.
A single such trace suffices to recover the public prefix of every joint return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0444 (groups_native)

variable {dim b h K sym w : ℕ}
variable (id : TableEntry dim b h K sym → ℕ)
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

private abbrev ownerProgram := TeamRows.ownedGroups dim b h K sym
private abbrev groupProgram := scheduleGroups dim (selectorWidth dim K h)

/-- Native profile, geometric placements, row checks and physical routing directory. -/
def schedule (dim K h : ℕ) : Code := beforeRoute epochPlacement (scheduleGroups dim (selectorWidth dim K h))

/-- Post-scatter banks and report control records prepared from actual incoming bits. -/
def controls : Code := .block [Padding.verify,HostScatter.program,Packing.BundleDirectory.program,CellControlRows.program]

/-- Assemble the actual compact cell tasks from the published report and host-cell banks. -/
def arguments : Code := .block [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare,TypedBatch.entry]

/-- Task-record construction and the supplemental writes before typed serialization. -/
def beforeTyped : Code := .block [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare]

/-- The producer and serializer touch exactly the same event sequence as the compact
argument stage in the actual signed evaluator. -/
theorem arguments_split {s m es t mt} :
    Runs pub mac arguments s m es t mt ↔ Runs pub mac (.seq beforeTyped TypedBatch.entry) s m es t mt :=
  Runs.block_append_iff (a := [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare])
    (b := [TypedBatch.entry]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private noncomputable abbrev prepared := prepareExpansion epochPlacement (groupProgram (dim := dim) (K := K) (h := h))
  (signedInputs id (ownerProgram (dim := dim) (b := b) (h := h) (K := K) (sym := sym)))

private abbrev following {c : Code} {s : Bank w} {m : Memory w}
    (p : Returns c pub mac s m) (d : Code) := Returns d pub mac p.val.2.1 p.val.2.2

/-- One real return at each cut of the evaluation before the private calls. Each
later stage begins in the exact register bank and memory produced by its predecessor. -/
structure Visits (s : Bank w) (m : Memory w) where
  /-- Fitted profile and concrete emitted public tables. -/
  profile : Returns (schedule dim K h) pub mac s m
  /-- Complete four-pass routing return. -/
  routing : following pub mac profile route
  /-- Installed constant words and cube recipe tables. -/
  constants : following pub mac routing (CubeConstants.install id)
  /-- Owned packet and singleton scans. -/
  owned : following pub mac constants (TeamRows.ownedGroups dim b h K sym)
  /-- Zero tail checks, host copies and emitted cell controls. -/
  controls : following pub mac owned SignedPrep.controls
  /-- Actual bottom report choices. -/
  reports : following pub mac controls DiagonalTallyCellReports.prepareCellReports
  /-- Serialized arguments to the private cell dispatcher. -/
  arguments : following pub mac reports SignedPrep.arguments

private theorem input_iff (owned : Code) {s m es t mt} :
    Runs pub mac (signedInputs id owned) s m es t mt ↔
      Runs pub mac (.seq (CubeConstants.install id) (.seq owned (.seq controls
        (.seq DiagonalTallyCellReports.prepareCellReports arguments)))) s m es t mt := by
  let a := [Padding.verify,HostScatter.program,Packing.BundleDirectory.program,CellControlRows.program]
  let l := [DiagonalTallyCellReports.prepareCellReports,FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,
    CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]
  change Runs pub mac (.seq _ (.seq owned (.block (a++l)))) _ _ _ _ _ ↔
    Runs pub mac (.seq _ (.seq owned (.seq (.block a) (.block l)))) _ _ _ _ _
  simp only [Runs.seq_iff, Runs.block_append_iff (a := a) (b := l) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]

private theorem cut {c : Code} {s m} (p q : Returns c pub mac s m) {l l' : List (TeamRAM.Event w)}
    (e : p.val.1 ++ l = q.val.1 ++ l') : p=q ∧ l=l' := by
  obtain ⟨ev,st,mm⟩ := p.property.eq_of_shared_events q.property e
  exact ⟨Subtype.ext (Prod.ext ev (Prod.ext st mm)),List.append_cancel_left (ev ▸ e)⟩

/-- The five physical phases after routing, up to the completed private call arguments. -/
noncomputable def inputVisitsEquiv (owned : Code) (s : Bank w) (m : Memory w) :
    (Σ c : Returns (CubeConstants.install id) pub mac s m,
      Σ o : following pub mac c owned, Σ d : following pub mac o controls,
      Σ f : following pub mac d DiagonalTallyCellReports.prepareCellReports, following pub mac f arguments) ≃
      Returns (signedInputs id owned) pub mac s m := by
  let go (v : Σ c : Returns (CubeConstants.install id) pub mac s m,
      Σ o : following pub mac c owned, Σ d : following pub mac o controls,
      Σ f : following pub mac d DiagonalTallyCellReports.prepareCellReports, following pub mac f arguments) :
      Returns (signedInputs id owned) pub mac s m :=
    ⟨(v.1.val.1 ++ (v.2.1.val.1 ++ (v.2.2.1.val.1 ++ (v.2.2.2.1.val.1 ++ v.2.2.2.2.val.1))),v.2.2.2.2.val.2),
      (input_iff id pub mac owned).mpr (v.1.property.seq (v.2.1.property.seq
        (v.2.2.1.property.seq (v.2.2.2.1.property.seq v.2.2.2.2.property))))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨c,o,d,f,a⟩ ⟨c',o',d',f',a'⟩ eq
    have vals := congrArg Subtype.val eq
    change (c.val.1 ++ (o.val.1 ++ (d.val.1 ++ (f.val.1 ++ a.val.1))),a.val.2) =
      (c'.val.1 ++ (o'.val.1 ++ (d'.val.1 ++ (f'.val.1 ++ a'.val.1))),a'.val.2) at vals
    obtain ⟨head,last⟩ := Prod.mk.inj vals
    obtain ⟨rfl,head⟩ := cut pub mac c c' head
    obtain ⟨rfl,head⟩ := cut pub mac o o' head
    obtain ⟨rfl,head⟩ := cut pub mac d d' head
    obtain ⟨rfl,head⟩ := cut pub mac f f' head
    obtain rfl : a=a' := Subtype.ext (Prod.ext head last)
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨_,_,_,_,rfl,rc,rest⟩ := Runs.seq_iff.mp ((input_iff id pub mac owned).mp run)
    obtain ⟨_,_,_,_,rfl,ro,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rd,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rf,ra⟩ := Runs.seq_iff.mp rest
    exact ⟨⟨⟨(_,_,_),rc⟩,⟨(_,_,_),ro⟩,⟨(_,_,_),rd⟩,⟨(_,_,_),rf⟩,⟨(_,_,_),ra⟩⟩,rfl⟩

/-- The input constructor appends the five concrete traces in visitation order. -/
theorem inputVisitsEquiv_val (owned : Code) {s m}
    (c : Returns (CubeConstants.install id) pub mac s m)
    (o : following pub mac c owned) (d : following pub mac o controls)
    (f : following pub mac d DiagonalTallyCellReports.prepareCellReports) (a : following pub mac f arguments) :
    (inputVisitsEquiv id pub mac owned s m ⟨c,o,d,f,a⟩).val =
      (c.val.1 ++ (o.val.1 ++ (d.val.1 ++ (f.val.1 ++ a.val.1))),a.val.2) := rfl

private theorem preparation_iff {s m es t mt} : Runs pub mac (prepared id) s m es t mt ↔
    Runs pub mac (.seq (schedule dim K h) (.seq route (signedInputs id (TeamRows.ownedGroups dim b h K sym)))) s m es t mt :=
  Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program,scheduleGroups dim (selectorWidth dim K h)])
    (b := [route,signedInputs id (TeamRows.ownedGroups dim b h K sym)]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

/-- Every successful native preparation gives one chronological sequence of physical
stage returns, including its exact final bank and memory. This also covers early
rejection in any individual stage. -/
noncomputable def visitsEquiv (s : Bank w) (m : Memory w) :
    Visits id pub mac s m ≃ Returns (prepared id) pub mac s m := by
  let go (v : Visits id pub mac s m) : Returns (prepared id) pub mac s m :=
    ⟨(v.profile.val.1 ++ (v.routing.val.1 ++ (v.constants.val.1 ++ (v.owned.val.1 ++
      (v.controls.val.1 ++ (v.reports.val.1 ++ v.arguments.val.1))))),v.arguments.val.2),
      (preparation_iff id pub mac).mpr (v.profile.property.seq (v.routing.property.seq
        ((input_iff id pub mac _).mpr (v.constants.property.seq (v.owned.property.seq
          (v.controls.property.seq (v.reports.property.seq v.arguments.property)))))))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨p,r,c,o,d,f,a⟩ ⟨p',r',c',o',d',f',a'⟩ eq
    have vals := congrArg Subtype.val eq
    change (p.val.1++(r.val.1++(c.val.1++(o.val.1++(d.val.1++(f.val.1++a.val.1))))),a.val.2) =
      (p'.val.1++(r'.val.1++(c'.val.1++(o'.val.1++(d'.val.1++(f'.val.1++a'.val.1))))),a'.val.2) at vals
    obtain ⟨head,last⟩ := Prod.mk.inj vals
    obtain ⟨rfl,head⟩ := cut pub mac p p' head
    obtain ⟨rfl,head⟩ := cut pub mac r r' head
    obtain ⟨rfl,head⟩ := cut pub mac c c' head
    obtain ⟨rfl,head⟩ := cut pub mac o o' head
    obtain ⟨rfl,head⟩ := cut pub mac d d' head
    obtain ⟨rfl,head⟩ := cut pub mac f f' head
    obtain rfl : a=a' := Subtype.ext (Prod.ext head last)
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨_,_,_,_,rfl,rp,rest⟩ := Runs.seq_iff.mp ((preparation_iff id pub mac).mp run)
    obtain ⟨_,_,_,_,rfl,rr,inputs⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rc,rest⟩ := Runs.seq_iff.mp ((input_iff id pub mac _).mp inputs)
    obtain ⟨_,_,_,_,rfl,ro,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rd,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rf,ra⟩ := Runs.seq_iff.mp rest
    exact ⟨⟨⟨(_,_,_),rp⟩,⟨(_,_,_),rr⟩,⟨(_,_,_),rc⟩,⟨(_,_,_),ro⟩,
      ⟨(_,_,_),rd⟩,⟨(_,_,_),rf⟩,⟨(_,_,_),ra⟩⟩,rfl⟩

/-- Concatenation of the seven real event streams and exact final state. -/
theorem visitsEquiv_val {s m} (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val =
    (v.profile.val.1 ++ (v.routing.val.1 ++ (v.constants.val.1 ++ (v.owned.val.1 ++
      (v.controls.val.1 ++ (v.reports.val.1 ++ v.arguments.val.1))))),v.arguments.val.2) := rfl

/-- The joint cut exposes the real register bank and complete RAM passed to the private cells. -/
theorem visitsEquiv_outState {s m} (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val.2 = v.arguments.val.2 := rfl

/-- Each of the seven native stages is charged on its own true event stream. -/
theorem cost {s m} (v : Visits id pub mac s m) :
    traceCost (visitsEquiv id pub mac s m v).val.1 =
      traceCost v.profile.val.1 + (traceCost v.routing.val.1 + (traceCost v.constants.val.1 +
        (traceCost v.owned.val.1 + (traceCost v.controls.val.1 +
          (traceCost v.reports.val.1 + traceCost v.arguments.val.1))))) := by
  simp only [visitsEquiv_val,Transmission.cost_append]

/-- The three disjoint choice streams following the public profile. -/
structure Tapes where
  /-- Choice bits read by the co-located transfers during routing. -/
  transfer : List Bool
  /-- Choice bits read while scanning the team’s owned packets and singleton slots. -/
  owned : List Bool
  /-- Choice bits read by the bottom report producer. -/
  report : List Bool
  deriving DecidableEq

/-- Bits read by co-located transfers, private packet/singleton slots, and bottom reports. -/
def tapes {s m} (v : Visits id pub mac s m) : Tapes :=
  ⟨v.routing.val.1.flatMap TeamRAM.Event.choices,v.owned.val.1.flatMap TeamRAM.Event.choices,
    v.reports.val.1.flatMap TeamRAM.Event.choices⟩

/-- An actual ordinary return on an empty private tape is the unique return
from that state, even when the interpreter contains dormant choice opcodes. -/
theorem return_eq_of_empty {c : Code} {s m} (native : c.nativeOnly=true) (p r : Returns c pub mac s m)
    (noBits : p.val.1.flatMap TeamRAM.Event.choices=[]) : p=r := by
  have same := DiagonalResidueRAM.unique_returns (c.program_tag_native native) p.property r.property
    (tail := r.val.1.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [noBits])
  exact Subtype.ext (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))

private theorem schedule_native (n K h : ℕ) : (schedule n K h).nativeOnly=true := by
  simp only [schedule,beforeRoute,Code.block,Code.nativeOnly,groups_native,
      show epochPlacement.nativeOnly=true by decide,show Packing.Directory.ISA.program.nativeOnly=true by decide,Bool.and_self]

/-- The complete private stream of the returned preparation, after stripping its
unique public prefix and all deterministic state construction. -/
theorem choices {s m} (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val.1.flatMap TeamRAM.Event.choices =
    (tapes id pub mac v).transfer ++ ((tapes id pub mac v).owned ++ (tapes id pub mac v).report) := by
  have peq := return_eq_of_empty pub mac (schedule_native ..) p v.profile empty
  have const : v.constants.val.1.flatMap TeamRAM.Event.choices=[] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (v.constants.property.unsigned_events (CubeConstants.install_unsigned id).1 e he).1
  have first : v.profile.val.1.flatMap TeamRAM.Event.choices=[] := peq ▸ empty
  simp only [visitsEquiv_val,List.flatMap_append,first,const,Pins.noChoices v.controls.property (by decide),
    Pins.noChoices v.arguments.property (by decide),List.append_nil,List.nil_append,tapes]

/-- At fixed physical inputs and substituted pins, two passing triples of stage
choices give distinct complete native preparations. -/
theorem tapes_injective {s m} (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) :
    Function.Injective (tapes id pub mac (s := s) (m := m)) := by
  intro a b eq
  let e := visitsEquiv id pub mac s m
  have same : (e a).val.1.flatMap TeamRAM.Event.choices = (e b).val.1.flatMap TeamRAM.Event.choices := by
    let flat (x : Tapes) := x.transfer ++ (x.owned ++ x.report)
    exact (choices id pub mac p empty a).trans ((congrArg flat eq).trans (choices id pub mac p empty b).symm)
  have ends := DiagonalResidueRAM.unique_returns ((prepared id).program_tag_native (signedPrepare_nativeOnly id))
    (e a).property (e b).property (tail := []) (tail' := []) (congrArg (· ++ []) same)
  exact e.injective (Subtype.ext (Prod.ext ends.1 (Prod.ext ends.2.1 ends.2.2)))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveHeaderInstalled

/-! # Positive header fields in every actual residual native evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins RoutingISA.Evaluator Routing JointHeader
open scoped BigOperators Classical

variable {R r d link n w reserve axes groups cap dim tally : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

/-- A nonzero native positive product has exactly one raw field tuple. Each team's
charged residual evaluator has these actual profile, cube and tally fields in RAM.
The allocation ends at the last subtotal bit. -/
theorem positive_product_parsed (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0 < w) (width : ∀ u, (args u).header = L.header)
    (exactWidth : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let val := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext
    (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ S.limit.val) →
    (∏ u, val u) ≠ 0 → ∃! p : Fields,
      (∀ block : Block (R+1), JointHeader.observed L ext block = p.bits) ∧
      ∀ u, let a := args u
        ∃ used bank mem, used ≤ jointBudget a.advice.count w+(G.transferFrame u a.header a.dst).readTicks+2 ∧
          (G.processorFields u pin ext a.ibase a.hbase a.starbase).ContainsInput mem ∧
          Frame (G.pinLayout u a.ibase a.hbase a.starbase) (readings (S.publicWords u)) (readings mem) ∧
          FlatAt mem a.dst p.bits ∧ PackedHistoryCircuit.profileRAM mem a.dst = p.profile ∧
          FlatAt mem (a.dst+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
          DiagonalTallyBits.WordsAt mem (a.dst+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords ∧
          val u = boundedValue eval (S.publicWords u) mac bank mem (S.limit.val-used) S.burst.val (n^25) := by
  intro P G val fitted time nonzero
  obtain ⟨common,tag,residual⟩ := positive_product_header physical eval mac S pack fit args pin ext L fixed hw width he
    fitted time nonzero
  let raw := JointHeader.observed L ext fixed
  obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse raw ((JointHeader.observed_length ..).trans exactWidth) tag
  refine ⟨p,⟨?_,?_⟩,?_⟩
  · intro block
    exact (congrArg List.ofFn ((common block).trans (JointHeader.observed_bits ..))).trans parse.symm
  · intro u a
    obtain ⟨used,bank,mem,cost,input,frame,copy,value⟩ := residual u
    have whole : FlatAt mem a.dst p.bits := parse.symm ▸ copy
    obtain ⟨profile,cube,tallies⟩ := p.copied hw whole
    exact ⟨used,bank,mem,cost,input,frame,whole,profile,cube,tallies,value⟩
  · intro q h
    exact unique q (h.1 fixed).symm

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterSharedArenaEmission

/-! # The real shared-range writer from scheduled rows and published data demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.TeamContraction
open Transmission CubeLengths
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0429 (public_image_word)

/-- The same post-data memory supplies the actual source fields, the genuine
size/disjointness bounds, and the emitted seven words of every compact strict
row. Each returning shared-emitter execution has the specified image. -/
theorem Layout.shared_emission (a : Layout) {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (team : ℕ) (axis : Fin (a.n+1)) (owner : Fin a.header.d → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (m₀ m₁ m₂ : Memory w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (seed : a.ScannerWords (pub 0).val team axis.val owner (readings pub) (readings m₀) rows)
    (cellWords : readings m₁ = cells.written (readings m₀) cells.cells)
    (pairWords : PairDirectory.Image pairs (readings m₁) pairs.count (readings m₂))
    (frameLow : (pub 0).val+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (cellDir : cells.dest = a.hostDirectory) (pairDir : pairs.table = a.pairDirectory)
    (cap : ∀ p j, rows p j ≤ a.header.cap) (high : a.stop < 2^w) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    let m := DataWriter.publish data pub m₂
    let g := a.sharedRows (pub 0).val axis.val data.count
    data.output = a.records → data.count+a.header.d.choose 2 ≤ a.maxRows →
      g.Fits w (readings m) ∧ g.Fields (readings m) ∧
        TestRun pub mac SharedRows.program bank m (SharedRows.budget a.header.d) True
          (fun z => g.Emitted (readings m) z.mem) := by
  intro data m g output space
  have table : StoredRows (readings m) (a.header.header+13+a.header.entries) rows := by
    intro x y j
    let k := entryOrder a.header.d (a.n+1) ((x,y),j)
    have key : k.val < a.header.d*a.header.d*(a.n+1) := k.isLt
    have below := a.declaration_before_schedule axes
    have low : a.header.header+13+a.header.entries+k.val < a.pairDirectory := by
      have ow := below.trans ((min_le_right ..).trans (min_le_right ..))
      unfold Layout.pairDirectory; omega
    have other : a.header.header+13+a.header.entries+k.val ≠ (pub 0).val+13 := by omega
    exact (public_image_word a (readings m₀) pub cells pairs data m₁ m₂ cellWords pairWords cellDir pairDir output _ low other).trans
      (seed.table x y j)
  have fits := a.shared_fits w (pub 0).val data.count axis (readings m) rows table cap frameLow axes space high
  have count : data.count < 2^w := by
    have hc := fits.countFit
    change data.count+a.header.d.choose 2 < _ at hc; omega
  have fields := a.shared_fields pub team axis.val owner rows m₀ m₁ m₂ cells pairs seed cellWords pairWords
    frameLow cellDir pairDir output count
  exact ⟨fits,fields,(SharedRows.run_program pub mac g bank m fits rfl fields).asTest (by decide)⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRoutePreparedSchedule

/-! # Joint transmission preparation at the return of the signed native schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u wire.header (dst u)

/-- The group schedule's real consecutive writer returns populate a single common routing
table. Both data and shared records, every assigned receiving bank, the transfer operands,
and every original and substituted input word are certified on the returned memories. -/
theorem SharedRoutePrepared.of_scheduled_writers
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (demand : ∀ u, DemandInput ar D pp lp owner (pub u) (H u).dataInput)
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams)
    (widths : wire.width = tableWidth tab row teamCount)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (rowFit : (tab).RowsFit w row)
    (capacity : ∀ u x y, wire.header+legLoad enough ((tab).widthMatrix row) x y+
      legLoad enough ((tab).widthMatrix row) y x ≤ ((BF) u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (prior : ∀ u x, x < ar.header.header → (H u).dataInput x = initial u x)
    (ptr : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputLow : ∀ u, ((PF) u).header.length ≤ frame)
    (subLow : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    (fields : ∀ u, (sharedLayout).Fields (readings (H u).sharedInput))
    (fitted : ∀ u, (sharedLayout).Fits w (readings (H u).sharedInput))
    (symbols : ∀ u, SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group)
    (pins : ∀ u, (DataWriter.layout (readings (pub u)) (readings (H u).dataInput)).pins = (PL) u)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t) :
    SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, Runs (pub u) (mac u) (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))
        (startReg u) (initial u) (log u) (endReg u) (final u) ∧ (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) := by
  have below := secondary_le_records ar
  have fr : frame+31 ≤ ar.records := by omega
  have allocated := ar.table_allocated enough fr space arenaFit
  have recLow : ar.records ≤ ar.pairBase := by unfold CubeArena.Layout.pairBase TableLayout.reserveEnd; omega
  have pack (u : Fin (R+1)) := by
    let d := DataWriter.layout (readings (pub u)) (readings (H u).dataInput)
    have dp : D.processors = d.pins.processors := by rw [show d.pins = _ from pins u]; exact processors
    have dl : D.literal = d.pins.literal := by rw [show d.pins = _ from pins u]; exact literal
    have inp : d.pins.processors*d.pins.stride ≤ ar.pairBase := by
      rw [show d.pins = _ from pins u]
      have fit := (frameFit u).input
      have stride : ((PL) u).stride = ((BF) u).stride := by
        dsimp [Wiring.pinLayout,Wiring.transferFrame,Pins.Layout.stride,Pins.Layout.offset,BroadcastFrame.stride]
        omega
      rw [stride]
      exact fit.trans ((base u).symm ▸ ((Nat.le_add_right ..).trans (fr.trans recLow)))
    have sub : d.pins.ibase+d.pins.count ≤ ar.pairBase := by
      rw [show d.pins = _ from pins u]
      exact (subLow u).2.trans (below.trans recLow)
    exact (H u).placed (ar := ar) (g := sharedLayout) (decl := decl) (demand u) (base u) rfl rfl rfl rfl rfl rfl
      enough fr space arenaFit (fields u) (fitted u) (symbols u) cell id width placement bounds slabs dp dl inp sub
  have source (u : Fin (R+1)) := (H u).routeSources ar frame decl.1.val entries (demand u).ready (base u)
    (demand u).records (pack u).1 low (prior u) ((PL) u) ((BF) u) ((PF) u) (guess u) teamCount (inputLow u)
    (subLow u) (sources u) (ptr u)
  refine ⟨⟨teamCount,widths,allocated.1,TableLayout.reserve_ordered fr space,rowFit,base,
    fun u => (source u).1,fun u => (pack u).2.1,fun u => (source u).2.broadcast,frameFit,capacity,
    fun u => (source u).2.physical,fun u => (inputLow u).trans ((Nat.le_add_right ..).trans fr),
    fun u => ?_,fun u => (source u).2.substituted,fun u => (subLow u).2.trans below⟩,fun u => ⟨(H u).runs,(pack u).1⟩⟩
  have pinEq : (DataWriter.layout (readings (pub u)) (readings (H u).dataInput)).pins = G.pinLayout u (ib u) (hb u) (sb u) := pins u
  rw [← pinEq]
  exact (pack u).2.2

end TeamContraction

end BorderVNP
end Computability
end OAI

end
