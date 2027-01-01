module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0405
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0382
public import OAI.Computability.BorderVNP.PlaneProof.S0408B
public import OAI.Computability.BorderVNP.PlaneProof.S0210
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0378
public import OAI.Computability.BorderVNP.PlaneProof.S0408

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterArenaAllocation

/-! # Concrete packet, singleton, team-row source, and checker allocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources
open CubeHeaderInstall

/-- Team-row ABI with the actual native owner, powers, and directed-view arrays in this arena. -/
def Layout.scanner (a : Layout) (frame team axis selectors : ℕ) : TeamRowPrepare.Layout :=
  ⟨frame,a.header.header,a.header.d,axis,selectors,a.ownerBase,a.pairBase,a.pairStride,team⟩

/-- Order of the immutable arrays installed after the directory of owned vertices. -/
theorem Layout.source_order (a : Layout) : a.publicBase ≤ a.powerBase ∧
    a.powerBase+(a.n+1) ≤ a.ownerBase ∧ a.ownerBase+a.header.d ≤ a.pairBase := by
  simp only [powerBase,ordinalBase,widthBase,dataMean,cableMean,demands,nodes,heads,groupWeights,teamTotals,
    ownerBase,pairBase,TableLayout.reserveEnd,records,hostDirectory,pairDirectory]
  omega

/-- Genuine primary and secondary pointers produce the allocation premises of every
native owned row. The immutable arrays after the vertex directory use the high side
of the preservation bounds. -/
theorem Layout.scanner_allocation (a : Layout) (frame team axis selectors w : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (packet : A.packetBase = a.header.packetBase) (single : A.singleBase = a.singleBank)
    (frameLow : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (alphabet : 0 < a.header.d) (payload : 0 < a.header.blocks*(a.h*a.b))
    (width : 0 < bankWidth a.n a.b a.h a.K a.s) (fit : a.stop < 2^w)
    (finiteCube : max (Fintype.card (Selector a.n a.K a.h)) (2^(a.n+1)) < 2^w) :
    Allocation A (a.scanner frame team axis selectors) a.powerBase a.vertexBase a.publicBase w := by
  let l := a.scanner frame team axis selectors
  let row := rowLayout A l a.powerBase
  have d : l.d = a.header.d := rfl
  have packetEnd : A.packetBase+(a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks*bankWidth a.n a.b a.h a.K a.s ≤ A.singleBase := by
    rw [packet,single]; unfold Layout.singleBank Layout.packetEnd bankStop; omega
  have singleEnd : A.singleBase+a.header.d^(a.n+1)*a.header.d^(a.n+1)*(a.header.blocks*(a.h*a.b)) = a.vertexBase := by
    simp [single,vertexBase,Layout.alphabet,pow_two]
  have declaration : a.header.header+13+2*(a.header.d*a.header.d*(a.n+1))+(a.n+1) = A.packetBase := by
    simp [packet,Inputs.packetBase,Inputs.entries,axes]
  obtain ⟨_,sv,_,vp,pb,cs⟩ := a.separated
  obtain ⟨powerLow,powerOwner,ownerLow⟩ := a.source_order
  have pv : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  have pstop : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans (pb ▸ cs)
  obtain ⟨pr,sr⟩ := bankRooms row w a.n a.b a.h a.K a.s frame A.singleBase a.stop alphabet payload width
    (show frame+112 ≤ A.packetBase by omega) (show a.header.header+13 ≤ A.packetBase by omega)
    (powerOwner.trans ((Nat.le_add_right _ _).trans (ownerLow.trans pstop))) packetEnd
    (singleEnd.le.trans (pv.trans (vp.trans pstop))) fit finiteCube
  exact ⟨pr,sr,packetEnd,singleEnd.le,(vp.trans pstop).trans_lt fit,by change frame+112 ≤ _; omega,
    by change a.header.header+13 ≤ _; omega,declaration.le,Or.inr (powerLow.trans ((Nat.le_add_right _ _).trans powerOwner)),
    Or.inr powerLow,Or.inr vp⟩

/-- Every immutable word of the scanner is outside the exact scratch intervals of
the checker. The source includes the declaration and total rows, group owners,
primary and secondary headers, alphabet powers and every directed view. -/
theorem Layout.scanner_checker_protected (a : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    {j : ℕ} (hj : j ∈ source (a.scanner frame team axis selectors) a.powerBase a.n) :
    LocalRow.Protected a.n a.h (a.header.header+13) a.packetEnd j := by
  have declaration : a.header.header+13+2*(a.header.d*a.header.d*(a.n+1))+(a.n+1) = a.header.packetBase := by
    simp [Inputs.packetBase,Inputs.entries,axes]
  have actualLen : a.n+1 ≤ a.header.d*a.header.d*(a.n+1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos alphabet alphabet)
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨sg,sv,_,vp,_,_⟩ := a.separated
  have pv : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨powerLow,powerOwner,ownerLow⟩ := a.source_order
  simp only [source,scanner,Set.mem_union,Set.mem_Ico] at hj
  rcases hj with ((decl|own)|(((prim|head)|power)|view)) <;>
    rcases ‹_ ∧ _› with ⟨lo,hi⟩ <;> unfold LocalRow.Protected <;> omega

/-- The entire protected input inventory is below the next fresh arena,
where the signed evaluator installs the fixed cube recipes and table identifiers. -/
theorem Layout.scanner_source_lt (a : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    {j : ℕ} (hj : j ∈ source (a.scanner frame team axis selectors) a.powerBase a.n) : j < a.stop := by
  have declaration : a.header.header+13+2*(a.header.d*a.header.d*(a.n+1))+(a.n+1) = a.header.packetBase := by
    simp [Inputs.packetBase,Inputs.entries,axes]
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  have vertexPublic : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨sg,sv,_,vp,pb,cs⟩ := a.separated
  obtain ⟨powerLow,powerOwner,ownerLow⟩ := a.source_order
  rw [pow_two,Nat.mul_comm (a.header.d*a.header.d) a.pairStride] at pb
  simp only [source,scanner,Set.mem_union,Set.mem_Ico] at hj
  rcases hj with ((decl|own)|(((prim|head)|power)|view)) <;> rcases ‹_ ∧ _› with ⟨lo,hi⟩ <;> omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowLabelBoot

/-! # The native label, interval, powers and declaration prefix on the pinned cube

The memory entering the powers pass is the actual deterministic return of the
first two programs. Its low words still spell the copied broadcast and the
cube's physical scalar and address operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0079 (seq_assoc)

/-- The secondary header and its dense claims precede the public label scratch. -/
theorem header_le_publicBase (a : CubeArena.Layout) : a.header.header ≤ a.publicBase := by
  have bank : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have endBank := (arenaExtents a).1
  have single : a.packetEnd+8+a.h = a.singleBank := rfl
  have bounds := a.separated
  omega

/-- Every returning label-and-interval trace preserves the low memory. In
particular the actual geometric cell count in frame word eleven survives. -/
theorem labelPrefix_preserved {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    {r out : Bank w} {m result : Memory w} {es : List (TeamRAM.Event w)}
    (fit : LabelPrefixFits (pub 0).val w (readings m))
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es out result) :
    (∀ x < readings m ((pub 0).val+48), readings result x = readings m x) ∧
      readings result ((pub 0).val+11) = readings m ((pub 0).val+11) := by
  obtain ⟨_,_,_,actual,_,keep⟩ := labelPrefix_run pub mac r m fit
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) actual
  have start := fit.frame
  exact ⟨keep,keep _ (by omega)⟩

/-- Execute the label and directed-width programs and continue with the actual
power table and dense declaration. Every successful path sees the same selected
label memory and every rejected declaration has no such continuation. -/
theorem labelBoot_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelPass : Code := .seq LabelIndex.directoryProgram NativeIntervals.prepare
    let labelTicks := labelPrefixCost (pub 0).val (readings m)
    BootPins pub f ext raw m → a.header = physical →
    (pub 0).val+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
    0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
    LabelPrefixFits (pub 0).val w (readings m) →
    ∃ tr mid selected, Runs pub mac labelPass r m tr mid selected ∧ traceCost tr ≤ labelTicks ∧
      (∀ x < a.publicBase, readings selected x = readings m x) ∧ BootPins pub f ext raw selected ∧
      TestRun pub mac (.block [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
        install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]) r m
        (labelTicks+publicBootCost a f.dst) (declarationInRange decl)
        (DecodedRows a (readings pub) f.dst decl (readings selected)) := by
  intro raw physical ext labelPass labelTicks pins eq frame stream alphabet blocks stride high fit
  have bounds := a.separated
  have pubRoom : a.publicBase < 2^w := by omega
  have lab : readings m ((pub 0).val+48) = a.publicBase :=
    pins.arenaOperand a old fresh G.length gates outputs width off ell rfl pubRoom
  obtain ⟨es,t,mt,prefixRun,clock,kept⟩ := labelPrefix_run pub mac r m fit
  have low (x : ℕ) (hx : x < a.publicBase) : readings mt x = readings m x := kept x (lab ▸ hx)
  have start := header_le_publicBase a
  have middle := pins.below (frame.trans start) (stream.trans start) low
  have boot := publicBoot_pinned a old fresh gates outputs width off ell mac t G claims pad decl
    middle eq frame stream alphabet blocks stride high
  refine ⟨es,t,mt,prefixRun,clock,low,middle,⟨?_,?_⟩⟩
  · intro valid
    obtain ⟨fs,u,mu,execute,ticks,rows⟩ := boot.complete valid
    exact ⟨es++fs,u,mu,seq_assoc.mpr (prefixRun.seq execute),
      (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add clock ticks),rows⟩
  · intro fs u mu execute
    have joined : Runs pub mac (.seq labelPass (publicBoot a.n (selectorWidth a.n a.K a.h))) r m fs u mu :=
      seq_assoc.mp execute
    cases joined with
    | atom ha _ _ => cases ha
    | seq rp rb =>
      obtain ⟨_,rfl,rfl⟩ := rp.unique_of_deterministic (show labelPass.deterministic=true by decide) prefixRun
      exact boot.sound rb

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksInputs

/-! # Native cube inputs at the published vertex count

The count in frame word 46 indexes the true owned directory. Its native
word-sized owner numbers give exactly the same order as the finite greedy
owners. Each table lookup uses the three emitted words and the corresponding
routed selector and incident payloads, after the cell stage's actual writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical BigOperators

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "width" => bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "argument" => argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))

omit [Fintype F] in
/-- The native word comparison against the published numeric team identifier
keeps precisely the same ordered roles as the physical finite owner map. -/
theorem numbered_pairs : CubeVisits.teamList axis L.blocks number t.val = V.teamPairs R raw t := by
  unfold teamPairs CubeVisits.teamList
  apply List.flatMap_congr
  intro q _
  simp only [CubeVisits.teamRow,Function.comp_apply,Fin.val_inj]

omit [Fintype F] in
/-- The native emitted triples at the original word addresses are exactly the
three words of the actual semantic field visits, in their original order. -/
theorem team_triples (packetBase singleBase base : ℕ) (mem : Memory w)
    (emitted : let A := V.bankData R raw packetBase singleBase
      let xs := CubeVisits.teamList A.axis L.blocks number t.val
      ∀ j : Fin xs.length, (CubeTriple.visit A.packetBase width A.select A.demand A.supply (xs.get j)).tripleAt
        (readings mem) (base+3*j.val)) :
    ∀ j : Fin (V.teamPairs R raw t).length, (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (base+3*j.val) := by
  let read := fun (pv : Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1)) => V.visit R raw packetBase pv.1 pv.2
  let atRows (xs : List (Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1))) :=
    ∀ j : Fin xs.length, (read (xs.get j)).tripleAt (readings mem) (base+3*j.val)
  change atRows (CubeVisits.teamList axis L.blocks number t.val) at emitted
  change atRows (V.teamPairs R raw t)
  exact V.numbered_pairs R raw t ▸ emitted

variable (packetBase : ℕ) (f : Frame) (count : f.count=(V.teamPairs R raw t).length)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (fresh dst : ℕ)

local notation "stop" => CubeConstants.arenaEnd fresh (CubeDeck.entry table)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "frame" => CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply

/-- Concrete input of the installed evaluator, using the real published count. -/
noncomputable def cubeInputs : CubePacket.Inputs L.dimension L.bitWidth L.copies L.alternatives L.supply F :=
  CubeDeck.inputs table f fresh (fun i => V.teamVisit R raw packetBase t (Fin.cast count i)) dst D

local notation "Y" => cubeInputs V R raw t packetBase f count table fresh dst

omit [Fintype F] in
/-- The field product computed over the published count equals the product
over actual owned packet/vertex ranks, including an empty directory. -/
theorem cubeInputs_product (fixed : ∀ p, L.table p=table) :
    (∏ i, (Y).scalar i) = ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw packetBase t j := by
  refine (Fintype.prod_equiv (finCongr count) _ _ fun i => ?_)
  change table ((V.teamVisit R raw packetBase t (Fin.cast count i)).entry D) = L.table _ _
  rw [fixed]
  congr 3

/-- The original shared image physically supplies the lookup, before any cell writes. -/
theorem cubeInputs_original {pub : Arg → Word w} {mem : Memory w} (singleBase : ℕ)
    (actual : CubeDeck.At table f fresh (readings mem)) (loaded : Frame.resident frame (readings pub) (readings mem))
    (emitted : ∀ j : Fin (V.teamPairs R raw t).length,
      (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (f.triples+3*j.val))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=t → (V.bankData R raw packetBase singleBase).Holds mem x)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors)
    (banksRoom : ∀ j, (V.teamVisit R raw packetBase t j).base+width ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argument ≤ dst)
    (room : dst+f.count < 2^w) :
    CubePacket.Prepared Y pub mem := by
  let visits (i : Fin f.count) := V.teamVisit R raw packetBase t (Fin.cast count i)
  exact CubeDeck.prepared table f fresh visits dst D pub mem actual loaded (fun i => emitted (Fin.cast count i))
    (fun i => V.team_banks R raw packetBase singleBase mem t views (Fin.cast count i)) tableWord dstWord
    frameRoom tableRoom tripleRoom (fun i => banksRoom (Fin.cast count i)) outputs separate room

/-- A single allocated deck protects its two literal words, its entire fixed
recipe column and the complete scalar table. The ordered triples and packet
banks occupy their own allocated source regions. -/
theorem cubeInputs_sources (l : TypedTaskBuilder.Layout) (deckRange : l.SourceRange fresh (stop-fresh))
    (tripleRange : l.SourceRange f.triples (3*f.count))
    (bankRange : ∀ j, l.SourceRange (V.teamVisit R raw packetBase t j).base width) : CubePacket.Sources Y l := by
  have ends : stop = fresh+2+(CubeConstants.recipes L.dimension L.bitWidth L.copies L.alternatives L.supply).length +
      2^argument := by simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn]
  have countPositive := Nat.two_pow_pos argument
  have piece (a k : ℕ) (lo : fresh ≤ a) (hi : a+k ≤ stop) : l.SourceRange a k := by
    have top := deckRange.end_le
    exact ⟨by omega,by rcases deckRange.calls with left|right <;> omega⟩
  refine ⟨piece fresh 1 le_rfl (by omega),piece (fresh+1) 1 (by omega) (by omega),
    piece (fresh+2) _ (by omega) (by omega),piece ptr _ (by unfold CubeConstants.idBase; omega) ?_,
    tripleRange,fun i => bankRange (Fin.cast count i)⟩
  unfold CubeConstants.idBase
  omega

/-- All lookup inputs are genuinely prepared in the final cell memory. The
source regions account for the common fixed deck, the emitted triples and the
addressable banks of the owned vertices. -/
theorem cubeInputs_prepared {pub : Arg → Word w} {mem : Memory w} {n : ℕ}
    (X : Cells.Inputs F) (cells : Cells.Prepared X pub mem n) (singleBase : ℕ)
    (actual : CubeDeck.At table f fresh (readings mem)) (loaded : Frame.resident frame (readings pub) (readings mem))
    (emitted : ∀ j : Fin (V.teamPairs R raw t).length,
      (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (f.triples+3*j.val))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=t → (V.bankData R raw packetBase singleBase).Holds mem x)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors)
    (banksRoom : ∀ j, (V.teamVisit R raw packetBase t j).base+width ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argument ≤ dst)
    (room : dst+f.count < 2^w)
    (deckRange : X.layout.SourceRange fresh (stop-fresh))
    (tripleRange : X.layout.SourceRange f.triples (3*f.count))
    (bankRange : ∀ j, X.layout.SourceRange (V.teamVisit R raw packetBase t j).base width) :
    CubePacket.Prepared Y pub (X.post mem) := by
  exact (V.cubeInputs_original R raw t packetBase f count table fresh dst singleBase actual loaded emitted
    views tableWord dstWord frameRoom tableRoom tripleRoom banksRoom outputs separate room).post X cells Y
    (V.cubeInputs_sources R raw t packetBase f count table fresh dst X.layout deckRange tripleRange bankRange)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryLookup

/-! # Shared sparse lookup of every active history piece's final site and two relocation offsets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchCounts PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C k w d t q : ℕ} {R B U V E σ : Type} [Fintype σ]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)

private noncomputable def columnID (k w : ℕ) : Column k w ≃ Fin (k+2*w) :=
  Fintype.equivOfCardEq (by simp [Column])

private def siteID : Fin (a+1) ↪ Fin (2^q) := ⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt room)⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin (2^q) => z.val) h)⟩

private noncomputable def table (i : Fin (a+1)) (j : Fin (k+2*w)) : Expr σ :=
  let col := (columnID k w).symm j
  if h : i.val<a then .input (A₀.table ⟨i.val,h⟩ col) else col.elim (fixed ⟨C,croom⟩) (fun _ => .const false)

/-- One query per physical roster slot, shared by both offset fields and the
cell key. The extra table address has the skipped cell key and zero offsets. -/
noncomputable def sites : Frame σ (Fin (roster a S L).length × Column k w) :=
  let f := PackedLookup.lookup (layout (Fin (a+1)) (Fin (roster a S L).length)) (siteID room)
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i))
  f.select fun z => (z.1,columnID k w z.2)

/-- Packed numeric address of an enabled owner or the sentinel. -/
def siteKey (r : Option (Fin a)) : Fin (a+1) := r.elim (Fin.last a) Fin.castSucc

private theorem key_value (u : Option (Fin a)) :
    (siteKey u).val = (u.elim (holeSlot a S L) (anchorSlot S L)).val := by cases u <;> rfl

/-- Every lookup recovers the actual site pin, or the appropriate inactive
cell/zero bits. This result is bitwise even for widths smaller than a machine word. -/
theorem sites_bits (x : σ → Bool)
    (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
    (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
    (i : Fin (roster a S L).length) (col : Column k w) :
    (sites S L A₀ hd ht room croom).eval x (i,col) =
      (siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i)).elim
        (col.elim ((numberWords k).symm ⟨C,croom⟩) (fun _ => false)) (fun j => x (A₀.table j col)) := by
  let opt := siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i)
  have h := request_value A₀ hd ht room S L x old last i
  have key : wordValue x (request A₀ hd ht room ((roster a S L).get i)) = (siteID room (siteKey opt)).val :=
    h.trans (key_value S L opt).symm
  have atCol := PackedLookup.lookup_bits (layout (Fin (a+1)) (Fin (roster a S L).length)) (siteID room)
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i)) x i (siteKey opt) key (columnID k w col)
  refine (Frame.select_eval ..).trans (atCol.trans ?_)
  change (table A₀ croom (siteKey opt) (columnID k w col)).eval x = opt.elim _ _
  cases opt with
  | none => cases col <;> simp [siteKey,table,fixed,StatementCircuit.Expr.eval]
  | some j => simp [siteKey,table,j.isLt,StatementCircuit.Expr.eval]

/-- True finite gate cost of the sparse owner lookup; no scalar-field cap
or private description length enters this count. -/
def siteCost (a slots q k w : ℕ) :=
  let b := Nat.clog 2 ((a+1)+slots)
  let u := k+2*w
  2^b*((q+1+u)*8 + ((u+b)+1+q) + b^2*(24*((u+b)+1+q)+1) + u*(60*q+16*u+33) + b^2*(24*(u+b)+1))

theorem sites_size :
    (sites S L A₀ hd ht room croom).size ≤ siteCost a (roster a S L).length q k w := by
  have tabs (i : Fin (a+1)) (j : Fin (k+2*w)) : (table A₀ croom i j).size ≤ 8 := by
    unfold table
    split
    · simp [StatementCircuit.Expr.size]
    · cases (columnID k w).symm j <;> simp [fixed,StatementCircuit.Expr.size]
  have h := queries_size (layout (Fin (a+1)) (Fin (roster a S L).length)) (fun i => fixed (siteID room i))
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i)) 8 (by decide)
    (fun _ _ => by simp [fixed,StatementCircuit.Expr.size]) tabs (fun i j => request_size A₀ hd ht room ((roster a S L).get i) j)
  simpa only [sites,Frame.select_size,PackedLookup.lookup,siteCost,Fintype.card_fin] using h

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
