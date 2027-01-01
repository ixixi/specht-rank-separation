module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0327
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0223
public import OAI.Computability.BorderVNP.PlaneProof.S0296
public import OAI.Computability.BorderVNP.PlaneProof.S0328
public import OAI.Computability.BorderVNP.PlaneProof.S0317
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0307
public import OAI.Computability.BorderVNP.PlaneProof.S0287
public import OAI.Computability.BorderVNP.PlaneProof.S0216
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0210
public import OAI.Computability.BorderVNP.PlaneProof.S0126

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorTeamValue

/-! # Reindexing the actual field processor leaves by adaptive native RAM paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape UniversalMachine TeamSite TeamContraction TeamSiteConsistency TeamSiteEvents
open TeamSiteTraversal TeamTapeHandoff Filter
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0223 (elapsed)

variable {R teams t d link inner n p r k a e w m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
variable (M : Setup teams w p r k a e) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
variable (G : Wiring R teams t d link inner n (Wires.Edge teams r w e (w+1)))
variable (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (u : Fin (R+1))

/-- Source-side field value of the initialized, charged RAM. The source state
reconstructs each routine identifier before applying its returned field element. -/
noncomputable def nativeSum (fuel : ℕ) : F :=
  letI := Fintype.ofFinite M.Paths
  ∑ z : M.Paths, pathProduct M.program M.pub lib weights fuel M.start z.val

/-- Actual field leaves for passing, nonzero-signed rows at this physical layout. -/
def RowValues (fuel : ℕ) : Prop :=
  ∀ int j f, Reads (Wires.edgeEquiv int).1 M.first j f → ∀ es out,
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out →
    Writes (Wires.edgeEquiv int).1 j out → sorted M.width M.sorter M.input int j f es →
    (chunkSign (some false) es).isSome = true →
    (chunkBits es,rowProduct M.program M.pub lib weights fuel f es) ∈
      FieldReplay.leaves (code M.program lib weights) (FieldStack.productOutput (factor lib weights) terminal)
        (n^36) (Processor.start,Fintype.equivFin F 1)
        (StackCompiler.labeledInput Layout.input (G.input pin ext int u j))

omit [Fintype Q] in
/-- The row values and the original physical/signed path dictionary identify each
entire team's field product with the actual finite-field RAM path sum. -/
theorem witnesses_sum (fuel : ℕ) (hlib : M.lib = macros lib fuel) (hclock : max 1 (fuel-1) ≤ M.privateClock)
    (dictionary : RowDictionary M G lib pin ext u) (values : RowValues M lib weights G pin ext u fuel) :
    (∑ s : SiteWitness G M.program lib pin ext u, ∏ j, leafValue M.program lib weights G pin ext s.1 u j (s.2 j)) =
      nativeSum M lib weights fuel := by
  let b := dictionary.bijection fuel hlib hclock
  let := Fintype.ofFinite M.Paths
  have sumNZ : nativeSum M lib weights fuel =
      ∑ z : NonzeroPath M.machine M.limit.val M.cap.val M.privateClock, pathProduct M.program M.pub lib weights fuel M.start z.val.val := by
    unfold nativeSum
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z : M.Paths => pathWeight z.val ≠ 0)
      (fun z => pathProduct M.program M.pub lib weights fuel M.start z.val)]
    apply add_eq_left.mpr
    apply Finset.sum_eq_zero
    intro z _
    have zero : pathWeight z.val.val = 0 := not_ne_iff.mp z.property
    have loc := (TeamRAM.execute_spec z.val.property.1).1
    change TeamRAM.Local (M.program.fetch M.pub M.lib) M.start z.val.val at loc
    rw [hlib] at loc
    rw [pathProduct_eq _ _ _ _ _ _ _ loc,zero,Int.cast_zero,zero_mul]
  rw [sumNZ]
  apply Finset.sum_equiv b.nativeEquiv (by simp)
  intro s _
  let z := b.rawEquiv s
  have spelled := b.spells_equiv s
  let raw := z.val.val
  obtain ⟨rows,last,frames,owners⟩ := (M.endpointChecks_iff_fuel raw lib fuel hlib hclock).mpr z.val.property
  let ins := predecessor M.first raw.frames
  have site (j : Fin teams) : leafValue M.program lib weights G pin ext s.1 u j (s.2 j) =
      rowProduct M.program M.pub lib weights fuel (ins j) (raw.blocks j) := by
    have f := frame_conditions (Wires.edgeEquiv raw.links).1 M.first ins raw.frames frames last j
    have checked := (sorted_iff_global M.width M.sorter M.input raw.links raw.blocks j (ins j)
      (elapsed M rows j)).mpr (owners j)
    have good := (rawWeight_ne_zero_iff raw).mp z.property j
    have native := values raw.links j (ins j) f.1 (raw.blocks j) (raw.frames j) (rows j) f.2 checked good
    have linkEq : s.1 = raw.links := spelled.links
    have tapeEq : chunkBits (raw.blocks j) = (s.2 j).val.1 := spelled.bits j
    rw [← linkEq,tapeEq] at native
    let E := FieldStack.leafEquiv (Processor.code M.program lib) (factor lib weights) terminal Processor.negative (n^36)
      Processor.start (StackCompiler.labeledInput Layout.input (G.input pin ext s.1 u j)) 1
    exact FieldReplay.output_unique _ _ _ _ _ (s.2 j).val.1 (E (s.2 j)).property native
  have all := (endpointRows_iff_pointwise ..).mpr rows
  rw [hlib] at all
  exact (Finset.prod_congr rfl fun j _ => site j).trans (product_rows M.program M.pub lib weights fuel M.pcs
    M.block M.limit M.cap M.start raw.blocks raw.frames all)

variable {Edge : Type}

/-- The physical team sum is over the same finite set of signed-site witnesses,
with the field output supplied by each unique instrumented replay. -/
theorem eventually_witnesses (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a) :
    ∀ᶠ n : ℕ in atTop, ∀ (R teams t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R teams t d link inner n Edge), G.program = programPrefix (machine P lib weights) → ∀ pin ext u,
      FieldTeam.fieldValue G F pin ext u = ∑ s : SiteWitness G P lib pin ext u, ∏ j, leafValue P lib weights G pin ext s.1 u j (s.2 j) := by
  filter_upwards [FieldTeam.eventually_replay_value Layout.input 36 (by decide) (by decide)
    (code P lib weights) (FieldStack.productOutput (factor lib weights) terminal) (Processor.start,Fintype.equivFin F 1)] with n hn
  intro R teams t d link inner Edge _ G h pin ext u
  rw [hn _ _ _ _ _ _ _ G h]
  refine Eq.trans ?_ (Fintype.sum_sigma' (fun (int : Edge → Bool) (xs : (j : Fin teams) → ↥(physicalLeaves G
    Layout.input (Processor.code P lib) Processor.negative Processor.start 36 pin ext int u j)) =>
      ∏ j, leafValue P lib weights G pin ext int u j (xs j))).symm
  apply Finset.sum_congr rfl
  intro int _
  let E := Equiv.piCongrRight (fun j : Fin teams => FieldStack.leafEquiv (Processor.code P lib) (factor lib weights)
    terminal Processor.negative (n^36) Processor.start (StackCompiler.labeledInput Layout.input (G.input pin ext int u j)) 1)
  exact (E.sum_comp (fun xs => ∏ j, (xs j).val.2)).symm

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedPacketStage

/-! # Packet scatter and vertex stages from the installed side of an owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Cube.Physical.Owned Cube.Tally DiagonalResidueRAM VPVNP.BurstRAM Owned OwnedVertex

variable {w n b h K s : ℕ} (l : OwnedRowSetup.Layout)
variable (D : PacketRowData n l.d l.blocks b h K s)

/-- Fixed native packet scatter including its register initialization. -/
def packetStage (n b h K s : ℕ) : Code :=
  .seq (OwnedRowSetup.packet n b h K s) (rowLoop (packetCandidate n) (ownedPacket n b h K s))

/-- Cost of initializing and traversing the packet candidates with their actual callback. -/
def packetStageCost (n d blocks b h K s : ℕ) : ℕ :=
  (OwnedRowSetup.packet n b h K s).slots +
    ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1)

/-- Common word-fit conditions for both the packet scatter and the later vertex pass. -/
structure PacketRoom (l : OwnedRowSetup.Layout) (w n b h K s frame : ℕ) : Prop where
  /-- Frame addresses and local mixed-radix operands. -/
  layout : l.Fits w n frame
  /-- Local packet counter bound fits. -/
  trials : packetTrials n l.d l.blocks < 2^w
  /-- Selector and physical vertex ranges fit the actual machine word. -/
  keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w
  /-- The fixed packet bank stride fits the machine word. -/
  stride : bankWidth n b h K s < 2^w
  /-- The packet bank has at least one physical position. -/
  positive : 0 < bankWidth n b h K s
  /-- The exclusive end of the full stable packet bank. -/
  bank : l.bank+(l.d*l.d)^(n+1)*2*l.blocks*bankWidth n b h K s ≤ 2^w

/-- Scalar and memory effects of the real setup, including all inputs subsequently
consumed by the packet scatter and the vertex-directory callback. -/
theorem preparePacketStage (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s) :
    TraceRun pub mac (OwnedRowSetup.packet n b h K s) r m [] (OwnedRowSetup.packet n b h K s).slots
      (fun t mt => packetReady (blocks := l.blocks) D.axis D.pair D.stride D.base 0 (.ofWords t mt) ∧
        readings t 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val ∧
        readings t 5 = n ∧ readings t 8 = selectorWidth n K h ∧
        readings t 9 = Fintype.card (Selector n K h) ∧
        (∀ j, OwnedRowSetup.Held j → readings t j = readings r j) ∧ mt = m) := by
  have count : Fintype.card (Selector n K h) < 2^w := (le_max_left ..).trans_lt fit.keys
  have width : selectorWidth n K h < 2^w := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)).trans_lt count
  apply (traceRun_unsigned (OwnedRowSetup.packet_run pub mac r m l D.axis D.pair b h K s loaded fit.layout
    fit.trials width count fit.stride entry.zero entry.one entry.axis entry.left entry.right)
    (OwnedRowSetup.packet_unsigned n b h K s)).mono le_rfl
  rintro t mt ⟨ready,dim,bits,choices,keep,memory⟩
  refine ⟨stride ▸ base ▸ ready,(keep 3 (by decide)).trans group,dim,bits,choices,keep,?_⟩
  exact funext fun j => Fin.ext (congrFun memory j)

/-- A strict-side packet scatter entered directly from the outer symbol pair.
Only actual selected packets supply private choices or update the bank. -/
theorem packetStage_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s)
    (prepared : D.PreparedRow src m) :
    TraceRun pub mac (packetStage n b h K s) r m (rowChoices packetTrialValid D.choices)
      (packetStageCost n l.d l.blocks b h K s) (fun t mt =>
        let z := D.before m (packetTrials n l.d l.blocks)
        Keeps r t ∧ t 36 = word w z.sel ∧ t 37 = word w z.cross ∧ mt = z.mem) := by
  let z := D.before m (packetTrials n l.d l.blocks)
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w z.sel ∧ t 37 = word w z.cross ∧ mt = z.mem
  have first := preparePacketStage l D pub mac r m entry group loaded fit base stride
  have run := first.seq (Q := post) (fun u mu hi => by
    obtain ⟨ready,owner,dim,bits,card,keep,hm⟩ := hi
    subst mu
    have en : D.Entry u m := ⟨ready,owner,(keep 4 (by decide)).trans entry.axis,dim,bits,card,
      (Fin.ext (keep 36 (by decide))).trans sel,(Fin.ext (keep 37 (by decide))).trans cross⟩
    have low : selectorWidth n K h ≤ D.stride := by rw [stride]; unfold bankWidth supplyBase; omega
    have bank : D.base+(l.d*l.d)^(n+1)*2*l.blocks*D.stride ≤ 2^w := by rw [base,stride]; exact fit.bank
    apply (D.scatterRow_run pub mac src u m en prepared (stride ▸ fit.positive) low bank fit.keys).mono le_rfl
    intro t mt result
    exact ⟨keeps_setup_loop keep result.low,result.selector,result.crossing,result.memory⟩)
  simpa only [packetStage,packetStageCost,post,z,List.nil_append] using run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterCommonPrepared

/-! # Three physical scatter passes on the actual delivered strict-row words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- The ordered singleton pass starts at the cursors returned by its predecessor. -/
def singletonRow (a t : Fin d) (bank sel cross : ℕ)
    (value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool) : SingleRowData n d (blocks*(h*b)) :=
  ⟨D.axis,a,t,bank,sel,cross,value⟩

/-- Starting with the actual two common words of a strict row, the packet pass
and both singleton orientations meet their native preparation conditions in their
own successive memories. The final crossing cursor reaches the declared suffix
end and the original protected words survive all three passes. -/
theorem strictRows_prepared (src : Set ℕ) (m : Memory w) (bank : ℕ)
    (value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool)
    (sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair))
    (cross : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)))
    (packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w)
    (singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
      let addr := singleBase bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
      addr ∉ src ∧ addr < 2^w) :
    let endP := D.before m (packetTrials n d blocks)
    let first := D.singletonRow D.pair.val.1 D.pair.val.2 bank endP.sel endP.cross value
    let endA := first.before endP.mem (singlePairTrials n d)
    let second := D.singletonRow D.pair.val.2 D.pair.val.1 bank endP.sel endA.1 value
    let endB := second.before endA.2 (singlePairTrials n d)
    D.PreparedRow src m ∧ first.PreparedRow src endP.mem ∧ second.PreparedRow src endA.2 ∧
      endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
      ∀ j ∈ src, endB.2 j = m j := by
  intro endP first endA second endB
  let ps := (packetVisits blocks D.axis D.pair).flatMap (fun p => crossingStream b (D.select p) D.axis (D.supply p))
  let lo := (singleVisits blocks (h*b) D.axis D.pair.val.1 D.pair.val.2).map (fun z => value z.1.val z.2)
  let hi := (singleVisits blocks (h*b) D.axis D.pair.val.2 D.pair.val.1).map (fun z => value z.1.val z.2)
  change Resident src m D.crossing (ps++lo++hi) at cross
  have pstream : Resident src m D.crossing ps := by
    simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] ps (lo++hi)
      (by simpa only [List.nil_append,List.append_assoc] using cross : Resident src m D.crossing ([]++ps++(lo++hi)))
  have prepP := D.preparedRow_of_streams src m sels pstream packetDest
  have sourceP : ∀ j ∈ src, endP.mem j = m j := D.before_source m prepP _
  have cursorP : endP.cross = D.crossing+ps.length := (D.final_cursors m).2
  have firstWords : first.crossingWords = lo := ite_eq_right D.pair.property.ne
  have firstRead : Resident src endP.mem first.crossing first.crossingWords := by
    change Resident src endP.mem endP.cross first.crossingWords
    rw [cursorP,firstWords]
    exact (Resident.slice ps lo hi cross).congr sourceP
  have prepA := first.preparedRow_of_streams src endP.mem firstRead (fun t _ => singleDest (first.pair t).1 (first.pair t).2)
  have sourceA : ∀ j ∈ src, endA.2 j = m j := fun j hj => (first.before_source endP.mem prepA _ j hj).trans (sourceP j hj)
  have cursorA : endA.1 = D.crossing+ps.length+lo.length := by
    rw [show endA.1 = endP.cross+first.crossingWords.length from first.final_cursor endP.mem,cursorP,firstWords]
  have secondWords : second.crossingWords = hi := ite_eq_right D.pair.property.ne'
  have secondRead : Resident src endA.2 second.crossing second.crossingWords := by
    change Resident src endA.2 endA.1 second.crossingWords
    rw [cursorA,secondWords]
    have bits := Resident.slice (ps++lo) hi [] (by simpa only [List.append_nil] using cross : Resident src m D.crossing ((ps++lo)++hi++[]))
    simpa only [List.length_append,Nat.add_assoc] using bits.congr sourceA
  have prepB := second.preparedRow_of_streams src endA.2 secondRead (fun t _ => singleDest (second.pair t).1 (second.pair t).2)
  refine ⟨prepP,prepA,prepB,?_,fun j hj => (second.before_source endA.2 prepB _ j hj).trans (sourceA j hj)⟩
  change endB.1 = D.crossing+(ps++lo++hi).length
  rw [show endB.1 = endA.1+second.crossingWords.length from second.final_cursor endA.2,cursorA,secondWords]
  simp only [List.length_append,Nat.add_assoc]

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowCode

/-! # Native per-role verification of the cube declaration

The row is addressed by its two sorted symbols, while its raw subtotal is
recomputed from zero for each owner role. Eight native words after the entire
packet bank describe the tallier and the next words hold its decoded digits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Tally Constants

/-- Keep the outgoing vertex cursor and the two actual singleton radix powers
before converting those powers to the strict packet-loop dimensions. -/
def snapshot : Code := .block [.copy 61 7,.copy 6 11,.copy 7 12]

/-- Store one metadata field and advance the descriptor cursor. -/
def push (src : Reg) : Code := .block [.store 51 src,.binary .add 51 51 1]

/-- Append a fixed-template natural to the actual descriptor. -/
def pushLiteral (value : ℕ) : Code := .seq (literal (digits value)) (push 58)

/-- Derive the descriptor address from the sparse packet-trial allocation and
write the first two fields from the fixed selector parameters. -/
def beginHeader : Code := .block [.binary .mul 50 19 11,.binary .mul 50 50 16,.binary .add 50 17 50,
  .copy 51 50,push 8,push 9]

/-- Materialize the complete packet descriptor and the digit scratch pointer.
The raw row always occupies the first dimension words at H[0]. -/
def metadata (n h s : ℕ) : Code := .block [beginHeader,pushLiteral (Fintype.card (Edge (n+1))),
  CubeLengths.field 9 0,push 9,.binary .add 53 5 1,push 53,
  .constant 53 8,.binary .add 53 50 53,push 53,pushLiteral h,pushLiteral s,.copy 8 50]

/-- Read H[1] and derive its actual row-major address. Install the coordinate
count and the raw row for clearing before the selected-role subtotal traversal. -/
def rowAddress : Code := .block [CubeLengths.field 59 1,.binary .mul 53 14 10,.binary .add 53 53 15,
  .binary .add 57 5 1,.binary .mul 53 53 57,.binary .add 59 59 53,.copy 56 0,.copy 58 9]

/-- Read the scalar shape, retain its native radix powers and install packet parameters. -/
def prime (n b h K s : ℕ) : Code := .block [OwnedRowSetup.single,snapshot,OwnedRowSetup.packetRadices,
  OwnedRowSetup.parameters n b h K s]

/-- Install all shape, packet, scalar, metadata and row address registers. -/
def setup (n b h K s : ℕ) : Code := .seq (prime n b h K s) (.seq (metadata n h s) rowAddress)

/-- Prepare the direct guarded comparison and restore the caller's vertex cursor. -/
def finish : Code := .block [.copy 7 61,.copy 56 0,.binary .add 57 5 1,.copy 58 9,.copy 60 1]

/-- Strict row verifier for an already assembled incident packet bank. The two
singleton orientations are followed by restoring the ordered symbol registers. -/
def strictChecked (n b h K s : ℕ) : Code :=
  .seq (setup n b h K s) (.seq clear (.seq (DeclaredRow.strict n)
    (.seq SingleTally.swap (.seq finish compare))))

/-- Diagonal row verifier for one scalar orientation of an incident symbol. -/
def diagonalChecked (n b h K s : ℕ) : Code :=
  .seq (setup n b h K s) (.seq clear (.seq (SingleTally.oriented n) (.seq finish compare)))

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamNativeRowClock

/-! # Whole-team clock for scatter, declared-row tally and vertex emission

All three phases traverse the same physical row. The fixed-format packet
callbacks and the singleton bit tally have bounded costs per scatter trial.
The per-coordinate initialization and equality scan are charged separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset RoutingISA

variable {n d : ℕ}

/-- The allowance of a native packet candidate loop with the indicated callback. -/
def packetScan (n d blocks callback : ℕ) :=
  (∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then callback else 1))+1

private theorem scale_scan {N : ℕ} (a b : Fin N → ℕ) (K : ℕ) (hk : 1 ≤ K)
    (bound : ∀ t, a t ≤ K*b t) : (∑ t, a t)+1 ≤ K*((∑ t, b t)+1) := by
  rw [Nat.mul_add,Finset.mul_sum,Nat.mul_one]
  exact Nat.add_le_add (sum_le_sum fun t _ => bound t) hk

private theorem packetScan_le (n d blocks b h K s callback : ℕ) :
    packetScan n d blocks callback ≤ (callback+1)*packetTicks n d blocks b h K s := by
  apply scale_scan _ _ _ (Nat.le_add_left 1 callback)
  intro t
  split_ifs with hv
  · have pos : 1 ≤ 6*n+22+Scatter.ownedPacketCost n b h K s := by omega
    have le := Nat.mul_le_mul_left callback pos
    rw [Nat.mul_one] at le
    rw [Nat.add_mul callback 1, Nat.one_mul]
    omega
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem singleTally_le (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    SingleTally.rowCost i u v (blocks*width) ≤ (13*(n+1)+8)*singleTicks blocks width i u v := by
  let k := 13*(n+1)+7
  change _ ≤ (k+1)*_
  apply scale_scan _ _ _ (Nat.le_add_left 1 k)
  intro t
  split_ifs with hv
  · let x := 6*n+20+(Scatter.startSingle.slots+5*(blocks*width)+2)
    have st : 3 ≤ Scatter.startSingle.slots := by decide
    have len : blocks*width ≤ x := by dsimp only [x]; omega
    have base : 6*n+20+5 ≤ x := by dsimp only [x]; omega
    have le := Nat.mul_le_mul_right k len
    rw [Nat.mul_comm x k] at le
    change 6*n+20+(5+blocks*width*k) ≤ (k+1)*x
    rw [Nat.add_mul k 1,Nat.one_mul]
    omega
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- Actual local declaration tally. A strict tally has one packet and two ordered
singleton passes, with their initializations and intervening register swap. -/
def tallyTicks (blocks b h K : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  if u = v then 4+SingleTally.rowCost i u v (blocks*(h*b)) else
    packetScan n d blocks (PacketTally.cost n K h) + ((4+SingleTally.rowCost i u v (blocks*(h*b)))+
      (3+(4+SingleTally.rowCost i v u (blocks*(h*b)))))

/-- The numerical allowance agrees with the strict tally in either local role. -/
theorem tallyTicks_strict (blocks b h K : ℕ) (i : Fin (n+1)) (sym : Symbols d) :
    tallyTicks blocks b h K i sym.val.1 sym.val.2 = DeclaredRow.strictCost i sym blocks b K h ∧
    tallyTicks blocks b h K i sym.val.2 sym.val.1 = DeclaredRow.strictCost i sym blocks b K h := by
  constructor <;> simp only [tallyTicks,sym.property.ne,sym.property.ne',ite_false,DeclaredRow.strictCost,packetScan]
  all_goals omega

/-- The directory emitter runs only at strict rows and charges its true selector width. -/
def vertexTicks (n d blocks K h : ℕ) (u v : Fin d) :=
  if u = v then 0 else packetScan n d blocks (2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h))

/-- Constant relating a packet or singleton declaration tally to its scatter trial. -/
def tallyFactor (n K h : ℕ) := max (PacketTally.cost n K h+1) (13*(n+1)+8)

/-- Fixed-format factor for the half-cube directory writer. -/
def vertexFactor (n K h : ℕ) := 2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h)+1

private theorem tallyTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    tallyTicks blocks b h K i u v ≤ tallyFactor n K h*scatterRoleTicks blocks b h K s i u v+11 := by
  let C := tallyFactor n K h
  have hp := (packetScan_le n d blocks b h K s (PacketTally.cost n K h)).trans
    (Nat.mul_le_mul_right _ (show PacketTally.cost n K h+1 ≤ C from le_max_left ..))
  have single (x y : Fin d) := (singleTally_le blocks (h*b) i x y).trans
    (Nat.mul_le_mul_right _ (show 13*(n+1)+8 ≤ C from le_max_right ..))
  have huv := single u v
  have hvu := single v u
  by_cases diag : u = v
  · simp only [tallyTicks,scatterRoleTicks,diag,ite_true] at huv ⊢
    dsimp only [C] at huv
    omega
  · simp only [tallyTicks,scatterRoleTicks,diag,ite_false,Nat.mul_add]
    dsimp only [C] at hp huv hvu
    omega

private theorem vertexTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    vertexTicks n d blocks K h u v ≤ vertexFactor n K h*scatterRoleTicks blocks b h K s i u v := by
  by_cases diag : u = v
  · simp [vertexTicks,diag]
  · simp only [vertexTicks,scatterRoleTicks,diag,ite_false]
    exact (packetScan_le n d blocks b h K s _).trans (Nat.mul_le_mul_left _ (by omega))

/-- Cost of one local group role, including fixed setup and a clear and comparison
at each coordinate, followed by the three actual selected-row phases. -/
def nativeRoleTicks (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  fixed + (n+1)*each + scatterRoleTicks blocks b h K s i u v +
    tallyTicks blocks b h K i u v + vertexTicks n d blocks K h u v

/-- Combined coefficient for the three fixed-format phases. -/
def phaseFactor (n K h : ℕ) := 1+tallyFactor n K h+vertexFactor n K h

/-- Coefficient on candidate scans and per-coordinate initialization. -/
def nativeProbe (n K h fixed each : ℕ) := fixed+(n+1)*each+11+phaseFactor n K h*scatterProbe n

/-- Coefficient on physical raw wires. -/
def nativeBit (n b h K s : ℕ) := phaseFactor n K h*scatterBit n b h K s

/-- The full checked row has a fixed preparation budget and a charge for exactly its raw inventory. -/
theorem nativeRoleTicks_le_trials (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d)
    (positive : 0 < h*b) :
    nativeRoleTicks blocks b h K s fixed each i u v ≤
      nativeProbe n K h fixed each*(d^n)^2 + nativeBit n b h K s*rowRaw blocks (h*b) i u v := by
  let Z := (d^n)^2
  have hz : 0 < Z := pow_pos (pow_pos (Nat.zero_lt_of_lt u.isLt) _) _
  have hs := scatterRoleTicks_le_trials blocks b h K s i u v positive
  have ht := tallyTicks_le blocks b h K s i u v
  have hv := vertexTicks_le blocks b h K s i u v
  let k := fixed+(n+1)*each+11
  calc
    _ ≤ k+phaseFactor n K h*scatterRoleTicks blocks b h K s i u v := by
      simp only [nativeRoleTicks,k,phaseFactor,Nat.add_mul,Nat.one_mul]
      omega
    _ ≤ k*Z+phaseFactor n K h*(scatterProbe n*Z+scatterBit n b h K s*rowRaw blocks (h*b) i u v) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hz) (Nat.mul_le_mul_left _ hs)
    _ = _ := by dsimp only [nativeProbe,nativeBit,k,Z]; ring

/-- A full-label squared allowance also bounds each checked role. -/
theorem nativeRoleTicks_le (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d)
    (positive : 0 < h*b) :
    nativeRoleTicks blocks b h K s fixed each i u v ≤
      nativeProbe n K h fixed each*(d^(n+1))^2 + nativeBit n b h K s*rowRaw blocks (h*b) i u v := by
  have hd : d^n ≤ d^(n+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt u.isLt)
  exact (nativeRoleTicks_le_trials blocks b h K s fixed each i u v positive).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) _)

/-- The numeric quotient and remainder in the native outer counter are exactly
the two coordinates of the finite product used to charge the ordered roles. -/
theorem linear_teamClock (d : ℕ) (owner cost : ℕ → ℕ) (team overhead : ℕ) :
    (∑ q ∈ range (d*d), (overhead + if owner (q/d) = team then cost q else 0)) =
      teamClock (fun u : Fin d => owner u.val) team overhead (fun u v => cost (finProdFinEquiv (u,v)).val) := by
  let f (p : Fin d × Fin d) := overhead + if owner p.1.val = team then cost (finProdFinEquiv p).val else 0
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ p, f p := Fintype.sum_equiv finProdFinEquiv.symm _ f fun q => by
      dsimp only [f]; rw [Equiv.apply_symm_apply]; rfl
    _ = _ := Fintype.sum_prod_type f

/-- Clock for the native linear dispatcher with its actual setup, classifications,
advances and final guard, using the weight cap of the team chosen by the schedule. -/
theorem nativeTeamTicks_le {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s fixed each : ℕ) (cost : ℕ → ℕ) (positive : 0 < h*b)
    (role : ∀ u v : Fin l.groups, cost (finProdFinEquiv (u,v)).val ≤
      nativeRoleTicks blocks b h K s fixed each D.1 u v)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u)) cost ≤
      TeamRowPrepare.setup.slots + ((TeamRowPrepare.prepare.slots+5+nativeProbe n K h fixed each)*
      (l.groups^(n+1))^4 + nativeBit n b h K s*(1000000*X/256)) + 1 := by
  rw [TeamRows.ticks,hd,ht,linear_teamClock l.groups (fun u => mem (teams.owners+u)) cost team.val
    (TeamRowPrepare.prepare.slots+5)]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact teamClock_le_exterior result image team X _ _ _ _ (fun u v =>
    (role u v).trans (nativeRoleTicks_le blocks b h K s fixed each D.1 u v positive)) cap

/-- Read a physical role allowance at the corresponding linear counter position. -/
def roleAt {d : ℕ} (role : Fin d → Fin d → ℕ) (q : ℕ) :=
  if hq : q < d*d then
    let p := finProdFinEquiv.symm (⟨q,hq⟩ : Fin (d*d))
    role p.1 p.2
  else 0

/-- The actual ordered row key retrieves its role in either orientation. -/
theorem roleAt_pair {d : ℕ} (role : Fin d → Fin d → ℕ) (u v : Fin d) :
    roleAt role (finProdFinEquiv (u,v)).val = role u v := by
  simp only [roleAt,dite_eq_left (finProdFinEquiv (u,v)).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- At the actual role allowance, the only length-dependent terms in the team clock
are the fourth power of the number of labels and the scaled team cap. -/
theorem nativeTeamTicks_at_roles {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s fixed each : ℕ) (positive : 0 < h*b)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (nativeRoleTicks blocks b h K s fixed each D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      TeamRowPrepare.setup.slots + ((TeamRowPrepare.prepare.slots+5+nativeProbe n K h fixed each)*
      (l.groups^(n+1))^4 + nativeBit n b h K s*(1000000*X/256)) + 1 :=
  nativeTeamTicks_le result image team dispatch hd ht X s fixed each _ positive
    (fun u v => (roleAt_pair _ u v).le) cap

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedScalar

/-! # Integer contraction of physical timed teams from their local row laws -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal TeamSiteEvents
open scoped Classical BigOperators

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "physical" => machine P lib mark

/-- The concrete local coefficient expansion and link dictionary yield the original
bounded RAM's exact signed value. At no point must the original private table halt
on an arbitrary string. -/
theorem eventually_installed_value_of_models (hm : ∀ j, (lib j).alphabet.blank ≠ mark j)
    (models : ∀ {n d e w} (X : Row.Site P lib mark n d e w),
      Row.forward X (X.raw.length^25) ∧ Row.supplied X (X.raw.length^25)) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          G.value pin ext u = nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_rows_of_models P lib mark models,eventually_wired_value P lib mark,
    eventually_ge_atTop 1] with n rows word positive
  intro R r w a d link e S fit hr geo hw hd hL hH u pin ext ibase hbase starbase G F own M
  let E := Wires.Edge r reg w e (w+1)
  let L := fun (int : E → Bool) (j : Fin r) => installedLeaves P lib mark n (List.ofFn (G.word pin ext int u j))
  let T := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
    ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
  have dict : LeafDictionary T L := by
    intro int j f reads bs neg
    exact (rows R r w a d link e S fit hr geo hw hd hL hH u pin ext ibase hbase starbase own
      int j f reads bs (some neg)).2 neg rfl
  have hlib : T.lib = macros (fun j => TimedSupply.shadow (n^25) (lib j)) (n^25+1) :=
    (TimedSupply.macros_eq lib mark hm (n^25)).symm
  have budget : max 1 (n^25+1-1) ≤ T.privateClock := by
    change max 1 (n^25+1-1) ≤ n^25
    rw [Nat.add_sub_cancel]
    exact max_le (Nat.pow_pos positive) le_rfl
  have signed := nativeValue_of_leaf_dictionary T L (fun j => TimedSupply.shadow (n^25) (lib j)) (n^25+1) hlib budget dict
  have transfer := Macro.nativeValue_setup_timed T lib mark hm (n^25) rfl
  apply Eq.trans _ (signed.trans transfer)
  unfold Wiring.value
  apply Finset.sum_congr (by ext; simp)
  intro int _
  apply Finset.prod_congr rfl
  intro j _
  have val := word S fit u j pin ext int
  apply val.trans
  rw [TeamContraction.Replay.paths_eq_sum]
  change ∑ z ∈ L int j, TeamTape.haltWeight true z.2 = _
  exact (Finset.sum_attach (L int j) (fun z => TeamTape.haltWeight true z.2)).symm

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedRowCoverage

/-! # Complete timed processor coverage on arbitrary physical supplies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamLocalClock TeamSiteChoices TeamSiteEvents SupplyRun
open RAMTape.PublicExprMachine
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "N" => X.raw.length^25

private theorem supplied_live (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (emit : forward X N)
    (u : Supply) (s : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit) :
    (∃ bits sg T, Prefix u bits ∧ Model X bits sg False T) ∨
    ∃ es out, Prefix u (chunkBits es) ∧ Endpoint X N es out ∧
      Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es) := by
  obtain ⟨_,_,_,read,meter⟩ := start_live X s elapsed frame safe []
  let c := X.window elapsed
  have clock : (startBank X ∘ loopPort) ∘ Port.clock = c.bank X.pub s := by rw [read]; exact X.loopBank_clock ..
  have work : Work.Ready X.hw₂ (2^e) X.initial (startBank X ∘ loopPort) := by rw [read]; exact X.loopBank_work ..
  obtain ⟨es,z,fin,v,ch,pre,stop,t,q,out,_,run,ok,_⟩ := supplied_run P X.pub lib mark hm N X.last s c u
    (some false) X.initial (startBank X) [] (X.windowSafe elapsed safe) clock work meter X.space
  have finish (f : Frame w r) (cert : Endpoint X N es f) :
      (∃ bits sg T, Prefix u bits ∧ Model X bits sg False T) ∨
      ∃ es out, Prefix u (chunkBits es) ∧ Endpoint X N es out ∧
        Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es) :=
    Or.inr ⟨es,f,pre,cert,emit es f cert⟩
  cases v with
  | accepted =>
    have guard : exit P X.pub z fin = .accepted := by cases stop; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.accepted fin.elapsed)
    unfold Endpoint
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inl ⟨Prod.ext guard hb,rfl⟩⟩
  | handoff =>
    have guard : exit P X.pub z fin = .handoff z.pc := by cases stop; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.live (packed w z.pc.val) z.reg fin.elapsed)
    unfold Endpoint
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inr ⟨Prod.ext guard hb,rfl⟩⟩
  | reject =>
    rw [List.append_nil] at run
    obtain ⟨T,model⟩ := rejected_loop_model X s z elapsed frame safe _ _ run ok
    exact Or.inl ⟨chunkBits es,none,T,pre,model⟩

/-- Genuine endpoint emission and the timed site on every branch supply together
cover malformed predecessors, invalid fetches, overlarge burst addresses and native
timeouts. -/
theorem supplied_of_forward (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (emit : forward X N) :
    supplied X N := by
  intro u
  have bad (h : Startup.result p X.frame X.limit = .reject) :
      ∃ bits sg T, Prefix u bits ∧ Model X bits sg False T := by
    obtain ⟨T,m⟩ := invalid_startup X h
    exact ⟨[],none,T,prefix_nil u,m⟩
  by_cases safe : X.frame.elapsed ≤ X.limit
  · cases frame : X.frame with
    | live word regs elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [frame,Frame.elapsed] using safe
      by_cases valid : word.val < p
      · let pc : Fin p := ⟨word.val,valid⟩
        have eq : packed w pc.val = word := Fin.ext (packed_val word.isLt)
        exact supplied_live X hm emit u ⟨pc,regs⟩ elapsed (by simpa only [eq] using frame) ok
      · apply Or.inl (bad ?_)
        simp [Startup.result,frame,Frame.elapsed,ok,(TeamLocalClockPC.lookup_reject_iff ..).mpr (Nat.le_of_not_gt valid)]
    | accepted elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [frame,Frame.elapsed] using safe
      have cert : Endpoint X N [] (.accepted elapsed) := by
        unfold Endpoint; rw [frame]; exact ⟨rfl,ok,rfl⟩
      exact Or.inr ⟨[],.accepted elapsed,prefix_nil _,cert,emit [] _ cert⟩
  · apply Or.inl (bad ?_)
    simp [Startup.result,safe]

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedRowFinish

/-! # Checked physical closure and sorting of a native timed row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff Layout
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "oldLib" => fun j => extend (lib j) (mark j)
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw
local notation "Full" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Extending a real timed run through the physical sorter retains its actual sign,
including a valid row whose native private table returned zero. -/
theorem finish (es : List (TeamRAM.Event w)) (sg : Option Bool) (ok : Bool) (body : ℕ)
    {ticks : ℕ} {out : Full} (bound : ticks+1 ≤ X.preludeTicks+Processor.Budget.endpoint r w body)
    (path : StackRuns (replay (code P lib mark)) ticks (.site Processor.start,chunkBits es) initial
      (.site (.block (TeamSite.Endpoint.finishLabel sg ok)),[]) out)
    (route : Processor.RouteReady n X.fields X.primary X.secondary (out ∘ TeamClocked.Port.user))
    (buffered : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (out ∘ TeamClocked.Port.user ∘ buffer)) :
    Model X (chunkBits es) sg (ok = true ∧ X.sorted es) (X.cost body es) := by
  cases ok with
  | false =>
    refine ⟨ticks,?_,_,_,false,path,rfl,by simp,fun z => by simp [Checked,TeamSite.Endpoint.finishLabel],by simp⟩
    unfold Processor.Row.Context.cost
    have pos : 0 < Processor.Budget.sort n d e w := by unfold Processor.Budget.sort; omega
    omega
  | true =>
    let view := out ∘ TeamClocked.Port.user
    have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.rows es X.primary) (view ∘ buffer) := X.rows_primary es ▸ buffered
    obtain ⟨t,ht,q,b,sorted,go,unmasked,check,row⟩ := Processor.closeSort_replay P oldLib sg n X.hw₂ X.capacity
      X.fields X.primary X.secondary (X.rows es) (fun u h => by simp [Processor.Row.Context.rows,X.distinct u h])
      view route X.hd X.hw X.hB X.hL hb (Processor.Budget.sort n d e w) (by rfl)
    have run := postlude_run P lib mark ((Processor.endpoint_done P oldLib sg view []).trans (go [])) (by trivial) out
    rw [installStacks_eq (fun _ _ => TeamClocked.Port.user.inj) out view (fun _ => rfl)] at run
    have physical : code P lib mark (.site (.sort sg (some q))) = .halt (sorted && sg.isSome) := by
      change (Processor.code P _ _).rename _ _ = _
      rw [row]; rfl
    refine ⟨_,?_,_,_,_,path.trans run,physical,?_,?_,?_⟩
    · change t < Processor.Budget.sort n d e w+Processor.Budget.close w (2^e) (X.rows es X.primary).length at ht
      rw [X.rows_primary] at ht
      unfold Processor.Row.Context.cost; omega
    · simp only [Bool.and_eq_true_iff,true_and,Processor.Row.Context.sorted]
      exact and_congr_left (fun _ => check)
    · intro z
      constructor
      · rintro ⟨st,e,yes⟩
        obtain ⟨rfl,h⟩ := Processor.Label.sort.inj (Label.site.inj e)
        obtain rfl := Option.some.inj h
        exact ⟨⟨rfl,check.mp (StackOp.halt.inj (unmasked.symm.trans yes))⟩,rfl⟩
      · rintro ⟨⟨_,good⟩,rfl⟩
        exact ⟨q,rfl,check.mpr good ▸ unmasked⟩
    · intro _; rfl

/-- Outside the endpoint every physical stack still agrees with the literal
prelude after a complete native block, including every proposed sorter stream. -/
theorem endpoint_frame {out : Full} (fr : Framed (startBank X) out) :
    installStacks Processor.endpoint X.base (out ∘ TeamClocked.Port.user ∘ Processor.endpoint) =
      out ∘ TeamClocked.Port.user := by
  apply installStacks_frame (target:=out ∘ TeamClocked.Port.user) Processor.endpoint_injective (fun _ => rfl)
  intro j absent
  have outside : ∀ i, loopPort i ≠ TeamClocked.Port.user j := fun i eq =>
    absent (.site i) (TeamClocked.Port.user.inj eq)
  exact (fr _ outside).trans ((installStacks_at (fun _ _ => TeamClocked.Port.user.inj) initial (decodedSite X) j).trans
    (installStacks_outside X.base _ absent))

/-- The RAM block cannot alter the outgoing stream or the empty frame-generation
scratch prepared by the real predecessor decoder. -/
theorem endpoint_streams {out : Full} (fr : Framed (startBank X) out) :
    out (.user .outgoing) = X.base .outgoing ∧ out (.user .payload) = [] ∧ out (.user .tmp) = [] := by
  let ep := X.base ∘ Processor.endpoint
  let desc := Startup.decoded X.pub X.frame X.block (Startup.remaining p X.frame X.limit) X.cap []
  let mid := installStacks TeamSite.Endpoint.startup ep desc
  have get (i : TeamSite.Endpoint.Port r k ((m+1)*g)) (apart : ∀ j, TeamSite.Endpoint.Port.site j ≠ i) :
      out (.user (Processor.endpoint i)) = mid i := by
    have absent : ∀ j, loopPort j ≠ TeamClocked.Port.user (Processor.endpoint i) := fun j eq =>
      apart j (Processor.endpoint_injective (TeamClocked.Port.user.inj eq))
    exact (fr _ absent).trans ((installStacks_at (fun _ _ => TeamClocked.Port.user.inj) initial (decodedSite X) _).trans
      (installStacks_at Processor.endpoint_injective X.base mid i))
  exact ⟨(get .outgoing (by simp)).trans (installStacks_outside ep desc (fun j => by cases j <;> simp [TeamSite.Endpoint.startup])),
    (get .payload (by simp)).trans ((installStacks_outside ep desc (fun j => by cases j <;> simp [TeamSite.Endpoint.startup])).trans X.payload),
    (get .tmp (by simp)).trans (installStacks_at TeamSite.Endpoint.startup_injective ep desc Startup.Port.tmp)⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedRowHalt

/-! # The timed physical processor row after its predecessor has halted -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape RAMTape.PublicExprMachine BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0065 (step_unique)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0192 (step_next)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0317 (post_step replay_successors)

/-- Remove a deterministic prefix from a longer trace ending at a halt. -/
private theorem suffix_to_halt {K Q : Type*} [DecidableEq K] {C : StackCode K Q}
    {p n : ℕ} {q a start b last c sign}
    (head : StackRuns C p q a start b) (full : StackRuns C n q a last c) (halt : C last = .halt sign) :
    ∃ t, p+t = n ∧ StackRuns C t start b last c := by
  induction head generalizing n with
  | nil => exact ⟨n,Nat.zero_add _,full⟩
  | cons first _ ih =>
    cases full with
    | nil => cases first <;> simp_all
    | cons second rest =>
      obtain ⟨rfl,rfl⟩ := step_unique first second
      obtain ⟨t,ht,run⟩ := ih rest
      exact ⟨t,by omega,run⟩

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "old" => Processor.code P (fun j => extend (lib j) (mark j))
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw

private theorem ends_in_postlude {t s s' z z'}
    (run : StackRuns (replay old) t z s z' s') (start : postlude P z.1) : postlude P z'.1 := by
  induction run with
  | nil => exact start
  | @cons q s q' s' _ _ _ step _ ih =>
    apply ih
    exact step_next step (replay_successors (postlude P) (old q.1) q.2 (post_step P lib mark q.1 start))

/-- A halted incoming frame is propagated and checked on the real metered machine,
including bad elapsed clocks, incorrect outgoing frames and failed sorter checks.
The physical prefix and postlude have exactly the original combined tick count. -/
theorem halted_model (elapsed : Word w) (frame : X.frame = .accepted elapsed) :
    Model X [] (some false)
      (Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧ X.sorted [])
      (X.cost 0 []) := by
  obtain ⟨t,ht,q,out,b,full,halt,valid,checked,sign⟩ := X.halted_model elapsed frame
  obtain ⟨_,_,oldStart,newStart⟩ := decoded_start X []
  have stop : replay old (q,[]) = .halt b := by simp [replay,halt]
  obtain ⟨length,add,tail⟩ := suffix_to_halt oldStart full stop
  have beginPost : postlude P (Processor.Label.block (Q:=Q) (m:=m+1) (g:=g)
      (Endpoint.afterStartup X.last (Startup.result p X.frame X.limit))) := by
    rw [frame]
    by_cases ok : elapsed ≤ X.limit <;> simp [Startup.result,Frame.elapsed,ok,Endpoint.afterStartup,postlude]
  have terminal := ends_in_postlude tail beginPost
  have suffix := postlude_run P lib mark tail beginPost initial
  refine ⟨_,add ▸ ht,.site q,_,b,newStart.trans suffix,?_,valid,?_,sign⟩
  · rw [site_row P lib mark q (fun last sg j pc eq => by subst q; exact terminal),halt]
    rfl
  · intro z
    simpa only [Checked,Processor.Row.Checked,Label.site.injEq] using checked z

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedPacketRowInverse

/-! # Inverting every returning native packet row into physical bit assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem program_native (ms : List Mode) : (program ms).nativeOnly = true := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    exact Bool.and_eq_true_iff.mpr ⟨by cases m <;> decide,ih⟩

/-- The complete packet scan and its dispatch table contain only native instructions. -/
theorem loop_nativeOnly (n b h K s : ℕ) :
    (rowLoop (packetCandidate n) (ownedPacket n b h K s)).nativeOnly = true := by
  have prepare := (packetCandidate n).nativeOnly_of_unsigned (packetCandidate_frame n).1
  have first : (ownedPrefix n K h).nativeOnly = true := by
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨by decide,program_native _⟩,decodeOwner.nativeOnly_of_unsigned (by decide)⟩
  have tail : (scatterPacket n b h K s).nativeOnly = true := dispatch_nativeOnly _ (fun _ _ _ => program_native _)
  simp only [rowLoop,ownedPacket,Code.nativeOnly,prepare,first,tail,Bool.and_self]

/-- All fetched PCs in the complete native packet row carry the native opcode tag. -/
theorem native_tags (n b h K s : ℕ) :
    ∀ pc, (rowLoop (packetCandidate n) (ownedPacket n b h K s)).program.tag pc = .native :=
  Code.program_tag_native _ (loop_nativeOnly n b h K s)

/-- Every actual native return of this entire row recovers physical private assignments, with
the complete trace, sign, cost and final memory of that realization. All original crossing and
non-owned data agree. Two returns on the same chronological word agree in their full state. -/
theorem recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r₀ : Bank w) (m₀ : Memory w) (entry : D.Entry r₀ m₀)
    (prepared : D.PreparedRow src m₀) (positive : 0 < D.stride) (width : selectorWidth n K h ≤ D.stride)
    (allocation : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ 2^w)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    {es t mt} (run : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r₀ m₀ es t mt) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      TraceOK es (rowChoices packetTrialValid (D.withWords x z).choices) es.length ∧
      traceCost es ≤ (∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1 ∧
      (D.withWords x z).At r₀ m₀ (packetTrials n d blocks) t mt := by
  let bs := es.flatMap TeamRAM.Event.choices
  obtain ⟨x,z,outside,routed,tape⟩ := D.realize_tape (ChoiceTape.extend bs)
  let E := D.withWords x z
  have start : E.Entry r₀ m₀ := ⟨entry.scan,entry.group,entry.axis,entry.dim,entry.width,entry.count,
    entry.selector,entry.crossing⟩
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := E.scatterRow_run pub mac src r₀ m₀ start
    (D.prepared_withWords m₀ prepared x z routed) positive width allocation fit
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (packetTrials n d blocks))
  have agree := (congrArg (· ++ a) (tr.2.1.trans tape)).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (native_tags n b h K s) canon run agree
  exact ⟨x,z,outside,routed,tr,cost,state⟩

/-- Equal chronological private choices on two actual returns yield the same whole row path. -/
theorem unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt fs y my}
    (first : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r m es t mt)
    (second : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r m fs y my)
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = y ∧ mt = my :=
  unique_returns (native_tags n b h K s) first second (tail := []) (tail' := []) (by simpa using eqn)

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI

end
