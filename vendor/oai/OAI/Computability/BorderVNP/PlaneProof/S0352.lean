module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0340
public import OAI.Computability.BorderVNP.PlaneProof.S0236
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0296
public import OAI.Computability.BorderVNP.PlaneProof.S0344
public import OAI.Computability.BorderVNP.PlaneProof.S0339

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryBootPaths

/-! # Attaching the common-header and branch instructions to the geometry returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots JointHeader DiagonalResidueRAM

/-- The actual contiguous startup arena protects the input, the 112 frame words and the
entire common header from the subsequent substituted and live-copy writes. -/
theorem arena_pin_clear {w d : ℕ} (arena : StartupArena) (u : Fin arena.teams) (off : ℕ)
    (packet : ReferencePacket w d) :
    let L := (arena.operands u off packet).layout
    PinClear L 0 (L.processors*L.stride) ∧ PinClear L arena.frame 112 ∧
      PinClear L arena.broadcastBase arena.header := by
  intro L
  have str : L.stride = arena.stride := by
    change arena.literal+(arena.teams-1)*arena.link+arena.literal = 2*arena.literal+(arena.teams-1)*arena.link
    omega
  have iv : L.ibase = arena.frame+112+arena.copied+arena.header := rfl
  have hv : L.hbase = arena.frame+112+arena.copied+arena.header+arena.count := rfl
  have total : L.processors*L.stride = arena.frame := by rw [str]; rfl
  have bcast : arena.broadcastBase = arena.frame+112+arena.copied := rfl
  simp only [PinClear,total,bcast,iv,hv]; omega

/-- The physical startup, copy, positive branch-word probe and conditional jump extend the
actual returning evaluation paths bijectively. They leave the returned words intact and add
their own measured number of ticks plus the two dispatch instructions. -/
theorem ProfilePaths.with_startup {w o k time dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ} {resident : (Fin k → Bool) → Memory w → Prop}
    (f : BroadcastFrame) {trace ready saved} (boot : Runs pub mac bootHeader bank mem trace ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0)
    (inside : ProfilePaths body k pub mac (Function.update ready 10 (saved f.dst)) saved ok time dest words resident) :
    ProfilePaths (withStartup body) k pub mac bank mem ok (traceCost trace+2+time) dest words resident := by
  obtain ⟨u,mu,pre,header,events,start,read⟩ := Runs.seq_iff.mp boot
  let dispatch := dispatchPrefix f saved pre header
  have effects := dispatchPrefix_effects f start read
  have code : selected f body saved = body := ite_eq_right mode
  have eqv : ∃ e : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac bank mem, ∀ z, (e z).val = (dispatch++z.val.1,z.val.2) :=
    ⟨startupReturnEquiv f body start read stable, startupReturnEquiv_val f body start read stable⟩
  rw [code] at eqv
  obtain ⟨ext,added⟩ := eqv
  have timeD : traceCost dispatch ≤ traceCost trace+2 := by
    rw [events,Transmission.cost_append,start.deterministic_cost (by decide),read.deterministic_cost (by decide)]
    exact effects.1.cost
  have bitsD : dispatch.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (effects.1.choices e he))
  refine ⟨ext.nonempty_congr.symm.trans inside.passes,?_,?_⟩
  · intro accepted
    obtain ⟨E,eff⟩ := inside.outputs accepted
    refine ⟨E.trans ext,fun g => ?_⟩
    simp only [Equiv.trans_apply,added,List.flatMap_append,bitsD,List.nil_append,Transmission.cost_append]
    have sign : signedWeight (dispatch++(E g).val.1) = 1 := by
      have plus : signedWeight dispatch = 1 := effects.2
      simpa only [signedWeight,List.map_append,List.prod_append,one_mul] using congrArg₂ (·*·) plus (eff g).2.2.1
    exact ⟨(eff g).1,Nat.add_le_add timeD (eff g).2.1,sign,(eff g).2.2.2⟩
  · intro path g choices
    obtain ⟨z,rfl⟩ := ext.surjective path
    rw [added,List.flatMap_append,bitsD,List.nil_append] at choices
    rw [added]; exact inside.memory z g choices

/-- Enlarge a verified runtime bound while retaining the same complete history equivalence. -/
theorem ProfilePaths.mono {w o k time later dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ} {resident : (Fin k → Bool) → Memory w → Prop}
    (p : ProfilePaths body k pub mac bank mem ok time dest words resident) (h : time ≤ later) :
    ProfilePaths body k pub mac bank mem ok later dest words resident := by
  refine ⟨p.passes,fun good => ?_,p.memory⟩
  obtain ⟨E,hr⟩ := p.outputs good
  exact ⟨E,fun g => ⟨(hr g).1,((hr g).2.1).trans h,(hr g).2.2⟩⟩

/-- Project the physical resident-memory assertion to a form used by the subsequent stages. -/
theorem ProfilePaths.map_memory {w o k time dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ}
    {source target : (Fin k → Bool) → Memory w → Prop}
    (p : ProfilePaths body k pub mac bank mem ok time dest words source) (h : ∀ g m, source g m → target g m) :
    ProfilePaths body k pub mac bank mem ok time dest words target :=
  ⟨p.passes,p.outputs,fun z g bits => h g _ (p.memory z g bits)⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryRoutingImage

/-! # The routed sparse memory image for each accepted original history

The terminal emitter writes cable triples, source and destination offsets, private and
live pairs, and the remaining public output words. The physical prefix produces those
arrays on the very same path that reads the chosen original pack history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator GeometryFrameEncoding
open Shortening.Adaptive Packing Packing.RoutingOutputs DiagonalResidueRAM ParseBatchSort

variable {s m n c d k b j a o : ℕ} {Z : Type*} [Fintype Z]

/-- The full routing word emitter, sharing the single guard already computed by the public
history circuit. Selecting its word wires costs zero gates. -/
noncomputable def routingEmitter (F : CellAddressCircuit.Fields s m n c d k b Z) (hk : k ≤ b)
    (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o b)) :
    VerifierNetwork.Frame Z (Fin (m*3+(RoutingOutputs.count m c j a+o)) × Fin b) := (full F hk old ports rest).select Sum.inl

variable {K T reserve W : ℕ} {A : ℕ → Type*} {V G : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (G i)]
variable {X : Type*} [Fintype X]

set_option maxHeartbeats 950000 in
/-- The row image, exact array of remaining public words, and surviving low-memory data
of every complete native prefix agree with the terminal state of the unique original pack
history. Each true private substitution is counted exactly once at the physical reader. -/
theorem bounded_routing_images (epoch : ∀ i, (Fin K → A i) → ProfileSum (A (i+1)))
    (good : ∀ i, A i → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {v // good 0 v}) (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A V) (steps : Steps K T V G) (correct : LocalCorrect C (fun i z v => rep i z v.val) steps)
    (bottom : VerifierNetwork.Frame X (V 0)) (x : X → Bool) (base : rep 0 (bottom.eval x) leaf.val)
    (widths : ℕ → ℕ) (order : ∀ i, G i ≃ Fin (widths i)) (fit : broadcastWidth K widths T ≤ reserve)
    (F : CellAddressCircuit.Fields s m n c d k b ((X ⊕ Fin reserve) ⊕ V T)) (hk : k ≤ b) (hb : b ≤ W)
    (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V T) (Outputs o b))
    (body : Code) (guesses : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (time dest : ℕ) (word : Fin reserve → Bool) {resident : (Fin guesses → Bool) → Memory W → Prop} :
    let hist := compile steps T le_rfl (repeatLeaf K bottom T)
    let ord := broadcastOrder K widths order T
    let ok := validProfile ord fit (fun g => hist.eval (Sum.elim x g) (.inr ()) = true) word
    let emit := routingEmitter F hk old ports rest
    let accepted := acceptedOuterBounded epoch good closed leaf C rep steps correct bottom x base
    let E := acceptedBroadcastOfEquiv ord fit _ accepted
    ProfilePaths body guesses pub mac bank mem ok time dest (emittedWords hist ord fit emit x word) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (E q).val = word) ∧
    ∀ q, (E q).val = word → ∃ z : V T → Bool, rep T z ((packHistory leaf.val epoch T).term q) ∧
      ∃ R : (Fin guesses → Bool) ≃ Returns body pub mac bank mem, ∀ g,
        let v := R g
        let y := Sum.elim (Sum.elim x word) z
        v.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost v.val.1 ≤ time ∧ signedWeight v.val.1 = 1 ∧
        Image F old ports y dest (readings v.val.2.2) ∧
        (∀ i : Fin o, v.val.2.2 (dest+m*3+RoutingOutputs.count m c j a+i.val) = DiagonalResidueRAM.word W
          (value fun t => rest.eval y (.inl (i,t)))) ∧ resident g v.val.2.2 := by
  intro hist ord ok emit accepted E paths
  obtain ⟨exactly,hs⟩ := bounded_history_paths epoch good closed leaf C rep steps correct bottom x base widths order fit
    emit body guesses pub mac bank mem time dest word paths
  refine ⟨exactly,fun q eq => ?_⟩
  obtain ⟨z,represented,R,eff⟩ := hs q eq
  refine ⟨z,represented,R,fun g => ?_⟩
  let y := Sum.elim (Sum.elim x word) z
  have raw (i : Fin (m*3+(RoutingOutputs.count m c j a+o))) : (R g).val.2.2 (dest+i.val) = DiagonalResidueRAM.word W
      (value fun t => (full F hk old ports rest).eval y (.inl (i,t))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hb))]
    simpa only [emit,routingEmitter,Frame.select_eval,y,readings] using (eff g).2.2.2 i
  have img := of_packed_words F hk hb old ports rest y dest (R g).val.2.2 raw
  exact ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,img.1,img.2,paths.memory (R g) g (eff g).1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingArenaRoom

/-! # Padding guard allocations in the complete cube routing arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA CubeArena VPVNP.BurstRAM Tally

/-- The five pointers used by the padding verifier in the shared cube arena. -/
def arenaPointers (L : CubeArena.Layout) : Pointers :=
  ⟨L.powerBase,L.ownerBase,L.widthBase,L.pairDirectory,L.singleBank⟩

private theorem public_bounds (L : CubeArena.Layout) :
    L.widthBase+L.alphabet^2 ≤ L.stop ∧ L.powerBase+(L.n+1) ≤ L.stop ∧
    L.ownerBase+L.header.d ≤ L.stop ∧ L.pairDirectory+3*L.alphabet^2 ≤ L.stop ∧
    L.vertexBase ≤ L.stop := by
  have e : L.records ≤ L.stop := by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
    omega
  unfold CubeArena.Layout.records CubeArena.Layout.hostDirectory CubeArena.Layout.pairDirectory
    CubeArena.Layout.ownerBase CubeArena.Layout.teamTotals CubeArena.Layout.groupWeights
    CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase at *
  have hv : L.vertexBase ≤ L.widthBase := by
    unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
      CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
    omega
  omega

/-- One bound on the actual arena's high-water address gives all physical array and
arithmetic extents for the native padding verifier. -/
theorem physicalRoom_of_arena {w : ℕ} (L : CubeArena.Layout) (frame team : ℕ)
    (axis : Fin (L.n+1)) (hd : 0 < L.header.d) (fit : L.stop < 2^w) :
    PhysicalRoom ((arenaPointers L).layout frame team L.header.packetBase axis L.header.d L.header.blocks L.b L.h L.K L.s)
      w L.n L.header.d L.header.blocks L.b L.h L.K L.s := by
  obtain ⟨widths,_,owners,triples,vertices⟩ := public_bounds L
  have hZ : 0 < L.alphabet := pow_pos hd _
  have pos : 0 < L.alphabet^2 := pow_pos hZ _
  have stride := Nat.le_mul_of_pos_left (L.header.blocks*(L.h*L.b)) pos
  have singles : L.singleBank+L.alphabet^2*(L.header.blocks*(L.h*L.b)) ≤ L.stop := vertices
  have packet : L.packetEnd ≤ L.stop :=
    (show L.packetEnd ≤ L.singleBank from by unfold CubeArena.Layout.singleBank; omega).trans
      (L.separated.2.1.trans vertices)
  have widthEnd := widths.trans_lt fit
  constructor
  · change L.header.d^(L.n+1)*L.header.d^(L.n+1) < 2^w
    change L.alphabet*L.alphabet < _
    rw [← pow_two]
    omega
  · omega
  · exact owners.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,Layout.count,← pow_two,CubeArena.Layout.alphabet] using widths.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,Layout.count,← pow_two,CubeArena.Layout.alphabet] using triples.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,← pow_two,CubeArena.Layout.alphabet] using singles.trans fit.le
  · exact packet.trans fit.le

/-- The installed secondary header and a fitted cube arena also bound the selected
power-table address and the outer-loop count. -/
theorem bootstrapRoom_of_arena {w : ℕ} (L : CubeArena.Layout) (B : Bootstrap w) (pub : Arg → Word w)
    (axis : Fin (L.n+1)) (hd : 0 < L.header.d) (fit : L.stop < 2^w)
    (header : L.header = B.stat L.header.d L.n L.header.blocks L.b L.h L.s)
    (installed : L.header.Fits w L.n (selectorWidth L.n L.K L.h) (readings pub 0))
    (profile : B.profile < 2^w) (bc : L.h*L.b < 2^w) :
    B.Room (arenaPointers L) pub L.header.d L.n L.header.blocks L.b L.h L.K L.s := by
  have room := physicalRoom_of_arena L 0 0 axis hd fit
  exact ⟨header ▸ installed,profile,bc,(public_bounds L).2.1.trans fit.le,room.pairs⟩

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingTableReadback

/-! # Native greedy, directed interval and packet-directory readout for padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress Crossing Physical NativeIntervals PairDirectory VPVNP.MotifBase Tally
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0253 (key_surj)

variable {n blocks b h K s : ℕ}

/-- Words retained from the three actual native producers when the padding verifier
starts. Only the addressed owner and data words are needed. -/
structure TableReadback (P : Pointers) (d n : ℕ) (final : ℕ → ℕ) (teams : TeamNative.Layout)
    (scheduled : ℕ → ℕ) (interval : NativeIntervals.Layout) (widths : ℕ → ℕ)
    (pair : PairDirectory.Layout) (table : ℕ → ℕ) : Prop where
  /-- The greedy owner words. -/
  owner : ∀ g : Fin d, final (P.owners+g.val) = scheduled (teams.owners+g.val)
  /-- The occupied-width array written by the native crossing interval scan. -/
  width : ∀ key < d^(n+1)*d^(n+1), final (P.widths+key) = widths (interval.widths+key)
  /-- The three-word array filled by the native packet directory. -/
  fields : ∀ key < d^(n+1)*d^(n+1), ∀ f < 3, final (P.triples+3*key+f) = table (pair.table+3*key+f)

/-- The full physical header follows from the actual greedy scheduler for the passing
declaration, the directed-width readout, and the actual native three-word directory image. -/
theorem TableReadback.header {P : Pointers} {weights : GroupWeights.Layout} {teams : TeamNative.Layout}
    {orig scheduled final widths table origTable : ℕ → ℕ} {interval : NativeIntervals.Layout}
    {pair : PairDirectory.Layout} (words : TableReadback P weights.groups n final teams scheduled interval widths pair table)
    (result : GroupWeights.ScheduleResult weights teams orig scheduled)
    {decl : LengthDeclaration n weights.groups} (select : Packet n weights.groups blocks → Selector n K h)
    (pass : passesLengths b s select decl) (label : Fin weights.cells → Label (n+1) weights.groups)
    {X : Type*} [Fintype X] (recv : X → Fin weights.cells) (dataWidth : X → ℕ)
    (image : GroupWeights.PhysicalImage weights orig blocks b K h decl label recv dataWidth)
    (tableImage : PairDirectory.Image pair origTable pair.count table)
    (shape : pair.d = weights.groups ∧ pair.axes = n+1 ∧ pair.blocks = blocks)
    (team : Fin (teams.r+1)) (frame packetBase : ℕ) :
    TailHeader decl.1 (greedyOwner teams.r b s label recv dataWidth select) Fin.valEmbedding team
      (P.layout frame team.val packetBase decl.1 weights.groups blocks b h K s)
      final (fun k => widths (interval.widths+k)) blocks b h K s := by
  refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,?_,fun k hk => words.width k hk,?_⟩
  · intro g
    exact (words.owner g).trans (greedyOwner_stored result select pass label recv dataWidth image g)
  · intro u v
    let k := code u*weights.groups^(n+1)+code v
    have key : k < weights.groups^(n+1)*weights.groups^(n+1) := by
      have bound := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
      change code v + weights.groups^(n+1)*code u < _ at bound
      simpa only [k,Nat.mul_comm,Nat.add_comm] using bound
    have z : pair.Z = weights.groups^(n+1) := by simp [PairDirectory.Layout.Z,shape.1,shape.2.1]
    have lt (x : Label (n+1) weights.groups) : code x < pair.Z := z ▸ (finFunctionFinEquiv x).isLt
    obtain ⟨kind,first,vertex⟩ := tableImage.lookup (code u) (code v) (lt u) (lt v)
    simp only [z,shape.1,shape.2.1,shape.2.2] at kind first vertex
    have zero := words.fields k key 0 (by decide)
    simp only [Nat.add_zero] at zero
    exact ⟨zero.trans kind,
      (words.fields k key 1 (by decide)).trans first,(words.fields k key 2 (by decide)).trans vertex⟩

/-- Every used width from the final native square table satisfies the actual physical
slot cap, including all pairs whose interval is empty. -/
theorem occupied_le {D m d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
    (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
    (image : interval.Image before interval.count dir)
    (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b))
    (key : ℕ) (hk : key < d^(n+1)*d^(n+1)) : dir (interval.widths+key) ≤ blocks*(h*b) := by
  obtain ⟨u,v,rfl⟩ := key_surj hk
  have codeEq : pairCode (productCode n d interval.alphabet hz) (u,v) = code u*d^(n+1)+code v := by
    change (finFunctionFinEquiv u).val*interval.alphabet+(finFunctionFinEquiv v).val = _
    rw [← hz]; rfl
  rw [← codeEq,rows.image_load image (u,v)]
  exact cap _

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubePacket

/-! # Native cube table lookup and field multiplication

The real packet reference emitter and gather inspect the assigned incident
bits. The common finite deck contains a one-word encoding of each field value,
so a second pass consumes exactly the selected words with one private call
per owned vertex, retaining a successful zero-valued entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA TeamRAM TeamContraction FieldProcessor
open DiagonalTallyPacketEmit BorderVNP.Cube BorderVNP.Cube.Tally FiniteScalarLibrary
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0273 (noBursts)

variable {n b h K s w m : ℕ} {Q : Type} {F : Type*} [Field F] [Fintype F]

/-- The fixed packet table lookup followed immediately by the actual scalar calls. -/
def code : Code := .seq producePacketIDs CubeScan.code

/-- Physical source of the selected cube entries owned by one team. -/
structure Inputs (n b h K s : ℕ) (F : Type*) where
  /-- Header addresses and owned vertex count. -/
  frame : DiagonalTallyPacketEmit.Frame
  /-- Native visit triples with their actual selectors, vertices and attached bit inputs. -/
  visits : Fin frame.count → Visit n b h K s
  /-- The fixed finite scalar of each cube table row. -/
  entry : TableEntry n b h K s → F
  /-- Start of the scalar table words in shared memory. -/
  table : ℕ
  /-- Start of the owned selected-word column. -/
  dst : ℕ
  /-- Antipodal demand offset. -/
  demand : ℕ

variable (X : Inputs n b h K s F)

/-- Actual frame, incident bits, recipes and fixed lookup words before the native
selection scan. Each entry maps to its own ordinary natural word. -/
structure WordPrepared (id : TableEntry n b h K s → ℕ) (pub : Arg → Word w) (mem : Memory w) : Prop where
  frame : X.frame.resident (readings pub) (readings mem)
  fits : X.frame.Fits (readings mem) w (pub 0).val
  recipe : X.frame.recipeAt (readings mem) n b h K s
  triples : ∀ i, (X.visits i).tripleAt (readings mem) (X.frame.triples+3*i.val)
  banks : ∀ i, VertexAt mem (X.visits i).base (X.visits i).selector (X.visits i).vertex (X.visits i).ends (X.visits i).supply
  zero : (mem X.frame.zeroAddr).val=0
  one : (mem X.frame.oneAddr).val=1
  below : ∀ i, ∀ r ∈ Cube.Tally.recipe (X.visits i).selector (X.visits i).vertex b s,
    r.address (X.visits i).base X.frame.zeroAddr X.frame.oneAddr<X.frame.descriptors
  tableWord : (mem ((pub 0).val+47)).val=X.table
  dstWord : (mem ((pub 0).val+71)).val=X.dst
  deck : ∀ k < 2^argumentWidth n b h K s, (mem (X.table+k)).val =
    idTable (selectorOrder n K h) (vertexOrder _) id k
  tableFit : X.table+2^argumentWidth n b h K s ≤ X.frame.descriptors
  separate : X.frame.refs+X.frame.count*X.frame.width ≤ X.dst
  room : X.dst+X.frame.count < 2^w

/-- The finite scalar program consumes the one-hot framing of each selected field value. -/
abbrev Prepared (pub : Arg → Word w) (mem : Memory w) :=
  WordPrepared X (fun e => CubeWord.encode (X.entry e)) pub mem

/-- Total actual work of the reference generation, lookup and scalar scan. -/
def Inputs.cost :=
  DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    X.frame.count*(2*(descStep.slots+1)+11)+(X.frame.count*X.frame.width)*(refStep.slots+1+8) +
    (CubeScan.setup.slots+5*X.frame.count+1)

/-- Native value of one visit read from its real selector and vertex arguments. -/
def Inputs.scalar (i : Fin X.frame.count) : F := X.entry ((X.visits i).entry X.demand)

/-- One genuine chronological native return on the true lookup deck, with the
exact field product of the assigned vertex entries. It consumes no private
choices, makes only one-word private calls, and is the only successful trace. -/
theorem run (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : Returns Q (Option Bool) F m 8) (fuel : ℕ) (bank : Bank w) (mem : Memory w)
    (prepared : Prepared X pub mem) (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<fuel) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    ∃ es z mz, Runs pub mac code bank mem es z mz ∧ Within X.cost 1 0 es ∧
      weight pub (combine F lib) (returns F lib old) fuel code bank es = ∏ i, X.scalar i ∧
      (∀ a < X.frame.descriptors, mz a = mem a) ∧
      ∀ fs t mt, Runs pub mac code bank mem fs t mt → fs=es ∧ t=z ∧ mt=mz := by
  intro mac
  obtain ⟨pre,t,mt,look,cost,atWord,keep,ordinary⟩ := producePacketIDs_runs pub mac bank mem X.frame X.visits
    (fun e => CubeWord.encode (X.entry e)) X.table X.dst X.demand prepared.frame prepared.fits prepared.recipe prepared.triples
    prepared.banks prepared.zero prepared.one prepared.below prepared.tableWord prepared.dstWord prepared.deck prepared.tableFit prepared.separate prepared.room
  have bounds := prepared.fits.frameBefore
  have finish := prepared.fits.room
  have outputs := prepared.fits.outputs
  have froom : (pub 0).val+71<2^w := by omega
  have num : (mt ((pub 0).val+46)).val = X.frame.count := (congrArg Fin.val (keep _ (by omega))).trans prepared.frame.1
  have ptr : (mt ((pub 0).val+71)).val = X.dst := (congrArg Fin.val (keep _ (by omega))).trans prepared.dstWord
  have read (i : Fin X.frame.count) := CubeWord.returned lib old (X.scalar i) (mt (X.dst+i.val))
    (CubeScan.event mt (X.dst+i.val)) wide (atWord i) rfl fuel clock
  obtain ⟨post,z,scan,scost,events,clean,unique⟩ := CubeScan.run pub mac t mt froom num ptr prepared.room.le
    (fun i hi => (read ⟨i,hi⟩).1)
  have fields : weight pub (combine F lib) (returns F lib old) fuel CubeScan.code t post = ∏ i, X.scalar i := by
    rw [positive_weight 1 pub _ _ fuel scan (by decide) (fun e he => (clean e he).2)]
    have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
      funext e; rcases e with ⟨a,bs,ys,sg⟩; cases a <;> rfl
    rw [flags]
    change ((FiniteScalarBatch.bursts post).map _).prod = _
    rw [events,List.map_map]
    let out (i : ℕ) := (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel (CubeScan.event mt (X.dst+i))).getD 0
    have col : (List.range X.frame.count).map out = List.ofFn X.scalar := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        have bi : i < X.frame.count := by simpa using hi
        simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
        have v := (read ⟨i,bi⟩).2
        change FieldProcessor.returned _ _ _ _ = some (X.scalar ⟨i,bi⟩) at v
        simp [out,v]
    change ((List.range X.frame.count).map out).prod = _
    rw [col,List.prod_ofFn]
  have neutral : weight pub (combine F lib) (returns F lib old) fuel producePacketIDs bank pre = 1 := by
    rw [positive_weight 1 pub _ _ fuel look (by decide) (fun e he => (ordinary e he).2.1)]
    have empty := noBursts look (by decide)
    have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
      funext e; rcases e with ⟨a,bs,ys,sg⟩; cases a <;> rfl
    rw [flags]
    change ((FiniteScalarBatch.bursts pre).map _).prod = _
    rw [empty]; rfl
  refine ⟨pre++post,z,mt,look.seq scan,⟨?_,?_,?_⟩,?_,keep,?_⟩
  · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost scost)
  · intro e he
    exact (List.mem_append.mp he).elim (fun h => (ordinary e h).2.2 ▸ Nat.zero_le 1) (CubeScan.burst_bound events e)
  · intro e he
    rcases List.mem_append.mp he with h | h
    · rw [(ordinary e h).1]; rfl
    · rw [(clean e h).1]; rfl
  · rw [code,weight_seq pub _ _ fuel look scan,neutral,one_mul,fields]
  · intro fs u mu other
    obtain ⟨v,mv,gs,ss,rfl,first,last⟩ := Runs.seq_iff.mp other
    obtain ⟨rfl,rfl,rfl⟩ := look.unique_of_deterministic (by decide : producePacketIDs.deterministic=true) first
    obtain ⟨rfl,rfl,rfl⟩ := unique ss u mu last
    exact ⟨rfl,rfl,rfl⟩

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPairViews

/-! # Both physical views of a shared pair in the native cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0232 (sender_regs)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins

private theorem shared_info (f : Delivery) (g : Cube.SharedRows.Layout) (u : Fin (R+1))
    {src : ℕ → ℕ} (em : g.Emitted src (f.before u)) (fit : g.Fits w src) (recBase : f.table.records = g.records)
    (ct : f.table.count = g.dataCount+g.groups.choose 2) {s t : ℕ} (hs : s < t) (ht : t < g.groups) :
    let i := g.rowIndex s t
    let row := (H u).rows i
    row.kind = 0 ∧ row.teamA.val = (f.row i).first ∧ row.teamB.val = (f.row i).second ∧
      row.width.val = (f.row i).width ∧ row.ordinal.val = f.table.ordinal f.row i ∧ g.LastWriteFields (H u).rows := by
  rw [f.ranges]
  let p := g.shared_range_fields (f.image u) f.allocated recBase ct em.rows hs ht
  let cols := tableRange_fields (f.image u) f.allocated (f.records u) (ct ▸ g.index_lt hs ht)
  exact ⟨Fin.ext p.1,cols.2.1,cols.2.2.1,cols.2.2.2.1,cols.2.2.2.2,
    Cube.SharedRows.Layout.LastWriteFields.of_scheduled (f.image u) f.allocated fit recBase ct em.rows⟩

/-- A co-located symbol pair gets the same single chronological guess in its
forward and reverse views. The width and the two addresses are the emitted ones. -/
theorem ReturnedDelivery.local_pair (f : Delivery) (g : Cube.SharedRows.Layout) (u : Fin (R+1))
    {src : ℕ → ℕ} (em : g.Emitted src (f.before u)) (fit : g.Fits w src)
    (recBase : f.table.records = g.records) (ct : f.table.count = g.dataCount+g.groups.choose 2)
    (room : g.banks+g.stride*g.groups^2 ≤ 2^w) {s t j : ℕ} (hs : s < t) (ht : t < g.groups)
    (first : (f.row (g.rowIndex s t)).first = u.val) (second : (f.row (g.rowIndex s t)).second = u.val)
    (inside : j < (f.row (g.rowIndex s t)).width) :
    let b := if (H u).bits (g.rowIndex s t) j then (1 : Word w) else 0
    (H u).history.val.2.2 (g.view s t+j) = b ∧ (H u).history.val.2.2 (g.view t s+j) = b := by
  let i := g.rowIndex s t
  let a := (H u).rows i
  obtain ⟨tag,ha,hb,hw,_,fields⟩ := shared_info f g u em fit recBase ct hs ht
  have self : (H u).team = a.teamA := Fin.ext ((f.bank u).team.trans (ha.trans first).symm)
  have same : a.teamA = a.teamB := Fin.ext ((ha.trans first).trans (hb.trans second).symm)
  have sel : a.selected (H u).team = some (some .sharedHere) := by
    change a.kind = 0 at tag
    rw [self]
    simp [Range.selected,Range.bank,decision,Decision.role,tag,same]
  have count := (f.fullCount u).trans ct
  apply (H u).local_shared
  · rw [count]; exact Cube.SharedRows.Layout.shared_lastWrite_A fields room _ hs ht sel (hw ▸ inside) (by decide)
  · rw [count]; exact Cube.SharedRows.Layout.shared_lastWrite_B fields room _ hs ht sel (hw ▸ inside) (by decide)

/-- Both ends of a remote pair read the *specified* shared exterior coordinate.
The relay and hop ordinal are computed from the public scheduler's prefix, and
both values are read from the returned RAM at their distinct ordered views. -/
theorem ReturnedDelivery.remote_pair (f : Delivery) (g : Cube.SharedRows.Layout) (u z : Fin (R+1))
    (different : u ≠ z) (src : Fin (R+1) → ℕ → ℕ) (em : ∀ v, g.Emitted (src v) (f.before v))
    (fit : ∀ v, g.Fits w (src v)) (recBase : f.table.records = g.records)
    (ct : f.table.count = g.dataCount+g.groups.choose 2) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    {s t j : ℕ} (hs : s < t) (ht : t < g.groups) (first : (f.row (g.rowIndex s t)).first = u.val)
    (second : (f.row (g.rowIndex s t)).second = z.val) (inside : j < (f.row (g.rowIndex s t)).width) :
    let i := g.rowIndex s t
    let k := f.table.ordinal f.row i+j
    let v := Routing.relay L.three different k
    ∃ p : Hop L.three L.width u v, p.1 = z ∧ p.2.val = k ∧
      let val := Fin.ofNat (2^w) ((L.exteriorEquiv ext).hop u v p).toNat
      (H u).history.val.2.2 (g.view s t+j) = val ∧ (H z).history.val.2.2 (g.view t s+j) = val := by
  let i := g.rowIndex s t
  let a := (H u).rows i
  let b := (H z).rows i
  obtain ⟨tagA,ua,ub,uw,uo,uFields⟩ := shared_info f g u (em u) (fit u) recBase ct hs ht
  obtain ⟨tagB,za,zb,zw,zo,zFields⟩ := shared_info f g z (em z) (fit z) recBase ct hs ht
  have selfA : (H u).team = a.teamA := Fin.ext ((f.bank u).team.trans (ua.trans first).symm)
  have selfB : (H z).team = b.teamB := Fin.ext ((f.bank z).team.trans (zb.trans second).symm)
  have neA : a.teamA ≠ a.teamB := fun eq => different (Fin.ext ((ua.trans first).symm.trans ((congrArg Fin.val eq).trans (ub.trans second))))
  have neB : b.teamA ≠ b.teamB := fun eq => different (Fin.ext ((za.trans first).symm.trans ((congrArg Fin.val eq).trans (zb.trans second))))
  have selA : a.selected (H u).team = some (some .receiveA) := by
    change a.kind = 0 at tagA
    rw [selfA]; simp [Range.selected,Range.bank,decision,Decision.role,tagA,neA]
  have selB : b.selected (H z).team = some (some .receiveB) := by
    change b.kind = 0 at tagB
    rw [selfB]; simp [Range.selected,Range.bank,decision,Decision.role,tagB,neB.symm]
  have lw := Cube.SharedRows.Layout.shared_lastWrite_A uFields room _ hs ht selA (uw ▸ inside) (by decide)
  have rw' := Cube.SharedRows.Layout.shared_lastWrite_B zFields room _ hs ht selB (zw ▸ inside) (by decide)
  rw [← ct,← f.fullCount u] at lw
  rw [← ct,← f.fullCount z] at rw'
  let A := (f.bank u).bit (f.placed u) lw.row_lt selA lw.slot_lt.le
  let B := (f.bank z).bit (f.placed z) rw'.row_lt selB rw'.slot_lt.le
  let k := f.table.ordinal f.row i+j
  let v := Routing.relay L.three different k
  have lim : k < demand L.width u z := by
    let frame := G.transferFrame u L.header (f.bank u).initial.dst
    have span : ScheduledRange frame L.width a := by
      change ScheduledRange frame L.width ((H u).rows i)
      rw [f.ranges]
      exact f.widths.symm ▸ ScheduledRange.of_table (f.image u) f.allocated f.rowsFit (f.records u) frame f.teams
        (ct ▸ g.index_lt hs ht)
    have bound := span.demand neA
    have sa : (⟨a.teamA.val,span.first⟩ : Fin (R+1)) = u := Fin.ext (ua.trans first)
    have sb : (⟨a.teamB.val,span.second⟩ : Fin (R+1)) = z := Fin.ext (ub.trans second)
    change a.ordinal.val+a.width.val ≤ demand L.width ⟨a.teamA.val,_⟩ ⟨a.teamB.val,_⟩ at bound
    rw [sa,sb] at bound
    change a.ordinal.val = f.table.ordinal f.row i at uo
    change a.width.val = (f.row i).width at uw
    dsimp only [k]; rw [← uo]
    exact (Nat.add_lt_add_left (uw ▸ inside) _).trans_le bound
  let p : Hop L.three L.width u v := ⟨z,⟨k,by simp [v,pairBits,different,lim]⟩⟩
  let vv := Routing.relay L.three different (a.ordinal.val+j)
  have ordA : a.ordinal.val+j=k := congrArg (·+j) uo
  have rel : RelayWordAgrees (readings (f.relay vv).pub) (readings (f.relay vv).mem)
      u vv z ((a.ordinal.val+j)/(R+1-2)) := by
    dsimp only [vv]; rw [ordA]; exact f.checked u v p
  have wireEq := TransferBank.remote_shared different (H u) (H z) lw rw' A B (f.bank u).args rfl (f.bank z).args rfl
    (ub.trans second) (za.trans first) (uo.trans zo.symm) (ordA ▸ lim) (f.relay vv) rel
  have peek := A.read_source_hop f.word p
  have regs := sender_regs a (H u).team j (lw.slot_lt.trans a.width.isLt)
  have actual := (H u).readback lw
  change (H u).history.val.2.2 (g.view s t+j) = A.mem (endpointNat 10 (H u).pub (a.bitBank (H u).team j) A.mem) at actual
  have args : A.pub = (H u).pub := (f.bank u).args
  have own := A.schedule.frame.1
  have teams := A.schedule.frame.2.1
  change frameField (readings A.pub) (readings A.mem) 0 = u.val at own
  change frameField (readings A.pub) (readings A.mem) 1 = R+1 at teams
  have peerA : a.teamB.val = z.val := ub.trans second
  have addr : endpointNat 10 (H u).pub (a.bitBank (H u).team j) A.mem =
      routedAddress (readings A.pub) (readings A.mem) u v z (k/(R+1-2)) := by
    calc _ = endpointNat 10 A.pub (a.bitBank (H u).team j) A.mem :=
            congrArg (fun p => endpointNat 10 p (a.bitBank (H u).team j) A.mem) args.symm
         _ = _ := by simp only [endpointNat_eq,own,teams,regs.1,peerA,regs.2,ordA,endpointRelay_eq L.three different,v]
  rw [addr] at actual
  have value : (H u).history.val.2.2 (g.view s t+j) =
      Fin.ofNat (2^w) ((L.exteriorEquiv ext).hop u v p).toNat := by
    rw [actual]; apply Fin.ext
    exact peek.trans (Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow f.word.ne' (by decide : 1<2)))).symm
  exact ⟨p,rfl,rfl,value,wireEq.symm.trans value⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionForwardSend

/-! # Every genuine data comparison passes on the exterior assigned to the expansion term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

private theorem not_sender_of_shared (a : Range w) (team : Word w) (tag : a.kind = 0) :
    a.selected team ≠ some (some .sendData) := by
  simp (config := {decide := true}) only [Range.selected,decision,Decision.role,Range.bank,tag]
  split_ifs <;> simp_all

/-- In every reached sender comparison the literal/substituted input and the
routed physical word agree with the assigned record payload. Both read addresses
are protected by every earlier store, for arbitrary locally shared guesses. -/
theorem TransferBank.assigned_senders {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    {tab : TableLayout} {row : ℕ → TableRow} {before : Memory w} (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (fit : tab.RowsFit w row)
    (base : (A.pub 0).val = tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before)) (im : tab.Image row (readings before) (readings A.mem))
    (written : WrittenPlacement tab row before A.pub D pp lp owner origin stride (G.pinLayout u A.ibase A.hbase A.starbase))
    (_inputRoom : (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ≤ origin)
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u A.ibase A.hbase A.starbase) (guess u) A.mem)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    let rows := tableRange tab A.mem
    let team := directoryFrame A.pub A.mem 0
    SendersMatch rows A.pub A.mem ∧ ∀ k < (directoryFrame A.pub A.mem 13).val,
      (rows k).selected team = some (some .sendData) → ∀ j < (rows k).width.val, ∀ i < k,
        (rows i).protectsCell team ((rows k).source.val+j) ∧ (rows i).protectsCell team ((rows k).senderAddress A.pub A.mem j) := by
  let rows := tableRange tab A.mem
  let team := directoryFrame A.pub A.mem 0
  have count := image_count im al A.pub base fields
  obtain ⟨cols,sources⟩ := written.columns A.mem im
  have one (k : ℕ) (hk : k < (directoryFrame A.pub A.mem 13).val) (sel : (rows k).selected team = some (some .sendData))
      (j : ℕ) (hj : j < (rows k).width.val) :
      A.mem ((rows k).source.val+j) = A.mem ((rows k).senderAddress A.pub A.mem j) ∧
      ∀ i < k, (rows i).protectsCell team ((rows k).source.val+j) ∧ (rows i).protectsCell team ((rows k).senderAddress A.pub A.mem j) := by
    let idx : Fin tab.count := ⟨k,count ▸ hk⟩
    have data : k < (D.directory pp lp).length := by
      by_contra! earlier
      exact not_sender_of_shared _ _ (written.sharedTag A.mem im k earlier idx.isLt) sel
    let i : Fin (D.directory pp lp).length := ⟨k,data⟩
    let raw := (D.directory pp lp)[i.val]
    let a := rows k
    have hr : raw ∈ D.directory pp lp := List.getElem_mem i.isLt
    have src : a.source.val = raw.sourceBase (G.pinLayout u A.ibase A.hbase A.starbase) := sources.source i
    have ej : j < raw.width := (cols.width i) ▸ hj
    obtain ⟨hp,ho⟩ := D.populated_source_bounds pp lp hr written.positive ej
    have proc : D.processors = r := written.dimensions.1
    have lit : D.literal = G.program.length+t := written.dimensions.2
    have own : a.teamA.val = u.val := (congrArg Fin.val (a.sender_endpoints sel).1.symm).trans A.teamWord
    have fromTeam : raw.team = u.val := (sources.team i).symm.trans own
    have bits := G.read_dataBit guess u pin ext A.ibase A.hbase A.starbase A.mem A.physical sub raw fromTeam
      (proc ▸ hp) j (lit ▸ ho)
    let frame := G.transferFrame u L.header A.dst
    have span : ScheduledRange frame L.width a :=
      widths.symm ▸ ScheduledRange.of_table im al fit records frame teams idx.isLt
    obtain ⟨z,ne,p,peer,target,offset,addr,peek⟩ := A.sender_hop written.word a span sel hj
    obtain ⟨_,ha,hb,hw,hord⟩ := tableRange_fields im al records idx.isLt
    have first : (row idx).first = u.val := ha.symm.trans own
    have second : (row idx).second = z.val := hb.symm.trans peer
    have value := checks.hop_payload u _ p
    let pay := tab.recordPayload (N := R+1) row (G.assignedRows guess D pp lp shared)
    have off : p.2.val = tab.ordinal row idx+j := offset.trans (congrArg (·+j) hord)
    have rowVal := (congrArg (fun k => pay (min u p.1) (max u p.1) k) off).trans
      ((congrArg (fun peer => pay (min u peer) (max u peer) (tab.ordinal row idx+j)) target).trans
        (tab.recordPayload_eq row _ u z ne idx first second j (hw ▸ hj)))
    have assigned := value.trans rowVal
    rw [Wiring.assignedRows,dite_eq_left (show idx.val < (D.directory pp lp).length from data)] at assigned
    have matchWord : (A.mem (a.senderAddress A.pub A.mem j)).val = (G.dataBit guess raw j).toNat :=
      peek.trans (congrArg Bool.toNat assigned)
    constructor
    · change A.mem (a.source.val+j) = A.mem (a.senderAddress A.pub A.mem j)
      rw [src,bits]
      exact Fin.ext ((Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow written.word.ne' (by decide : 1<2)))).trans matchWord.symm)
    · have sourceLow := D.source_below pp lp hr written.positive ej _ written.dimensions.1 written.dimensions.2 (tab.readExtent _)
          (tab.readExtent_bounds _).2.1 (tab.readExtent_bounds _).2.2
      intro k' hk'
      exact ⟨written.protects A.mem im k' (hk'.trans idx.isLt) team _ (src ▸ sourceLow),
        written.protects A.mem im k' (hk'.trans idx.isLt) team _ (addr.trans_le (by rw [Pins.ProcessorFields.header_length]; exact (tab.readExtent_bounds _).2.1))⟩
  exact ⟨fun k hk sel j hj => (one k hk sel j hj).1,fun k hk sel j hj => (one k hk sel j hj).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec

/-! # Physical and logical cell arguments for the finite-field evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA TypedBatch CellDispatch CompactMachine CellMacro.Generator CellSparse

/-- The library has a fixed decoder for its argument representation. For
sparse inputs, the per-cell fields describe the real bytes and the logical
values in the proof of that fixed decoder's execution. -/
inductive Codec where
  /-- Input bytes are exactly the supplied logical values. -/
  | dense
  /-- The logical values are restored from true intervals and the raw report suffix. -/
  | sparse (fields : ℕ → SparseExterior.Field)

/-- The decoder is fixed for each physical input format. -/
noncomputable def Codec.driver : Codec → Fragment IO
  | .dense => cellDriver
  | .sparse _ => SparseExterior.driver

/-- Original directory with the exterior bytes actually present in the fetched argument. -/
def Codec.physical : Codec → (ℕ → CellInput) → ℕ → CellInput
  | .dense, cells => cells
  | .sparse fields, cells => fun i => {cells i with external := (fields i).bytes}

/-- The private clock and the identification of the logical assignment on a real owned row. -/
def Codec.Valid (codec : Codec) (w n : ℕ) (c : CellInput) (i : ℕ) : Prop :=
  c.directory.ProfileWidths ∧ match codec with
  | .dense => cellClock w c ≤ n^25
  | .sparse fields => SparseExterior.clock w c.directory c.privateWires (fields i) ≤ n^25 ∧ (fields i).values=c.external

/-- Executed bytecode, using the field restored by the chosen native decoder. -/
private noncomputable def Codec.ops : Codec → CellInput → ℕ → List CellMacro.Op
  | .dense, c, _ => c.stmt.expand []
  | .sparse fields, c, i => (withExternal (fields i).values (c.directory.program c.privateWires)).expand []

private theorem Codec.packed {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} (codec : Codec) (cells : ℕ → CellInput) (hw : 0 < w)
    (placed : PlacedRows pub m tasks count n (codec.physical cells)) (alloc : Allocated w table count tasks)
    (room : ∀ i < count, (tasks i).cell.Room w) (ctrl : ControlLayout pub m tasks count)
    (valid : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      codec.Valid w n (cells i) i) :
    PackedRows (Frame.ofMemory pub m) (written m tasks count) codec.driver n
      (fun i => Packet.input (cells i).directory (cells i).privateWires ((codec.physical cells i).external))
      (fun i => codec.ops (cells i) i) := by
  cases codec with
  | dense => exact concretePackedRows hw placed alloc room ctrl valid
  | sparse fields =>
    exact SparseExterior.packedRows (fun i => (cells i).directory) (fun i => (cells i).privateWires) fields
      hw placed alloc room ctrl (fun i hi own => ⟨(valid i hi own).1,(valid i hi own).2.1⟩)

private theorem Codec.logical {w n : ℕ} (codec : Codec) (c : CellInput) (i : ℕ) (valid : codec.Valid w n c i) :
    CellMacro.value (codec.ops c i) ⟨true,false⟩ [] = c.weight := by
  cases codec with
  | dense => exact value_external_directory ..
  | sparse fields =>
    change CellMacro.value ((withExternal (fields i).values (c.directory.program c.privateWires)).expand []) _ [] = _
    rw [valid.2.2]
    exact value_external_directory ..

/-- True paths and clock of the finite team's physical packet preparation and
signed private calls, with values taken on the restored logical exterior. -/
theorem Codec.team_value (codec : Codec) {w table count n : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (tasks : ℕ → Task) (cells : ℕ → CellInput) (routines : TeamOpcode.Macros w 8)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count)
    (space : table+7*count ≤ 2^w) (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) (placed : PlacedRows pub m tasks count n (codec.physical cells))
    (directory : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (privateData : ∀ i < (Frame.ofMemory pub m).count,
      (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      codec.Valid w n (cells i) i) :
    let mac := install codec.driver n routines
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∃ pre t, Runs pub mac entry s m pre t mt ∧
      traceCost pre ≤ loadDirectory.slots+TypedBatch.setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      let paths := CompactBatch.preparedHistories pre f pub mt (choices codec.driver n)
      (∀ bits es, TeamRAM.execute (runCells.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ paths ∧ es.map TeamRAM.Event.choices = bits) ∧
      (∀ es ∈ paths, TeamContraction.Within (traceCost pre + (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length)) (TeamScales.width n (1/2)) (n^25) es) ∧
      ∑ es ∈ paths, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  intro mac f mt
  obtain ⟨pre,t,prep,cost,_⟩ := entry_run pub mac s m tasks frame width base len space layout source room
  obtain ⟨ff,owners⟩ := control.survives
  change Frame.ofMemory pub mt=f at ff
  change ∀ i < f.count, mt (f.address i)=m (f.address i) at owners
  have hw : 0<w := by cases w with
    | zero => simp at frame
    | succ => omega
  have packed := codec.packed cells hw placed layout (fun i hi => (room i hi).2) control privateData
  refine ⟨pre,t,prep,cost,?_,prepared_within codec.driver routines placed layout (fun i hi => (room i hi).2) control prep,?_⟩
  · intro bits es
    have endRoom : (Frame.ofMemory pub mt).base + 3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ directory
    rw [←ff]
    exact CompactBatch.mem_prepared_iff_of (by decide : entry.deterministic=true)
      (by decide : entry.withoutAccept=true) prep (mem_choices codec.driver n routines) (by omega) endRoom
  · rw [CompactBatch.sum_prepared_of (by decide : entry.unsigned=true) prep,CompactMachine.sum_directory pub _ n packed]
    have same : f.ownedRows mt 0 f.count = f.ownedRows m 0 f.count := by
      apply List.filter_congr
      intro i hi
      rw [owners i (by simpa using hi)]
    rw [same]
    congr 1
    apply List.map_congr_left
    intro i hi
    have mem := List.mem_filter.mp hi
    exact codec.logical (cells i) i (privateData i (by simpa using mem.1) (of_decide_eq_true mem.2))

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI

end
