module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0344
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0334
public import OAI.Computability.BorderVNP.PlaneProof.S0340
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0305
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0321

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAFiniteScalarPrepared

/-! # Finite-field suffix execution in the actual validator output memory

Only live header words, the preceding signed tasks' original source data and
the ordinary arena layout are needed. The second call at each cell uses at most
the first call's word budget and adds linear work in the actual reported bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM TypedTaskBuilder FiniteScalarRounds FiniteScalarLibrary

/-- The second burst is at most the first cell-validator burst, even on an empty tail. -/
theorem Row.burst_le {w : ℕ} (r : Row) (hw : 0 < w) (bank : r.task.cell.external=r.supplied++r.claims) :
    (r.words w).length ≤ (r.task.cell.burst w).length := by
  have len (xs : List Bool) : (CompactFrame.pack w xs).length = (2*xs.length)/w+1 := by
    rw [CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
  rw [Row.words,CellPacket.Task.burst,len,len]
  apply Nat.succ_le_succ
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  simp [CellPacket.Task.payload,CellPacket.envelope,bank]
  omega

/-- The per-team charge of the suffix consists of fixed overhead per local cell and
one linear scan of the true checked bits. -/
theorem charge_le {w : ℕ} (rows : ℕ → Row) (count : ℕ) (hw : 0 < w) :
    setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ≤
      setup.slots+1+(locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*count +
        (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range count, (rows j).claims.length) := by
  let C := locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6
  let D := CompactWrite.step.slots+3
  have bound (j : ℕ) : (rows j).cost w+1 ≤ C+D*(rows j).claims.length := by
    have q : ((rows j).words w).length ≤ 2*(rows j).claims.length+1 := by
      rw [Row.words,CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
      exact Nat.succ_le_succ (Nat.div_le_self ..)
    dsimp [Row.cost,C,D]
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have all := Finset.sum_le_sum (s:=Finset.range count) (fun j _ => bound j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum] at all
  change _ ≤ setup.slots+1+C*count+D*(∑ j ∈ Finset.range count, (rows j).claims.length)
  rw [Nat.mul_comm C count]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  omega

/-- A physically prepared finite team executes the scalar correction on the exact
reported words that survived the signed validators. Its accepting path is unique,
its field returns are the original multipliers, and all actual resources fit the
signed argument cap plus the stated linear suffix cost. -/
theorem prepared_field {Q : Type} {w m fuel n : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (pub : Arg → Word w) (s : Bank w) (original : Memory w) (l : Layout) (publicMem : ℕ → ℕ)
    (rows : ℕ → Row) (d : ℕ → ℕ) (claim : (i : ℕ) → Index F → Fin (d i) → Bool)
    (hp : (pub 0).val=l.frame) (fields : l.Fields (readings original))
    (width : (original (l.frame+30)).val=w) (len : (original (l.frame+90)).val=l.before publicMem l.cells)
    (room : l.Room publicMem w) (ar : l.Arenas publicMem w (fun j => (rows j).task))
    (headerRange : l.SourceRange l.control 8) (tailRange : l.SourceRange l.tails l.cells)
    (ids : ∀ i < l.before publicMem l.cells, (rows i).cell=globalCell l publicMem i)
    (stored : ∀ i < l.before publicMem l.cells, (rows i).task.Stored original l.tasks i)
    (data : ∀ i < l.before publicMem l.cells, (rows i).task.cell.Stored original)
    (bank : ∀ i < l.before publicMem l.cells, (rows i).task.cell.external=(rows i).supplied++(rows i).claims)
    (tail : ∀ i < l.before publicMem l.cells, (original (l.tails+(rows i).cell)).val=(rows i).claims.length)
    (streamAt : ∀ i < l.before publicMem l.cells, (rows i).claims=stream F (claim i))
    (clock : ∀ i < l.before publicMem l.cells, 2*d i*Fintype.card F < fuel)
    (cap : ∀ i < l.before publicMem l.cells, ((rows i).task.cell.burst w).length ≤ TeamScales.width n (1/2)) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    let count := l.before publicMem l.cells
    let after := TypedBatch.written original (fun j => (rows j).task) count
    ∃ es t, Runs pub mac code s after es t (written after rows count) ∧
      TeamContraction.Within (setup.slots+1+(locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*count +
        (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range count, (rows j).claims.length)) (TeamScales.width n (1/2)) (n^25) es ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (bursts es).map (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel) =
        (List.range count).map (fun j => some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (claim j i)))) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ gs v mu, Runs pub mac code s after gs v mu → gs=es ∧ v=t ∧ mu=written after rows count := by
  intro mac count after
  have keep (a : ℕ) (below : a < l.scratch) (apart : a < l.calls ∨ l.calls+3*l.cells ≤ a) :
      after a = original a :=
    TypedBatch.preserve original _ (i:=0) (Nat.zero_le _) a (fun j _ hj => TypedTaskBuilder.below l publicMem ar hj below apart)
  have frame (k : ℕ) (hk : k < 112) : after ((pub 0).val+k)=original (l.frame+k) := by
    rw [hp]
    apply keep
    · have := room.outputs.1; have := ar.calls; omega
    · left; have := room.outputs.1; omega
  have control : (after ((pub 0).val+92)).val=l.control := (congrArg Fin.val (frame 92 (by decide))).trans fields.outer.2.2.2.2.2.2.2
  have tailWord : (after ((after ((pub 0).val+92)).val+7)).val=l.tails := by
    rw [control,keep _ (by have := headerRange.end_le; omega) (by rcases headerRange.calls with h|h <;> omega)]
    exact fields.header.2.2.2.2.2.2.2
  have liveRows := live l publicMem rows room ar tailRange ids stored data bank tail
  have fits : (pub 0).val+92 < 2^w := by rw [hp]; have := room.frame; omega
  have hw : 0 < w := by cases w with
    | zero => simp at fits
    | succ w => exact Nat.zero_lt_succ w
  obtain ⟨es,t,run,cost,events,vals,clean,unique⟩ := field_run F lib old pub s after rows d claim fits
    ((congrArg Fin.val (frame 30 (by decide))).trans width)
    ((congrArg Fin.val (frame 89 (by decide))).trans fields.outer.2.2.2.2.2.2.1)
    ((congrArg Fin.val (frame 90 (by decide))).trans len)
    ((congrArg Fin.val (frame 14 (by decide))).trans fields.outer.2.2.1)
    (by rw [control]; have := room.control; omega) tailWord
    (by have := room.tasks; have := l.before_le publicMem l.cells; omega)
    (fun i hi => (liveRows i hi).1) (fun i hi => (liveRows i hi).2) streamAt clock
  refine ⟨es,t,run,⟨cost.trans (charge_le rows count hw),?_,?_⟩,events,vals,clean,unique⟩
  · intro e he
    by_cases b : isBurst e
    · have mem : e ∈ bursts es := List.mem_filter.mpr ⟨he,b⟩
      rw [events] at mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      have h := List.mem_range.mp hi
      exact ((rows i).burst_le hw (bank i h)).trans (cap i h)
    · cases ha : e.action with
      | ordinary a => simp [TeamTranscript.Action.extra]
      | burst a q => simp [isBurst,ha] at b
  · intro e he
    rw [(clean _ he).1]
    exact Nat.zero_le _

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryStoredFits

/-! # Arithmetic width of the positional frozen-row decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0333 (portAt routeAt)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0163 (portWords routeWords)

variable {I : Type*} {w : ℕ}

private theorem nodes_pos (e : WidthExpr I) : 0<e.nodes := by cases e <;> simp [WidthExpr.nodes]

private theorem leaf_fits (e : WidthExpr I) (x : I → ℕ) (leaf : e.nodes=1) :
    e.Fits w x ↔ e.eval x < 2^w := by
  cases e with
  | const | field => rfl
  | binary op l r =>
    have := nodes_pos l
    simp only [WidthExpr.nodes] at leaf
    omega

private theorem shape_bounded (s : Shape) (f : ℕ → WidthExpr I) (x : I → ℕ)
    (operands : ∀ i, (f i).eval x < 2^w) (three : 3<2^w)
    (arities : ∀ h r, s=.profile h r → h<2^w ∧ r<2^w) :
    ∀ e ∈ (s.code f).words, e.eval x < 2^w := by
  have h₀ : 0 < 2^w := by omega
  have h₁ : 1 < 2^w := by omega
  have h₂ : 2 < 2^w := by omega
  cases s with
  | zero | equal | box =>
    simp [Shape.code,RecordCode.words,portAt,portWords,WidthExpr.eval,operands,h₁,h₂]
  | profile h r =>
    obtain ⟨hh,hr⟩ := arities h r rfl
    simp [Shape.code,RecordCode.words,portAt,portWords,routeAt,routeWords,WidthExpr.eval,three,operands,hh]
    intro e he
    rcases he with ⟨j,rfl⟩ | rfl | ⟨j,hj⟩
    · exact operands _
    · exact hr
    · rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact operands _

private theorem decoded_arities (ts : List Kind) (h r : ℕ) (eqn : decodeShape ts = .profile h r) :
    h ≤ ts.length ∧ r ≤ ts.length := by
  unfold decodeShape at eqn
  split at eqn
  · cases eqn
  · split at eqn
    · cases eqn
      have := List.count_le_length (a := Kind.bitAddress) (l := ts)
      omega
    · split at eqn <;> cases eqn

/-- Decoding any tag stream reads bounded input fields and bounded constructor
constants. The fallback for malformed tags has the same width bound. -/
theorem fromTags_bounded (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ)
    (inputs : ∀ j, x (pin j) < 2^w) (three : 3<2^w) (len : ts.length < 2^w) :
    ∀ e ∈ (fromTags ts pin).words, e.eval x < 2^w := by
  apply shape_bounded
  · intro i
    unfold fieldOf
    split
    · exact inputs _
    · exact Nat.two_pow_pos _
  · exact three
  · intro h r eqn
    obtain ⟨hh,hr⟩ := decoded_arities ts h r eqn
    exact ⟨hh.trans_lt len,hr.trans_lt len⟩

/-- An unplaced row consists of leaves, so its bounded evaluated words fit at
every intermediate arithmetic node. -/
theorem fromTags_word_fits (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ)
    (inputs : ∀ j, x (pin j) < 2^w) (three : 3<2^w) (len : ts.length < 2^w) :
    ∀ e ∈ (fromTags ts pin).words, e.Fits w x := fun e he =>
  (leaf_fits e x (fromTags_nodes ts pin e he)).mpr (fromTags_bounded ts pin x inputs three len e he)

/-- Each relocated word is a leaf or one addition of two nonnegative leaves.
A bound on its actual serialized value therefore bounds all of its intermediates. -/
theorem placed_word_fits (ts : List Kind) (pin : Fin ts.length → I) (off box : I) (x : I → ℕ)
    (e : WidthExpr I) (he : e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words)
    (output : e.eval x < 2^w) : e.Fits w x := by
  rw [RecordCode.placed_words] at he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have hv : v ∈ (fromTags ts pin).words := by rw [←markedCode_words]; exact List.mem_map_of_mem hm
  have leaf := leaf_fits (w := w) v x (fromTags_nodes ts pin v hv)
  cases k <;> simp only [moved,WidthExpr.eval,WidthExpr.Fits,Op.apply,leaf] at output ⊢ <;> omega

/-- Zero offsets leave every evaluated scalar at its unplaced value. Inactive
slots thus need only the original raw word and immutable schema widths. -/
theorem placed_zero_fits (ts : List Kind) (pin : Fin ts.length → I) (off box : I) (x : I → ℕ)
    (hz : x off=0) (hb : x box=0) (inputs : ∀ j, x (pin j)<2^w) (three : 3<2^w) (len : ts.length<2^w) :
    ∀ e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words, e.Fits w x := by
  intro e he
  apply placed_word_fits _ _ _ _ _ e he
  rw [RecordCode.placed_words] at he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have hv : v ∈ (fromTags ts pin).words := by rw [←markedCode_words]; exact List.mem_map_of_mem hm
  cases k <;> simpa only [moved,WidthExpr.eval,Op.apply,hz,hb,Nat.zero_add] using
    fromTags_bounded ts pin x inputs three len v hv

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryReservedPaths

/-! # Actual pin-to-geometry entry at a fixed circuit reservation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork RoutingISA.Evaluator

variable {reserve o b w : ℕ}

/-- Every actual substituted pin return runs the explicitly supplied geometry
table on the copied public broadcast. -/
theorem pin_geometry_table_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0) = true
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ∃ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub mac bank m,
    (∀ g, (pins g).val.2.2 = Pins.preparedMemory L (Pins.extendGuess g) m L.count) ∧ ∀ g,
      let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinSetup.slots + 17*L.count+1 ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (nativeTableWords t word) es after result) := by
  intro ok alloc ci cf ch width loops
  obtain ⟨dims,lit,stride⟩ := packet_dimensions post.frame
  have ff := alloc.broadcast
  have fs := ff.frame
  have fe := ff.out
  have fn := ff.input
  have nt := ff.three
  have hp := ff.procs
  have hstr : L.stride < 2^w := by rw [stride]; have := Nat.le_mul_of_pos_left f.stride hp; omega
  have ht : 0 < L.teams := by
    have he := post.frame.pins.teams.symm.trans post.frame.broadcast.2.1; omega
  have hc : L.count < 2^w := by
    change L.processors*L.literal < 2^w
    have lb : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
    rw [dims,lit]; exact (Nat.mul_le_mul_left _ lb).trans_lt (by omega)
  obtain ⟨pins,eff⟩ := Pins.preparePins_exact L pub mac m bank post.frame.pins (by change (pub 0).val+24 < _; omega)
    ht hstr hc width loops
  refine ⟨pins,fun g => (eff g).2.2.2.2,fun g => ?_⟩
  have h := eff g
  have copied := post.prepared (Pins.extendGuess g) ci cf ch
  rw [← h.2.2.2.2] at copied
  have run := checked_profile_table_runs t P f A rp pub mac (pins g).val.2.1 (pins g).val.2.2
    word declarations tally extra claims copied D head free team boot bootBits strings fresh off ell old alloc
  exact ⟨h.1,h.2.1,run⟩

/-- Read the explicitly supplied table through the complete native pin and
geometry path, with its actual private choices and lower-memory image. -/
theorem profile_paths_table {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks t.size reserve o b w)
      (Allocation.dest fresh reserve t.size o b) (nativeTableWords t word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro ok alloc ci cf ch width loops
  obtain ⟨pins,pinMem,run₀⟩ := pin_geometry_table_runs t P f A rp pub mac bank m word declarations tally extra
    claims post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops
  obtain ⟨accept,paths⟩ := pinGeometry_paths pins ok fresh (Allocation.dest fresh reserve t.size o b)
    (pinSetup.slots+17*L.count+1) (GeometryAdviceRate.ticks t.size reserve o b w)
    (nativeTableWords t word) run₀
  refine ⟨accept,fun valid => ?_,fun z g zg => ?_⟩
  · obtain ⟨E,hE⟩ := paths valid
    exact ⟨E,fun g => ⟨(hE g).1,(hE g).2.1,(hE g).2.2.1,(hE g).2.2.2.1⟩⟩
  · obtain ⟨E,hE⟩ := paths (accept.mp ⟨z⟩)
    obtain ⟨b,rfl⟩ := E.surjective z
    obtain rfl : b = g := List.ofFn_injective ((hE b).1.symm.trans zg)
    exact fun i hi => ((hE b).2.2.2.2 i hi).trans (congrFun (pinMem b) i)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- The fixed gate ceiling determines the physical word bases even when the
packet circuit contains those absolute addresses. Acceptance, original rows,
sign, choices and untouched memory follow through the real pin and geometry
entry point on exactly the original branch. -/
theorem profile_paths_reserved {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (ceiling : ℕ) (gateRoom : (geometryTable history order fit emit x).size ≤ ceiling)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := reservedGeometryTable history order fit emit x ceiling
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks ceiling reserve o b w)
      (Allocation.dest fresh reserve ceiling o b) (emittedWords history order fit emit x word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro t ok alloc ci cf ch width loops
  have size : t.size=ceiling := (geometryTable history order fit emit x).reserve_size ceiling gateRoom
  obtain ⟨guard,words⟩ := reserved_semantics history order fit emit x ceiling word
  change (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ ok) at guard
  change nativeTableWords t word=emittedWords history order fit emit x word at words
  simpa only [size,guard,words] using profile_paths_table t P f A rp pub mac bank m word declarations tally extra claims
    post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleBankConfig

/-! # Header configuration from the actual fixed-stride cell-bank allocator

The public circuit knows the fixed physical stride before the team chooses its
group coordinate. The later native allocation writes these same base pointers to
RAM. Only each bundle's two placement words need to survive the intervening stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Diagonal.ExternalSew
open VPVNP.VerifierNetwork ParseBatchSort PackedHistogram CellPacketGeometry
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} [Fintype σ] {w : ℕ}

private noncomputable def configPin (banks : CellBanks.Layout) (gap : ℕ) : Config banks.cells w → Expr Unit
  | .inl (c,j) => fixed (Fin.ofNat (2^w) (banks.bank c.val+gap)) j
  | .inr _ => .input ()

/-- Public fixed-stride receive-base and reserved-gap words plus the actual validity gate. -/
noncomputable def bankConfig (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) :
    Frame σ (Config banks.cells w) := valid.step (configPin banks gap)

/-- All the hardwired configuration words have the pointers later installed by the native loop. -/
theorem bankConfig_value (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) (x : σ → Bool)
    (mid : ℕ → ℕ) (c : Fin banks.cells) (room : banks.bank c.val+gap < 2^w) :
    value (fun j => (bankConfig (w:=w) banks gap valid).eval x (.inl (c,j))) =
      banks.written mid banks.cells (banks.dest+2*c.val+1)+gap := by
  rw [(banks.written_at mid c.isLt).2]
  simp only [bankConfig,Frame.step_eval,configPin]
  exact (fixed_value (valid.eval x) (Fin.ofNat (2^w) (banks.bank c.val+gap))).trans (Nat.mod_eq_of_lt room)

/-- Bank allocation never changes the source profile validity bit. -/
theorem bankConfig_valid (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) (x : σ → Bool) :
    (bankConfig (w:=w) banks gap valid).eval x (.inr ()) = valid.eval x () := by
  simp [bankConfig,configPin,StatementCircuit.Expr.eval]

/-- One constant gate per configured pointer bit and one validity wire. -/
theorem bankConfig_size (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) :
    (bankConfig (w:=w) banks gap valid).size ≤ valid.size+banks.cells*w+1 := by
  have h (p : Config banks.cells w) : (configPin banks gap p).size ≤ 1 := by cases p <;> rfl
  simpa only [bankConfig,Config,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    mul_one,Nat.add_assoc] using Frame.step_size_le valid (configPin banks gap) 1 h

variable {D s m n d k J A b : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {N M : Network D P bits} (retain : Retains N M) (banks : CellBanks.Layout)
variable (cell : M.Site → Fin banks.cells) (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s)
variable (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (F : Fields s m n banks.cells d k w σ) {x : σ → Bool}
variable (net : Represents M cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w)

include net code fit

/-- Identify the headers with the completed native allocator's physical memory in
the actual stage order. The shared circuit is independent of these later RAM images. -/
theorem SectionSpec.of_cellBanks (head origin desc gap : ℕ)
    (original : Fin J → N.Site) (live : Fin A → P) (valid : Frame σ Unit) (shape : Fin J → Shape)
    (before placed mid mem : ℕ → ℕ) (dest : ℕ) (rect : banks.cells+6*J+banks.cells ≤ 2^b)
    (keysFit : banks.cells < 2^k) (positionsFit : 2^b ≤ 2^w)
    (baseRoom : ∀ c : Fin banks.cells, banks.bank c.val+gap < 2^w)
    (width : desc < 2^w) (scanRoom : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w) :
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := RoutingOutputs.privateLayout head origin m banks.cells J desc gap
    let after := banks.written mid banks.cells
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after banks.dest original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    RoutingOutputs.Image F old (portID ∘ live) x origin before → l.Image before J placed → l.Fits w before →
    (∀ i : Fin J, mid (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧ mid (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1)) →
    (l.raw+2*J ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw) →
    (∀ i, (hs i).siteSlot < 2^w) →
    (∀ i : Fin (2^b+2^b), mem (dest+i.val) =
      value (fun j => (geometry (source banks.cells b up)).eval x (.inl (i,j)))) →
    SectionSpec rect (cell ∘ host) hs mem dest := by
  intro host old l after hs up geom run layoutFit keep apart room result
  have preserves (i : Fin J) : after (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      after (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1) := by
    have hi := i.isLt
    exact ⟨(banks.written_outside mid banks.cells _ (by omega)).trans (keep i).1,
      (banks.written_outside mid banks.cells _ (by omega)).trans (keep i).2⟩
  exact SectionSpec.of_geometryHeaders F retain cell aux siteID edgeID portID net code fit head origin banks.dest
    desc gap original live (bankConfig banks gap valid) shape before placed after mem dest rect keysFit positionsFit
    (fun c => bankConfig_value banks gap valid x mid c (baseRoom c)) width scanRoom copies stride geom run layoutFit
    preserves room result

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTilePhysicalSemantic

/-! # Actual old and new singleton-site columns of the sewn tile candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0335 (tile_room)
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {γ σ τ : Type*} [Fintype γ] [Fintype σ] [Fintype τ] {s C C' d d' k k' W : ℕ}
    (F : Fields s old (groups*V) C d k W σ)
    (B : Fields s (old+4*(R+1)*V) ((R+1)*V) C' d' k' W τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d ≤ W) (zero : γ) (x : γ → Bool)
    (oldName : N.Site ↪ Fin s) (newName : N.Site ↪ Fin s)
local notation "z" => (physicalBase F B oldPin newPin).eval x
local notation "fields" => physicalFields (m := old+4*(R+1)*V) (n := (R+1)*V) F oldPin hd zero
local notation "siteCode" => fun v => (F.sites (oldName v)).val

/-- Both singleton-cell scans and the old port pointer implement all columns used by the scalar fragment proof. -/
theorem TileColumns.of_physical (hz : x zero = false)
    (rowMajor : ∀ p, oldPort p = finProdFinEquiv p)
    (before : Views.EndpointData N F oldName oldEdge oldPort (x ∘ oldPin))
    (after : Views.EndpointData out B newName edge port (x ∘ newPin))
    (oldRoom : ∀ v, incoming N v < 2^W) (newRoom : ∀ v, incoming out v < 2^W) :
    TileColumns G hV count N h hg small oldEdge oldPort fields z siteCode := by
  constructor
  · intro p
    rw [physical_owner F B oldPin newPin hd zero x hz,← rowMajor p]
    exact before.attach p
  · intro v a
    rw [physical_oldStart F B oldPin newPin hd zero x,← rowMajor a.val]
    exact Views.attached_value N F oldName oldEdge oldPort before oldRoom v a
  · intro v a
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.attached_value out B newName edge port after newRoom v a
  · intro c
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.source_from_endpoints out B newName edge port after newRoom (.inr c)
  · intro c
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.dest_from_endpoints out B newName edge port after newRoom (.inr c)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTileOwners

/-! # Each enabled retained-port fragment belongs to a real old site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
include hV in
private theorem tile_room : r*(2*w₀+R*link) ≤ V*g := gridRoom G hV
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

variable [Fintype σ]
local notation "y" => (frame f (slot count old hg small room)).eval x

/-- Decode the copy, tile and six-slot address of each active old port operand. Its
assigned site is the attachment of that original tile, including linked and clamped lanes. -/
theorem tile_owners (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (oldFit : ∀ v, incoming N v < 2^W) (newFit : ∀ v, incoming out v < 2^W) :
    ∀ p ∈ Fragment.list y, ∃ v, p.site = owner v := by
  intro p hp
  obtain ⟨j,live,rfl⟩ := Fragment.exists_slot_of_mem hp
  obtain ⟨⟨team,tile,j⟩,rfl⟩ := (ordinal R V).surjective j
  obtain ⟨⟨group,i⟩,rfl⟩ := (tm).symm.surjective team
  let v := N.attach (group,tile)
  let a : Attached N v := ⟨(group,tile),rfl⟩
  let key := ordinal R V ((tm).symm (group,i),tile,j)
  let runs := TileRuns.runs (r:=r) (w:=w₀) ((tm).symm (group,i)) tile.val hg small
  let operand := item count ((tm).symm (group,i)) tile old hg small room
  let read (a : Fin (R+1) × Fin V × Fin 6) :=
    ((TileRuns.runs (r:=r) (w:=w₀) a.1 a.2.1.val hg small)[a.2.2.val]?).map (item count a.1 a.2.1 old hg small room)
  have sl : slot count old hg small room key = runs[j.val]?.map operand :=
    congrArg read ((ordinal R V).symm_apply_apply ((tm).symm (group,i),tile,j))
  have enabled := (active_iff f (slot count old hg small room) x key).mp live
  obtain ⟨row,hit,positive⟩ := enabled
  rw [sl] at hit
  cases get : runs[j.val]? with
  | none => simp [get] at hit
  | some q =>
    have eq : operand q = row := by simpa [get] using hit
    subst row
    change 0 < q.width at positive
    have fit := tileItem_fits G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive (oldFit v) (newFit v)
    have read := (parse_eq f (slot count old hg small room) x (by rw [sl,get]; rfl) fit).trans
      (tileItem_parsed G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive)
    exact ⟨v,congrArg Fragment.Parsed.site read⟩

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnWireOwners

/-! # Every live retained-cable fragment has a genuine terminal site owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C k w : ℕ} {A P : Type} {bits : A → ℕ} (L : Network D A bits)
variable (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m)
variable {σ : Type} [Fintype σ] (F : Fields s m n C w k w σ) (p : Params) (name : ℕ → ℕ → ℕ)
variable (present : Fin m → σ) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
variable {physical : PublicPort p.R p.processors p.literal p.link ≃ P} (hosts : BlockHosts (FineView.layout L lane) physical p.g)
variable (x : σ ⊕ Bool → Bool)
variable (post : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name)
    siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding x)

include post in
/-- The already represented sewn geometry identifies the site of every active old-wire
fragment. Unused rectangular slots cannot emit a fragment, since their width is zero. -/
theorem owners_of_sewn (a : Fragment.Parsed)
    (member : a ∈ Fragment.list ((sewnFrame F p name present).eval x)) :
    ∃ v, a.site = (F.sites (siteID v)).val := by
  let B := FieldExport.fields F p name
  let y := (sewnFrame F p name present).eval x
  change a ∈ (List.finRange (2*m)).filterMap (fun i => if Fragment.active y i then some (Fragment.parse y i) else none) at member
  obtain ⟨i,_,hm⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨row,side⟩,rfl⟩ := ordinal.surjective i
  split at hm
  next enabled =>
    obtain rfl := Option.some.inj hm
    have live := (frame_active F B Sum.inl present (retainedRow m p.slots) x row side).mp enabled
    have occupied : row ∈ Set.range edgeID := by
      by_contra h
      have empty : retainedRow m p.slots row ∉ Set.range (mergedEdges p hp edgeID) := by
        rintro ⟨e,eq⟩
        cases e with
        | inl e => exact h ⟨e,Sum.inl.inj (finSumFinEquiv.injective eq)⟩
        | inr c =>
          have impossible : (Sum.inr (p.ordinal hp c) : Fin m ⊕ Fin p.slots) = .inl row := finSumFinEquiv.injective eq
          cases impossible
      have width := post.edgeHole _ empty
      simp only [fields,retainedRow,Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_def] at width
      exact (Nat.ne_of_gt live.2.1) width
    obtain ⟨e,rfl⟩ := occupied
    have actual := frame_parse F B Sum.inl present (retainedRow m p.slots) x (edgeID e) side
    change ∃ v, (Fragment.parse y _).site = (F.sites (siteID v)).val
    have label : (Fragment.parse y (ordinal (edgeID e,side))).site = value (x ∘ Sum.inl ∘ F.ptr (Layer.edgeEnd (edgeID e) side)) :=
      congrArg Fragment.Parsed.site actual
    rw [label]
    cases side with
    | false =>
      refine ⟨L.dst e,?_⟩
      have ptr := post.dst (.inl e)
      change value (x ∘ B.ptr (.inl (.inr (finSumFinEquiv (Sum.inl (edgeID e) : Fin m ⊕ Fin p.slots))))) =
        (F.sites (siteID (L.dst e))).val at ptr
      simpa only [Layer.edgeEnd, Bool.false_eq_true, ite_false, B, fields, Equiv.symm_apply_apply,
        Sum.elim_inl,Function.comp_def] using ptr
    | true =>
      refine ⟨L.src e,?_⟩
      have ptr := post.src (.inl e)
      change value (x ∘ B.ptr (.inl (.inl (finSumFinEquiv (Sum.inl (edgeID e) : Fin m ⊕ Fin p.slots))))) =
        (F.sites (siteID (L.src e))).val at ptr
      simpa only [Layer.edgeEnd, ite_true, B, fields, Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_def] using ptr
  next => cases hm

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnRecordSection

/-! # The exterior sewing records at each physical site

A site-keyed scan of the immutable output visits exactly the enabled opcode of
each interval. Appending this section to the predecessor tape produces the
full directory of the retained, sewn private site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse
open scoped Classical

variable {n w : ℕ} {V : Type*}

/-- Stable interval list at one sparse physical site number. -/
def runsAt (xs : List Fragment.Parsed) (key : ℕ) :=
  xs.filterMap fun p => if p.site=key then some p.run else none

private def decode {n w : ℕ} (x : Input n w → Bool) (i : Fin n) :=
  if Fragment.active (x ∘ Sum.inl) i then some (Fragment.parse (x ∘ Sum.inl) i) else none

private theorem mem_run (x : Input n w → Bool) (key : ℕ) (i : Fin n)
    (live : Fragment.active (x ∘ Sum.inl) i = true) (same : (Fragment.parse (x ∘ Sum.inl) i).site = key) :
    (Fragment.parse (x ∘ Sum.inl) i).run ∈ runsAt (Fragment.list (x ∘ Sum.inl)) key := by
  refine List.mem_filterMap.mpr ⟨Fragment.parse (x ∘ Sum.inl) i,List.mem_filterMap.mpr ⟨i,List.mem_finRange _,?_⟩,?_⟩
  · simp [live]
  · simp [same]

private theorem atKey (x : Input n w → Bool) (key : ℕ) (s : Site)
    (correct : ∀ i, Fragment.active (x ∘ Sum.inl) i = true → (Fragment.parse (x ∘ Sum.inl) i).site=key →
      (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) = marked ((Fragment.parse (x ∘ Sum.inl) i).run.record s)) :
    (schema n w).atSite ((frame n w).eval x) key =
      (runsAt (Fragment.list (x ∘ Sum.inl)) key).map (fun p => marked (p.record s)) := by
  let get (r : Row n) := if (frame n w).eval x (.inl (r,.inl ())) ∧ owner ((frame n w).eval x) r = key
    then some ((schema n w).read ((frame n w).eval x) r) else none
  have loop (xs : List (Fin n)) : (xs.flatMap (fun i => [(i,false),(i,true)])).filterMap get =
      (runsAt (xs.filterMap (decode x)) key).map (fun p => marked (p.record s)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,List.filterMap_append,ih]
      by_cases live : Fragment.active (x ∘ Sum.inl) i = true
      · by_cases same : (Fragment.parse (x ∘ Sum.inl) i).site = key
        · have word := correct i live same
          cases h : x (.inl (i,.inl true)) <;>
            simp [get,flag,owner_eq,live,same,h,decode,runsAt] at word ⊢ <;> exact word
        · simp [get,flag,owner_eq,live,same,decode,runsAt]
      · simp [get,flag,owner_eq,live,decode,runsAt]
  exact loop (List.finRange n)

/-- On a genuine ordered interval frame, all scalar words, row boundaries and attained
site owners of the physical section agree with the actual maximal reconstruction runs. -/
theorem frame_section (x : Input n w → Bool) (id : V ↪ ℕ) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
    (owners : ∀ i, Fragment.active (x ∘ Sum.inl) i = true → ∃ v, (Fragment.parse (x ∘ Sum.inl) i).site = id v)
    (rows : ∀ v, runsAt (Fragment.list (x ∘ Sum.inl)) (id v) = intervals (source v))
    (bases : ∀ i v, (Fragment.parse (x ∘ Sum.inl) i).site = id v → ∀ b,
      value (fun j => x (.inr (i,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size + size v < 2^w) (one : 1 < 2^w) :
    (schema n w).Section ((frame n w).eval x) id (fun v => (intervals (source v)).map (Interval.record (prior v))) := by
  constructor
  · rintro ⟨i,b⟩ _ en
    rw [owner_eq]
    exact owners i ((flag x i b).mp en).1
  · intro v
    have correct (i : Fin n) (live : Fragment.active (x ∘ Sum.inl) i = true) (same : (Fragment.parse (x ∘ Sum.inl) i).site = id v) :
        (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) =
          marked ((Fragment.parse (x ∘ Sum.inl) i).run.record (prior v)) := by
      let p := (Fragment.parse (x ∘ Sum.inl) i).run
      have hp : p ∈ intervals (source v) := rows v ▸ mem_run x (id v) i live same
      have bounds := intervals_cover (source v)
      have h₁ := bounds.oldFit p hp
      have h₂ := fit v
      apply read x i (prior v) one (bases i v same false) (bases i v same true)
      · change (prior v).work + p.oldStart < 2^w
        change (prior v).work+(prior v).incoming+size v < 2^w at h₂
        omega
      · intro j hj
        have h₃ := bounds.newFit p hp j (by simpa only [Option.mem_def] using hj)
        omega
    rw [atKey x (id v) (prior v) correct,rows,List.map_map]
    rfl

variable {R B σ : Type*} [Fintype R] [Fintype B] [Fintype σ]

/-- Appending the actual site-local interval payload gives exactly the new private
site history, including both older observations and every sewn stage descriptor. -/
theorem append_image (S : Schema R B) (hist : Frame σ (Pins R B w)) (src : Frame σ (Input n w))
    (x : σ → Bool) (id : V ↪ ℕ) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
    (old : S.Image (hist.eval x) id prior)
    (owners : ∀ i, Fragment.active (src.eval x ∘ Sum.inl) i = true → ∃ v, (Fragment.parse (src.eval x ∘ Sum.inl) i).site=id v)
    (rows : ∀ v, runsAt (Fragment.list (src.eval x ∘ Sum.inl)) (id v) = intervals (source v))
    (bases : ∀ i v, (Fragment.parse (src.eval x ∘ Sum.inl) i).site=id v → ∀ b,
      value (fun j => src.eval x (.inr (i,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size + size v < 2^w) (one : 1 < 2^w) :
    (S.append (schema n w)).Image ((appendFrame hist ((frame n w).subst src)).eval x) id
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have h := frame_section (src.eval x) id prior size source owners rows bases fit one
  have ev : ((frame n w).subst src).eval x = (frame n w).eval (src.eval x) := funext fun z => Frame.subst_eval _ _ _ _
  rw [←ev] at h
  have full := appendFrame_section S (schema n w) hist ((frame n w).subst src) x id _ _ (old.toSection S) h
  exact full.image _ _ (fun v => (stage_rows ..).symm)

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomPhysicalReads

/-! # Recovering the true conditioned fine-site inputs from a passing bottom box

The original fine-wire guesses occupy the first interval of each copy. The
remaining fine bits are the subwords selected by the concrete channel packing
and grouped external slot map. A verifier's named rule then reads exactly its
conditioned original table row, without interpreting a source name as a local
RAM address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes Inherited Diagonal.CellEntries
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Physical one-copy public channel word at the site's canonical incidence positions. -/
noncomputable def channelRead (input : Fin (incoming G v) → Bool)
    (q : {q : Q // src q = v ∨ dst q = v}) (k : Fin H) := input (ord (.inl ⟨q,k⟩))

/-- The live original port reads its actual lane in the site's grouped exterior word. -/
noncomputable def argumentRead (input : Fin (incoming G v) → Bool)
    (p : {p : P // cell (N.attach p) = v}) (_ : Fin 1) :=
  input (ord (.inr ⟨⟨(lane p.val).1,(aligned p.val).trans p.property⟩,(lane p.val).2⟩))

local notation "a₀" => channelRead (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "x₀" => argumentRead (src := src) (dst := dst) (H := H) N cell position width owner lane aligned channelID groupID v

/-- The fine supplied vector on the physical grouped input is exactly the
canonical decoder of the subwords needed by the fine cell. -/
theorem supplied_decoder (input : Fin (incoming G v) → Bool) :
    (fun k => input (fineIndex k)) =
      (suppliedWords N cell v edgeID portID).symm
        (publicWords cell position pack v (a₀ input) (x₀ input)) := by
  apply (suppliedWords N cell v edgeID portID).injective
  rw [Equiv.apply_symm_apply]
  funext u k
  change input (fineIndex (suppliedOrdinal N cell v edgeID portID u k)) = _
  rw [publicIndex_supplied]
  cases u <;> rfl

/-- Exact fine prefix of the old physical word array, after recovering the
free internal wire vector and the forced external subwords. -/
theorem prefix_physical (input : Fin (incoming G v) → Bool) (hidden : ∀ u, N.InsideAssignment cell u)
    (bank : ℕ → Bool) (off : ℕ)
    (guess : ∀ k : Fin (guessedSize N cell v), bank (off+k.val) = ((guessedWords N cell v edgeID).symm (hidden v)) k)
    (supply : ∀ k : Fin (suppliedSize N cell v), bank (off+(guessedSize N cell v+k.val)) = input (fineIndex k)) :
    ∀ k : Fin (GridBoxes.stride N cell v), bank (off+k.val) =
      physicalBits cell position hidden pack edgeID portID v (a₀ input) (x₀ input) k := by
  intro k
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := guessedSize N cell v) (n := suppliedSize N cell v)).surjective k
  cases j with
  | inl j =>
    simp only [physicalBits,copyBits,Equiv.symm_apply_apply,Sum.elim_inl]
    exact guess j
  | inr j =>
    simp only [physicalBits,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    exact (supply j).trans (congrFun (supplied_decoder N cell position pack width owner lane aligned edgeID portID
      channelID groupID v input) j)

/-- Reading a named report from a source-major sidecar does not require any report
label to be a local RAM pointer. At each passing copy its original fine guard is
the genuine cell read for the extracted private wire assignment. -/
theorem named_guard_read (rules : ∀ u, Rule N u) (use : Port → Bool) (u : {u : N.Site // cell u = v})
    (input : Fin (incoming G v) → Bool) (hidden : ∀ c, N.InsideAssignment cell c)
    (bank : ℕ → Bool) (off : ℕ)
    (hread : ∀ k : Fin (GridBoxes.stride N cell v), bank (off+k.val) =
      physicalBits cell position hidden pack edgeID portID v (a₀ input) (x₀ input) k) :
    (rules u.val).passes (fun l => bank (off+(GridBoxes.lane N cell v edgeID portID u l).val)) use =
      cellRead cell position hidden pack (guard rules use) v u (a₀ input) (x₀ input) :=
  accepts_cellRead cell position hidden pack edgeID portID
    (fun u => .truth (fun r => (rules u).passes r use)) v u (a₀ input) (x₀ input) bank off 0 hread

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end
