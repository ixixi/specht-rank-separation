module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0352
public import OAI.Computability.BorderVNP.PlaneProof.S0317
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0337
public import OAI.Computability.BorderVNP.PlaneProof.S0176
public import OAI.Computability.BorderVNP.PlaneProof.S0334
public import OAI.Computability.BorderVNP.PlaneProof.S0246
public import OAI.Computability.BorderVNP.PlaneProof.S0353
public import OAI.Computability.BorderVNP.PlaneProof.S0349
public import OAI.Computability.BorderVNP.PlaneProof.S0272

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeDeck

/-! # Native construction and lookup of the finite-field cube deck

The compiled initializer synthesizes each fixed field word from ordinary binary
instructions. A team then reads the word at the selector, vertex and incident
digits actually supplied by its packet assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeDeck

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit
open scoped Classical

variable {F : Type*} [Fintype F] {n b h K s w : ℕ}
variable (table : TableEntry n b h K s → F)

/-- Word stored at the Boolean argument of one physical cube table. -/
noncomputable def entry (e : TableEntry n b h K s) : ℕ := CubeWord.encode (table e)

/-- The common initializer depends on the chosen finite cube identity and table. -/
noncomputable def install : Code := CubeConstants.install (entry table)

variable (f : Frame) (fresh : ℕ)

local notation "frame" => CubeConstants.inArena f fresh n b h K s
local notation "ptr" => CubeConstants.idBase fresh n b h K s
local notation "stop" => CubeConstants.arenaEnd fresh (entry table)

/-- The four physical cube operands at their allocated addresses. -/
structure WordsAt (id : TableEntry n b h K s → ℕ) (mem : ℕ → ℕ) : Prop where
  recipe : Frame.recipeAt frame mem n b h K s
  words : ∀ k < 2^argumentWidth n b h K s, mem (ptr+k) =
    idTable (selectorOrder n K h) (vertexOrder _) id k
  zero : mem fresh = 0
  one : mem (fresh+1) = 1

/-- The finite deck stores the framed one-hot scalar words for its given field. -/
abbrev At (mem : ℕ → ℕ) := WordsAt f fresh (entry table) mem

private theorem word_end (id : TableEntry n b h K s → ℕ) : CubeConstants.arenaEnd fresh id = ptr+2^argumentWidth n b h K s := by
  simp only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn]

private theorem recipe_addr (u : Selector n K h) (v : Vertex (n+1))
    (j : ℕ) (hj : j < (recipe u v b s).length) :
    fresh+2+((selectorOrder n K h u).val * Fintype.card (Vertex (n+1))+
      (vertexOrder _ v).val)*argumentWidth n b h K s+j < ptr := by
  let i : Fin (argumentWidth n b h K s) := ⟨j,(recipe_length u v b s) ▸ hj⟩
  have index := CubeConstants.recipeIndex_val u v i
  have room := (CubeConstants.recipeIndex u v i).isLt
  change _ = _+j at index
  simp only [CubeConstants.idBase,CubeConstants.recipes,List.length_ofFn]
  omega

/-- The deck survives any intervening computation that preserves its physical
interval. The dynamic frame may change its owned-vertex count and triple bank. -/
theorem WordsAt.preserve (id : TableEntry n b h K s → ℕ) {mem mem' : ℕ → ℕ}
    (actual : WordsAt f fresh id mem) (f' : Frame)
    (keep : ∀ a, fresh ≤ a → a < CubeConstants.arenaEnd fresh id → mem' a = mem a) : WordsAt f' fresh id mem' := by
  have ends := word_end fresh id
  have starts : fresh+2 ≤ ptr := Nat.le_add_right ..
  have leEnd : ptr ≤ CubeConstants.arenaEnd fresh id := ends.symm ▸ Nat.le_add_right _ _
  refine ⟨⟨rfl,rfl,?_⟩,?_,?_,?_⟩
  · intro u v j hj
    have bound := recipe_addr fresh u v j hj
    dsimp only [CubeConstants.inArena]
    exact (keep _ (by omega) (bound.trans_le leEnd)).trans (actual.recipe.2.2 u v j hj)
  · intro k hk
    exact (keep _ (by omega) (by omega)).trans (actual.words k hk)
  · exact (keep _ le_rfl (by omega)).trans actual.zero
  · exact (keep _ (by omega) (by omega)).trans actual.one

/-- Transport the framed finite-scalar deck over its real immutable words. -/
theorem At.preserve {mem mem' : ℕ → ℕ} (actual : At table f fresh mem) (f' : Frame)
    (keep : ∀ a, fresh ≤ a → a < stop → mem' a = mem a) : At table f' fresh mem' :=
  WordsAt.preserve f fresh (entry table) actual f' keep

/-- Four pointers and the two static recipe dimensions in the length-advice
frame. The other frame entries remain available to the other native stages. -/
noncomputable def pointers (old : Fin 81 → Word w) (fresh n b h K s : ℕ) : Fin 81 → Word w :=
  let words := Function.update (Function.update (Function.update (Function.update old 50 (Fin.ofNat _ fresh))
    51 (Fin.ofNat _ (fresh+1))) 48 (Fin.ofNat _ (fresh+2))) 16 (Fin.ofNat _ (CubeConstants.idBase fresh n b h K s))
  Function.update (Function.update words 52 (Fin.ofNat _ (argumentWidth n b h K s))) 53
    (Fin.ofNat _ (Fintype.card (Vertex (n+1))))

/-- The actual 81-word boot image supplies all four initializer pointers. -/
theorem fields_boot (old : Fin 81 → Word w) (base : ℕ) (mem : Memory w)
    (room : ptr < 2^w) :
    CubeConstants.Fields frame base ptr (readings (ExtendedFrame.installed mem base (pointers old fresh n b h K s))) := by
  have starts : fresh+2 ≤ ptr := Nat.le_add_right ..
  have atIndex (j : Fin 81) := congrArg Fin.val (ExtendedFrame.installed_at mem base (pointers old fresh n b h K s) j)
  unfold CubeConstants.Fields
  dsimp only [CubeConstants.inArena,readings]
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | apply (atIndex 50).trans | apply (atIndex 51).trans | apply (atIndex 48).trans | apply (atIndex 16).trans
  all_goals simp (config := {decide := true}) [pointers,Nat.mod_eq_of_lt (show fresh<2^w by omega),
    Nat.mod_eq_of_lt (show fresh+1<2^w by omega),Nat.mod_eq_of_lt (show fresh+2<2^w by omega),Nat.mod_eq_of_lt room]

/-- The recipe dimensions supplied in the boot image agree with the actual cube. -/
theorem dimensions_boot (old : Fin 81 → Word w) (base : ℕ) (mem : Memory w)
    (room : ptr+2^argumentWidth n b h K s < 2^w) :
    let loaded := readings (ExtendedFrame.installed mem base (pointers old fresh n b h K s))
    loaded (base+83)=argumentWidth n b h K s ∧ loaded (base+84)=Fintype.card (Vertex (n+1)) := by
  intro loaded
  have length : argumentWidth n b h K s < 2^w := Nat.lt_two_pow_self.trans
    ((Nat.le_add_left _ _).trans_lt room)
  have vertex : Fintype.card (Vertex (n+1)) < 2^w :=
    (Nat.le_pow_clog (by decide) _).trans_lt ((Nat.pow_le_pow_right (by decide : 0<2)
      (show Nat.clog 2 (Fintype.card (Vertex (n+1))) ≤ argumentWidth n b h K s by unfold argumentWidth; omega)).trans_lt
      ((Nat.le_add_left _ _).trans_lt room))
  have word (j : Fin 81) := congrArg Fin.val (ExtendedFrame.installed_at mem base (pointers old fresh n b h K s) j)
  exact ⟨(word 52).trans (by simp [pointers,Nat.mod_eq_of_lt length]),
    (word 53).trans (by simpa only [pointers,Function.update_self,Fin.val_ofNat] using Nat.mod_eq_of_lt vertex)⟩

/-- A fixed width works for every assignment of field values to this cube
identity. The bound depends only on the recipe shape and the field size. -/
noncomputable def minimumWidth (F : Type*) [Fintype F] (n b h K s : ℕ) : ℕ :=
  max (CubeConstants.recipes n b h K s).sum.size (2*Fintype.card F+1)

/-- All the installer operands fit from the common width threshold and the
one-past address of the fixed deck. This includes unused Boolean table rows. -/
theorem fits (base : ℕ) (frameRoom : base+112 ≤ fresh) (address : stop < 2^w)
    (wide : minimumWidth F n b h K s ≤ w) : CubeConstants.Fits frame w base ptr (entry table) := by
  have values := max_le_iff.mp wide
  refine ⟨frameRoom,by simp [CubeConstants.inArena],by simp [CubeConstants.inArena],le_rfl,address,?_,?_⟩
  · intro x hx
    exact (List.le_sum_of_mem hx).trans_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) values.1))
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    unfold idTable
    split
    · exact (CubeWord.encode_lt _).trans_le (Nat.pow_le_pow_right (by decide) values.2)
    · exact Nat.two_pow_pos _

/-- Native deterministic boot from the four delivered addresses. It constructs
the entire fixed deck in a constant tick budget and preserves the routed input
below the arena. The scalar table contents are never assumed resident. -/
theorem install_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (frameRoom : (pub 0).val+112 ≤ fresh) (address : stop < 2^w)
    (wide : minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields frame (pub 0).val ptr (readings mem)) :
    ∃ es t mt, Runs pub mac (install table) bank mem es t mt ∧ traceCost es ≤ (install table).slots ∧
      At table f fresh (readings mt) ∧ (∀ a < fresh, mt a = mem a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) := by
  have fit := fits table f fresh (pub 0).val frameRoom address wide
  obtain ⟨es,t,mt,run,cost,image⟩ := CubeConstants.install_run pub mac bank mem frame ptr (entry table) fit fields
  change readings mt = CubeConstants.image frame ptr (entry table) (readings mem) at image
  obtain ⟨rec,deck,zero,one⟩ := CubeConstants.image_values frame (entry table) (readings mem) fit rfl rfl
  refine ⟨es,t,mt,run,cost,?_,?_,run.unsigned_events (CubeConstants.install_unsigned _).1⟩
  · rw [image]; exact ⟨rec,deck,zero,one⟩
  · intro a ha
    apply Fin.ext
    change readings mt a = readings mem a
    rw [image,CubeConstants.image_before frame ptr (entry table) _ fit a ha]

/-- Every actual initializer run has only ordinary, positive events and has a
unique trace, bank and memory endpoint. Its contribution to any field path is one. -/
theorem install_effect [Field F] {Q Γ : Type} {m g : ℕ} (pub : Arg → Word w)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    {bank mem es t mt} (run : Runs pub (TeamSiteEvents.macros lib fuel) (install table) bank mem es t mt)
    (cost : traceCost es ≤ (install table).slots) :
    TeamContraction.Within (install table).slots 0 0 es ∧
      weight pub lib ret fuel (install table) bank es = 1 ∧
      ∀ fs u mu, Runs pub (TeamSiteEvents.macros lib fuel) (install table) bank mem fs u mu → fs=es ∧ u=t ∧ mu=mt := by
  have unsigned := (CubeConstants.install_unsigned (entry table)).1
  have det (c : Code) (yes : c.unsigned = true) : c.deterministic = true := by
    induction c <;> simp_all [Code.unsigned,Code.deterministic]
  have deterministic := det (install table) unsigned
  have clean := run.unsigned_events unsigned
  refine ⟨⟨cost,fun e he => (run.deterministic_extra deterministic e he).le,?_⟩,?_,?_⟩
  · intro e he; rw [(clean e he).1]; rfl
  · exact FiniteDiagonal.pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
      (FiniteDiagonal.ordinary_of_deterministic run deterministic) (fun e he => (clean e he).2)
  · intro fs u mu other
    exact other.unique_of_deterministic deterministic run

private theorem relative_lt (u : Selector n K h) (v : Vertex (n+1)) {j : ℕ}
    (atDigit : Reference.packet j ∈ Tally.recipe u v b s) : j < bankWidth n b h K s := by
  simp only [Tally.recipe,List.mem_append,List.mem_reverse,List.mem_ofFn] at atDigit
  rcases atDigit with ((⟨i,hi⟩ | lit) | pad) | ⟨i,hi⟩
  · have eq := Reference.packet.inj hi
    have room : selectorWidth n K h ≤ bankWidth n b h K s := by
      unfold bankWidth supplyBase; omega
    exact eq ▸ i.isLt.trans_le room
  · obtain ⟨digit,_,bad⟩ := List.mem_map.mp lit
    cases bad
  · have bad := List.eq_of_mem_replicate pad
    cases bad
  · exact (Reference.packet.inj hi) ▸ rowOffset_lt u v _

private theorem references_below (id : TableEntry n b h K s → ℕ) (visit : Visit n b h K s)
    (endDeck : CubeConstants.arenaEnd fresh id ≤ f.descriptors)
    (bank : visit.base + bankWidth n b h K s ≤ f.descriptors) :
    ∀ r ∈ Tally.recipe visit.selector visit.vertex b s,
      r.address visit.base fresh (fresh+1) < f.descriptors := by
  have p : fresh+2 ≤ ptr := Nat.le_add_right ..
  have bounds : ptr ≤ CubeConstants.arenaEnd fresh id := (word_end fresh id).symm ▸ Nat.le_add_right _ _
  intro r hr
  cases r with
  | literal digit => cases digit <;> dsimp only [Reference.address] <;> omega
  | packet j =>
    have := relative_lt visit.selector visit.vertex hr
    change visit.base+j < _; omega

/-- Actual finite evaluator inputs with the common contiguous deck and runtime
owned-vertex columns. -/
noncomputable def inputs (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ) : CubePacket.Inputs n b h K s F :=
  ⟨frame,visits,table,ptr,dst,demand⟩

omit [Fintype F] in
/-- Assemble the full native cube lookup precondition from the installed deck,
the actual routed packet visits, and ordinary address bounds. All data-dependent
recipe offsets and selected slice bounds are derived from the triples. -/
theorem wordPrepared (id : TableEntry n b h K s → ℕ) (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)
    (pub : Arg → Word w) (mem : Memory w) (deck : WordsAt f fresh id (readings mem))
    (loaded : Frame.resident frame (readings pub) (readings mem))
    (triples : ∀ i, (visits i).tripleAt (readings mem) (f.triples+3*i.val))
    (banks : ∀ i, VertexAt mem (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : CubeConstants.arenaEnd fresh id ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors) (banksRoom : ∀ i, (visits i).base+bankWidth n b h K s ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argumentWidth n b h K s ≤ dst)
    (room : dst+f.count < 2^w) : CubePacket.WordPrepared (inputs table f fresh visits dst demand) id pub mem := by
  let width := argumentWidth n b h K s
  change f.refs+f.count*width ≤ dst at separate
  let vertices := Fintype.card (Vertex (n+1))
  let total := Fintype.card (Selector n K h)*vertices
  have lePtr : fresh+2 ≤ ptr := Nat.le_add_right ..
  have leEnd : ptr ≤ CubeConstants.arenaEnd fresh id := (word_end fresh id).symm ▸ Nat.le_add_right _ _
  have dataRoom : ptr+2^width ≤ f.descriptors := (word_end fresh id).symm ▸ tableRoom
  have refsRoom : f.refs+f.count*width < 2^w := by omega
  have arenaRoom : f.descriptors < 2^w := by omega
  have below (i : Fin f.count) := references_below f fresh id (visits i) tableRoom (banksRoom i)
  have slice (i : Fin f.count) : (selectorOrder n K h (visits i).selector).val * vertices +
      (vertexOrder _ (visits i).vertex).val < 2^w := by
    have hi := Nat.mul_le_mul_right vertices (selectorOrder n K h (visits i).selector).isLt
    rw [Nat.succ_mul] at hi
    have hv : (vertexOrder _ (visits i).vertex).val < vertices := (vertexOrder _ _).isLt
    have bound : total ≤ 2^width := by
      dsimp only [total,vertices,width,argumentWidth,selectorWidth]
      rw [pow_add,pow_add]
      exact (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    change Fintype.card (Selector n K h)*vertices ≤ _ at bound
    omega
  have fits : Frame.Fits frame (readings mem) w (pub 0).val := by
    refine ⟨by dsimp [CubeConstants.inArena]; omega,tripleRoom,?_,outputs,refsRoom,?_,?_⟩
    · intro k hk j hj
      let i : Fin f.count := ⟨k,hk⟩
      obtain ⟨_,sel,vertex⟩ := triples i
      have addr := recipe_addr fresh (visits i).selector (visits i).vertex j
        (by rw [recipe_length]; exact hj)
      unfold Frame.recipeAddr
      dsimp only [CubeConstants.inArena]
      rw [sel,vertex]
      exact addr.trans_le (leEnd.trans tableRoom)
    · intro k hk
      change k < f.count*width at hk
      have pos : 0<width := by by_contra! hz; rw [show width=0 by omega,Nat.mul_zero] at hk; omega
      let i : Fin f.count := ⟨k/width,(Nat.div_lt_iff_lt_mul pos).mpr hk⟩
      let j := k%width
      have hj : j < width := Nat.mod_lt _ pos
      have eq : i.val*width+j=k := Nat.div_add_mod' ..
      have out := (visits i).generatedRef frame (readings mem) i.val deck.recipe (triples i) hj
      change Frame.refValue frame (readings mem) (i.val*width+j) = _ at out
      rw [← eq,out]
      exact (below i _ (List.getElem_mem _)).trans arenaRoom
    · intro k hk
      let i : Fin f.count := ⟨k,hk⟩
      obtain ⟨_,sel,vertex⟩ := triples i
      dsimp only [CubeConstants.inArena]
      rw [sel,vertex]
      exact slice i
  exact ⟨loaded,fits,deck.recipe,triples,banks,deck.zero,deck.one,below,tableWord,dstWord,deck.words,dataRoom,separate,room⟩

/-- The installed scalar framing is the finite evaluator specialization of the native word reader. -/
theorem prepared (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)
    (pub : Arg → Word w) (mem : Memory w) (deck : At table f fresh (readings mem))
    (loaded : Frame.resident frame (readings pub) (readings mem))
    (triples : ∀ i, (visits i).tripleAt (readings mem) (f.triples+3*i.val))
    (banks : ∀ i, VertexAt mem (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors) (banksRoom : ∀ i, (visits i).base+bankWidth n b h K s ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argumentWidth n b h K s ≤ dst)
    (room : dst+f.count < 2^w) : CubePacket.Prepared (inputs table f fresh visits dst demand) pub mem :=
  wordPrepared table f fresh (entry table) visits dst demand pub mem deck loaded triples banks tableWord dstWord
    frameRoom tableRoom tripleRoom banksRoom outputs separate room

end FiniteEvaluator.CubeDeck

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionViews

/-! # Shared selector and crossing words in the returned transmission RAM

The pair word is read directly from the forward ordered buffer. The original
shared writer and scheduler identify its width and owners. For co-located
owners its bits are the single chronological guesses. For distinct owners
they are the specified exterior hops, including their relay and ordinal.
The reverse view contains the same word. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open DiagonalResidueRAM BorderVNP.Cube BorderVNP.Cube.Scatter

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0167 (square_key)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins

/-- Read the bit digits at the given addresses of an actual team history. -/
def receivedWord (m : Memory w) (base width : ℕ) : List Bool :=
  List.ofFn fun j : Fin width => decide ((m (base+j.val)).val = 1)

@[simp] theorem receivedWord_length (m : Memory w) (base width : ℕ) :
    (receivedWord m base width).length = width := List.length_ofFn

private theorem receivedDigit {m : Memory w} {a : ℕ} {b : Bool} (word : 0 < w)
    (readAt : m a = wordBit w b) : decide ((m a).val = 1) = b := by
  rw [readAt,wordBit_val (Nat.one_lt_pow word.ne' (by decide))]
  cases b <;> rfl

/-- Actual per-team images of the emitted shared records immediately before the
common scheduler, together with the scheduler's record base and count. -/
structure SharedWriters (f : Delivery) (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) : Prop where
  emitted : ∀ u, g.Emitted (src u) (f.before u)
  fitted : ∀ u, g.Fits w (src u)
  records : f.table.records = g.records
  count : f.table.count = g.dataCount+g.groups.choose 2
  room : g.banks+g.stride*g.groups^2 ≤ 2^w

/-- All ordered pair buffers lie in this protected memory interval. -/
def pairRegion (g : SharedRows.Layout) : Set ℕ :=
  Set.Ico g.banks (g.banks+g.stride*g.groups^2)

private theorem view_inside (g : SharedRows.Layout) {a b j width : ℕ}
    (ha : a < g.groups) (hb : b < g.groups) (fits : width ≤ g.stride) (hj : j < width) :
    g.view a b+j ∈ pairRegion g := by
  have key := square_key ha hb
  have enough := Nat.mul_le_mul_left g.stride key
  rw [Nat.mul_succ] at enough
  change g.banks ≤ g.banks+g.stride*(a*g.groups+b)+j ∧
    g.banks+g.stride*(a*g.groups+b)+j < g.banks+g.stride*g.groups^2
  omega

/-- The three scheduled record words used by the receiver are precisely the
two actual symbol-owner entries and the emitted selector-plus-cut width. -/
theorem SharedWriters.fields {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u : Fin (R+1)) {a b : ℕ} (ab : a < b) (bg : b < g.groups) :
    let row := f.row (g.rowIndex a b)
    row.first = src u (g.owners+a) ∧ row.second = src u (g.owners+b) ∧
    row.width = g.selectors+g.crossWidth (src u) a b := by
  let actual := g.shared_range_fields (f.image u) f.allocated writer.records writer.count
    (writer.emitted u).rows ab bg
  let scheduled := tableRange_fields (f.image u) f.allocated (f.records u) (writer.count ▸ g.index_lt ab bg)
  exact ⟨scheduled.2.1.symm.trans actual.2.1,scheduled.2.2.1.symm.trans actual.2.2.1,
    scheduled.2.2.2.1.symm.trans actual.2.2.2.1⟩

/-- Every bit of a co-located pair's forward raw word is the unique chronological
guess for that row and position. -/
theorem SharedWriters.local_digit {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u : Fin (R+1)) {a b j : ℕ} (ab : a < b) (bg : b < g.groups)
    (first : (f.row (g.rowIndex a b)).first = u.val) (second : (f.row (g.rowIndex a b)).second = u.val)
    (inside : j < (f.row (g.rowIndex a b)).width) :
    decide (((H u).history.val.2.2 (g.view a b+j)).val = 1) = (H u).bits (g.rowIndex a b) j := by
  have read := f.local_pair g u (writer.emitted u) (writer.fitted u) writer.records writer.count writer.room
    ab bg first second inside
  apply receivedDigit f.word
  exact read.1.trans (by cases (H u).bits (g.rowIndex a b) j <;> rfl)

/-- Every bit of a remotely transmitted pair's raw word is the exterior bit at
the true scheduled relay and hop ordinal. -/
theorem SharedWriters.remote_digit {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u z : Fin (R+1)) (diff : u ≠ z) {a b j : ℕ}
    (ab : a < b) (bg : b < g.groups) (first : (f.row (g.rowIndex a b)).first = u.val)
    (second : (f.row (g.rowIndex a b)).second = z.val) (inside : j < (f.row (g.rowIndex a b)).width) :
    let k := f.table.ordinal f.row (g.rowIndex a b)+j
    let v := Routing.relay L.three diff k
    ∃ p : Hop L.three L.width u v, p.1 = z ∧ p.2.val = k ∧
      decide (((H u).history.val.2.2 (g.view a b+j)).val = 1) = (L.exteriorEquiv ext).hop u v p := by
  obtain ⟨p,hz,hk,read,_⟩ := f.remote_pair g u z diff src writer.emitted writer.fitted writer.records
    writer.count writer.room ab bg first second inside
  exact ⟨p,hz,hk,receivedDigit f.word read⟩

/-- Both distinct ordered views contain the entire physical word, including
when the two symbols belong to one team. Every input read lies inside the
reserved source banks and fits the machine word width. -/
theorem SharedWriters.pair_resident {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u z : Fin (R+1)) {a b : ℕ} (ab : a < b) (bg : b < g.groups)
    (first : (f.row (g.rowIndex a b)).first = u.val) (second : (f.row (g.rowIndex a b)).second = z.val) :
    let width := (f.row (g.rowIndex a b)).width
    let raw := receivedWord (H u).history.val.2.2 (g.view a b) width
    Resident (pairRegion g) (H u).history.val.2.2 (g.view a b) raw ∧
      Resident (pairRegion g) (H z).history.val.2.2 (g.view b a) raw := by
  intro width raw
  have widthFit : width ≤ g.stride := by
    dsimp only [width]
    rw [(writer.fields u ab bg).2.2]
    exact (writer.fitted u).widthFit b bg a ab
  have words (j : ℕ) (hj : j < width) : ∃ bit : Bool,
      (H u).history.val.2.2 (g.view a b+j) = wordBit w bit ∧
      (H z).history.val.2.2 (g.view b a+j) = wordBit w bit := by
    by_cases h : u = z
    · subst z
      let bit := (H u).bits (g.rowIndex a b) j
      have eq : (if bit then (1 : Word w) else 0) = wordBit w bit := by cases bit <;> rfl
      have read := f.local_pair g u (writer.emitted u) (writer.fitted u) writer.records writer.count writer.room
        ab bg first second hj
      exact ⟨bit,read.1.trans eq,read.2.trans eq⟩
    · obtain ⟨p,_,_,x,y⟩ := f.remote_pair g u z h src writer.emitted writer.fitted writer.records writer.count
        writer.room ab bg first second hj
      exact ⟨_,x,y⟩
  have len : raw.length = width := receivedWord_length ..
  have read (j : Fin raw.length) :
      (H u).history.val.2.2 (g.view a b+j.val) = wordBit w raw[j] ∧
      (H z).history.val.2.2 (g.view b a+j.val) = wordBit w raw[j] := by
    obtain ⟨bit,hx,hy⟩ := words j.val (len ▸ j.isLt)
    have digit : raw[j] = bit := by
      change (List.ofFn fun k : Fin width => decide (((H u).history.val.2.2 (g.view a b+k.val)).val=1))[j.val] = bit
      rw [List.getElem_ofFn]
      exact receivedDigit f.word hx
    rw [digit]; exact ⟨hx,hy⟩
  have bounds {x y : ℕ} (hx : x < g.groups) (hy : y < g.groups) (j : ℕ) (hj : j < raw.length) :
      g.view x y+j ∈ pairRegion g ∧ g.view x y+j < 2^w := by
    have inside := view_inside g hx hy widthFit (len ▸ hj)
    exact ⟨inside,inside.2.trans_le writer.room⟩
  exact ⟨⟨fun j => (read j).1,bounds (ab.trans bg) bg⟩,⟨fun j => (read j).2,bounds bg (ab.trans bg)⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionAssignedReturns

/-! # Complete native route histories for a fully assigned expansion term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

/-- The actual post-scheduler relay and padding predicates hold on the prescribed
exterior without assuming successful route execution. -/
theorem TransferBank.routing_of_checks (hw : 0 < w) {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    (tab : TableLayout) (row : ℕ → TableRow) (teams : R+1 = tab.teams) (widths : L.width = tableWidth tab row teams)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high payload (L.exteriorEquiv ext)) :
    routingChecks tab row (G.transferFrame u L.header A.dst) A.pub A.schedule.fit teams A.mem := by
  constructor
  · intro v hv
    have ne : u ≠ v := fun h => hv (congrArg Fin.val h.symm)
    have zero := (A.padding_iff hw v ne).mpr (fun x => checks.2.2.2.2 ⟨blockOf u v ne,x⟩)
    exact widths ▸ zero
  · obtain ⟨frame,T,c,rec,width,off,used,ord⟩ := tab
    change R+1 = T at teams
    subst T
    let l : TableLayout := ⟨frame,R+1,c,rec,width,off,used,ord⟩
    have mat : L.width = l.widthMatrix row := widths
    apply (relayChecks_iff_hops l row L.three u (readings A.pub) (readings A.mem)).mpr
    rw [← mat]
    intro x p
    exact (A.relay_hop_iff hw p).mpr (checks.2.2.2.1 x u p)

/-- Every fixed chronological local slot word has precisely one complete native
route return on the assigned exterior. All sender, relay and padding predicates are
derived from the actual physical inputs and populated row ordinals. The true final
memory, positive sign, exact local word and sparse cost are retained. -/
theorem TransferBank.assigned_slot_returns {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    {tab : TableLayout} {row : ℕ → TableRow} {before : Memory w} (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (ordered : tab.Ordered) (fit : tab.RowsFit w row)
    (base : (A.pub 0).val = tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before))
    (frame : (G.transferFrame u L.header A.dst).At (readings A.pub) (readings before))
    (capacity : ∀ x y, L.header+legLoad al.teamCount (tab.widthMatrix row) x y+
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header A.dst).capacity)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) {log t'}
    (scheduled : Runs A.pub mac scheduleTable s before log t' A.mem)
    (written : WrittenPlacement tab row before A.pub D pp lp owner origin stride (G.pinLayout u A.ibase A.hbase A.starbase))
    (inputRoom : (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ≤ origin)
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u A.ibase A.hbase A.starbase) (guess u) A.mem)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    let rows := tableRange tab A.mem
    let team := directoryFrame A.pub A.mem 0
    ∃ E : LocalSlots rows A.pub A.mem ≃ Returns route A.pub mac s before, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      (E b).val.2.2 = tableMemory rows team A.pub A.mem (decodeChoices rows team (List.ofFn b)) tab.count ∧
      traceCost (E b).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header A.dst) +
        256*(1+tab.count+∑ i ∈ Finset.range tab.count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  intro rows team
  obtain ⟨_,_,mt,canonical,image,_,all⟩ := route_image_returns tab row A.pub mac s before al ordered fit base fields records
    _ frame A.schedule.fit teams capacity
  obtain ⟨_,_,hm⟩ := canonical.unique_of_deterministic (by decide) scheduled
  subst mt
  have pass := A.routing_of_checks written.word tab row teams widths checks
  have ranges := written.route A.mem image
  obtain ⟨E,eff⟩ := all pass ranges
  obtain ⟨passing,kept⟩ := A.assigned_senders teams widths al fit base fields records image written inputRoom guess shared sub checks
  have count := image_count image al A.pub base fields
  have span {i : ℕ} (hi : i < (directoryFrame A.pub A.mem 13).val) :=
    ScheduledRange.of_table image al fit records (G.transferFrame u L.header A.dst) teams (count ▸ hi)
  have tr : (G.transferFrame u L.header A.dst).teams = tab.teams := teams
  let slots := localSlotsEquiv rows A.pub A.mem A.schedule.frame A.schedule.fit
    (fun i hi => tr ▸ Range.scheduleSeparated_of_ordered image ordered A.pub base fields _ _ (ranges.destinations i (count ▸ hi)))
    (fun _ hi => (span hi).second) kept passing
  exact ⟨slots.trans E,fun b => eff (slots b)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCells

/-! # Chronological field contraction of a team's prepared sparse cells

The team prepares its real compact packets, validates the owned rows at opcode
zero, and reads the surviving bit-major reports at opcode one. The complete
signed-path sum of the first stage and the physical scalar product of the second
stage use the same native program, memory and clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamContraction TeamRAM
open TypedTaskBuilder FiniteScalarRounds FiniteScalarLibrary
open scoped BigOperators Classical

variable {w n : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The two consecutive fixed code fragments of a finite team's cell evaluator. -/
def code := Code.seq TypedBatch.runCells FiniteScalarBatch.code

/-- The true shared scalar library and signed translator installed at this team. -/
noncomputable def library (F : Type*) [Field F] [Fintype F] (codec : Codec := .dense) :=
  combine F (CompactMachine.siteLibrary codec.driver)

/-- The signed routine carries its terminal sign and the scalar routine carries its
actual field result read from the report words. -/
noncomputable def terminals (F : Type*) [Field F] [Fintype F] (codec : Codec := .dense) :=
  returns F (CompactMachine.siteLibrary codec.driver) (fun _ => signedReturn)

/-- All data words and local field reports consumed at the stage boundary. -/
structure Inputs (F : Type*) [Fintype F] where
  /-- Shared frame, table and arena addresses. -/
  layout : Layout
  /-- Numerical public image used to enumerate owned cells. -/
  publicMem : ℕ → ℕ
  /-- Owned packet tasks with their bit-major scalar reports. -/
  rows : ℕ → FiniteScalarBatch.Row
  /-- Sparse validator inputs indexed by the global call row. -/
  cells : ℕ → CompactMachine.CellInput
  /-- Binary digit width of the count word for each owned row. -/
  digits : ℕ → ℕ
  /-- Bits actually supplied for each local field-element count. -/
  claim : (i : ℕ) → Index F → Fin (digits i) → Bool

variable (X : Inputs F)

/-- Number of owned rows. -/
def Inputs.count := X.layout.before X.publicMem X.layout.cells
/-- The physically supplied signed validator task at one row. -/
def Inputs.tasks (i : ℕ) := (X.rows i).task

/-- The physical assertions on a prepared shared-memory image, covering actual
sparse source intervals, reported field bits, ownership, word cap and private clock. -/
structure Prepared (pub : Arg → Word w) (mem : Memory w) (n : ℕ) (codec : Codec := .dense) : Prop where
  pointer : (pub 0).val=X.layout.frame
  fields : X.layout.Fields (readings mem)
  width : (mem (X.layout.frame+30)).val=w
  countWord : (mem (X.layout.frame+90)).val=X.count
  room : X.layout.Room X.publicMem w
  arenas : X.layout.Arenas X.publicMem w X.tasks
  control : X.layout.SourceRange X.layout.control 8
  tails : X.layout.SourceRange X.layout.tails X.layout.cells
  ids : ∀ i < X.count, (X.rows i).cell=globalCell X.layout X.publicMem i
  stored : ∀ i < X.count, (X.tasks i).Stored mem X.layout.tasks i
  data : ∀ i < X.count, (X.tasks i).cell.Stored mem
  bank : ∀ i < X.count, (X.tasks i).cell.external=(X.rows i).supplied++(X.rows i).claims
  tail : ∀ i < X.count, (mem (X.layout.tails+(X.rows i).cell)).val=(X.rows i).claims.length
  stream : ∀ i < X.count, (X.rows i).claims=FiniteScalarRounds.stream F (X.claim i)
  scalarClock : ∀ i < X.count, 2*X.digits i*Fintype.card F < CompactMachine.nativeClock n
  placed : TypedBatch.PlacedRows pub mem X.tasks X.count n (codec.physical X.cells)
  privateClock : ∀ i < (CellDispatch.Frame.ofMemory pub mem).count,
    (mem ((CellDispatch.Frame.ofMemory pub mem).address i)).val=(CellDispatch.Frame.ofMemory pub mem).team →
      codec.Valid w n (X.cells i) i

/-- Native upper bound for packet preparation and all actual signed cell calls. -/
def Inputs.validatorCost (pub : Arg → Word w) (mem : Memory w) :=
  let f := CellDispatch.Frame.ofMemory pub mem
  let after := TypedBatch.written mem X.tasks X.count
  (TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
    (∑ i ∈ Finset.range X.count, TypedBatch.rowCharge (fun j => (X.tasks j).cell.cost w) i)+1)+
    (17+7*f.count+4*(f.ownedRows after 0 f.count).length+∑ i ∈ Finset.range X.count, ((X.tasks i).cell.burst w).length)

/-- Native upper bound for physically packing and reading just the report tails. -/
def Inputs.scalarCost :=
  FiniteScalarBatch.setup.slots+1+(FiniteScalarBatch.locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*X.count +
    (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range X.count, (X.rows j).claims.length)

/-- The complete true field-return list, in physical owned-cell order. -/
noncomputable def Inputs.outputs : List F :=
  (List.range X.count).map fun j => ∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (X.claim j i))

/-- The fixed team code on the actual allocated field/cell data yields a finite
dictionary of *all* native histories, with exactly the product of the real sparse
validator weights and the finite-field reports, including zero-weight paths. -/
theorem prepared_value_for (codec : Codec) (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (n : ℕ) (h : Prepared X pub mem n codec) :
    let fuel := CompactMachine.nativeClock n
    let mac := TeamSiteEvents.macros (library F codec) fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bits es, execute (code.program.fetch pub mac) ⟨0,s⟩ mem bits = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bits) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub (library F codec) (terminals F codec) fuel code s es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod := by
  intro fuel mac f
  let after := TypedBatch.written mem X.tasks X.count
  have ff : f = ⟨X.layout.team,X.layout.calls,X.layout.cells⟩ := by
    have fo := h.fields.outer
    change readings mem X.layout.frame = _ ∧ _ at fo
    change CellDispatch.Frame.mk _ _ _ = _
    rw [h.pointer]
    exact (congrArg (fun t => CellDispatch.Frame.mk t _ _) fo.1).trans (congrArg₂ (CellDispatch.Frame.mk _) fo.2.2.1 fo.2.2.2.1)
  have froom : f.base+3*f.count ≤ 2^w := by rw [ff]; exact h.room.calls.le
  have fits : (pub 0).val+90 < 2^w := by rw [h.pointer]; have := h.room.frame; omega
  have table : (mem ((pub 0).val+89)).val = X.layout.tasks := h.pointer ▸ h.fields.outer.2.2.2.2.2.2.1
  have width : (mem ((pub 0).val+30)).val = w := h.pointer ▸ h.width
  have len : (mem ((pub 0).val+90)).val = X.count := h.pointer ▸ h.countWord
  have space : X.layout.tasks+7*X.count ≤ 2^w :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (X.layout.before_le X.publicMem X.layout.cells)) _).trans h.room.tasks.le
  have alloc := allocated X.layout X.publicMem h.room h.arenas
  have ctrl := control X.layout X.publicMem h.room h.arenas h.pointer ff
  have rooms (i : ℕ) (hi : i<X.count) : (X.tasks i).callRow+2 < 2^w ∧ (X.tasks i).cell.Room w := by
    constructor
    · rw [(h.arenas.starts i hi).1,Layout.call]
      have one := (global_spec X.layout X.publicMem hi).1
      have total := h.room.calls
      omega
    · exact task_room X.layout X.publicMem h.room h.arenas hi
  obtain ⟨pre,t,prep,cost,accept,bound,ival⟩ := codec.team_value pub s mem X.tasks X.cells mac
    fits width table len space alloc (fun i hi => ⟨h.stored i hi,h.data i hi⟩) rooms ctrl h.placed froom h.privateClock
  have install : CompactMachine.install codec.driver n mac = mac := install_combined F codec.driver n
  rw [install] at prep accept
  let old := CompactBatch.preparedHistories pre f pub after (CompactMachine.choices codec.driver n)
  have admit (es) : es∈old ↔ ∃ z mz, Runs pub mac TypedBatch.runCells s mem es z mz := by
    constructor
    · intro yes
      have run := (accept (es.map TeamRAM.Event.choices) es).mpr ⟨yes,rfl⟩
      exact ((Code.execute_iff_runs (by decide : TypedBatch.runCells.withoutAccept=true)).mp run).1
    · rintro ⟨z,mz,r⟩
      exact ((accept _ es).mp r.execute).1
  have budget (es) (yes : es ∈ old) : Within (X.validatorCost pub mem) (TeamScales.width n (1/2)) (n^25) es := by
    have small := bound es yes
    exact ⟨small.cost.trans (Nat.add_le_add_right cost _),small.length,small.choices⟩
  have decompose {es z mz} (r : Runs pub mac TypedBatch.runCells s mem es z mz) :
      ∃ fs, Runs pub mac callOwnedCells t after fs z mz := by
    obtain ⟨v,mv,xs,ys,_,first,second⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide : TypedBatch.entry.deterministic=true) first
    exact ⟨ys,second⟩
  have same {es z mz gs v mv} (r : Runs pub mac TypedBatch.runCells s mem es z mz) (q : Runs pub mac TypedBatch.runCells s mem gs v mv) : z=v ∧ mz=mv := by
    obtain ⟨_,first⟩ := decompose r
    obtain ⟨_,second⟩ := decompose q
    exact CellDispatch.same_post first second
  have suffix {es z mz} (r : Runs pub mac TypedBatch.runCells s mem es z mz) :
      ∃ gs v mv, Runs pub mac FiniteScalarBatch.code z mz gs v mv ∧ Within X.scalarCost (TeamScales.width n (1/2)) (n^25) gs ∧
        weight pub (library F codec) (terminals F codec) fuel FiniteScalarBatch.code z gs = X.outputs.prod ∧
        ∀ fs u mu, Runs pub mac FiniteScalarBatch.code z mz fs u mu → fs=gs := by
    obtain ⟨_,dispatch⟩ := decompose r
    have preserved : CellDispatch.Frame.ofMemory pub after = f := ctrl.survives.1
    have sp : (CellDispatch.Frame.ofMemory pub after).base+3*(CellDispatch.Frame.ofMemory pub after).count ≤ 2^w := by rw [preserved]; exact froom
    obtain ⟨_,_,_,_,_,rfl⟩ := CellDispatch.directory_decode (by omega) sp dispatch
    obtain ⟨gs,v,run,small,_,reads,clean,unique⟩ := FiniteScalarBatch.prepared_field F (CompactMachine.siteLibrary codec.driver)
      (fun _ => signedReturn) pub z mem X.layout X.publicMem X.rows X.digits X.claim h.pointer h.fields h.width h.countWord h.room
      h.arenas h.control h.tails h.ids h.stored h.data h.bank h.tail h.stream h.scalarClock h.placed.cap
    refine ⟨gs,v,_,run,small,?_,fun fs u mu q => (unique fs u mu q).1⟩
    apply scalar_weight pub _ _ _ run X.outputs _ (fun e he => (clean e he).2)
    simpa only [Inputs.outputs,Inputs.count,List.map_map,Function.comp_def] using reads
  obtain ⟨paths,passes,limits,val⟩ := continue_histories pub (library F codec) (terminals F codec) fuel TypedBatch.runCells FiniteScalarBatch.code s mem old
    (X.validatorCost pub mem) X.scalarCost (TeamScales.width n (1/2)) (n^25) X.outputs.prod admit budget same suffix
  refine ⟨paths,?_,limits,?_⟩
  · intro bits es
    exact (Code.execute_iff_runs (by decide : code.withoutAccept=true)).trans (and_congr_left fun _ => (passes es).symm)
  · unfold code
    rw [val]
    apply congrArg (· * X.outputs.prod)
    calc
      _ = ∑ es ∈ old, ((pathWeight es : ℤ) : F) := by
        apply Finset.sum_congr rfl
        intro es he
        obtain ⟨_,_,r⟩ := (admit es).mp he
        exact old_weight pub (CompactMachine.siteLibrary codec.driver) fuel r (by decide)
      _ = ((∑ es ∈ old, pathWeight es : ℤ) : F) := by simp only [Int.cast_sum]
      _ = _ := congrArg (fun z : ℤ => (z:F)) ival

/-- The contiguous-format specialization of the complete chronological field stage. -/
theorem prepared_value (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (n : ℕ) (h : Prepared X pub mem n) :
    let fuel := CompactMachine.nativeClock n
    let mac := TeamSiteEvents.macros (library F) fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bits es, execute (code.program.fetch pub mac) ⟨0,s⟩ mem bits = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bits) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub (library F) (terminals F) fuel code s es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod :=
  prepared_value_for X .dense pub s mem n h

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorBatchRow

/-! # Physical operands and publication for one genuine owned RLE task row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The three frame operands and seven indirect controls read by the native entry. -/
structure Layout.Loaded (l : Layout) (m : ℕ → ℕ) : Prop where
  count : m (l.frame+90)=l.count
  tasks : m (l.frame+89)=l.tasks
  control : m (l.frame+92)=l.control
  six : m (l.control+17)=l.six
  pairs : m (l.control+31)=l.pairs
  triples : m (l.control+32)=l.triples
  compact : m (l.control+34)=l.compact
  stride : m (l.control+35)=l.stride
  counts : m (l.control+36)=l.counts

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0349 (controlWord)

set_option maxRecDepth 6000 in
/-- Load the installed public controls, including the actual returned owned count. -/
theorem setup_run (s : Bank w) (m : Memory w) (l : Layout) (fp : (pub 0).val=l.frame)
    (loaded : l.Loaded (readings m)) (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ l.Ready 0 (readings t) := by
  obtain ⟨count,table,ctl,six,pairs,triples,compressed,stride,counts⟩ := loaded
  change readings pub 0=l.frame at fp
  have positive : w≠0 := by rintro rfl; simp at frame
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,controlWord,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,fp,ctl,positive]
    omega
  obtain ⟨es,t,run,hc,regs⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨_,_,run,hc,?_⟩
  simp (config := {decide := true}) [Layout.Ready,regs,setup,controlWord,readFrame,Code.block,Code.evalNat,
    addressOp,fp,ctl,count,table,six,pairs,triples,compressed,stride,counts]

set_option maxRecDepth 6000 in
/-- Read the global cell ID, true pair-directory endpoints, dense supplied extent
and report tail from the two physical source tables. -/
theorem readOwned_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (input : o.Stored l i (readings m)) (room : o.Fits l i w) :
    ∃ es t, Runs pub mac readOwned s m es t m ∧ traceCost es ≤ readOwned.slots ∧ o.Ready l i (readings t) := by
  obtain ⟨count,tasks,six,pairs,triples,compact,stride,counts,cursor,one⟩ := ready
  obtain ⟨number,width,base,size,start,spans⟩ := input
  obtain ⟨constants,header,task,pair,ends,tail,output,counter,advance⟩ := room
  unfold Owned.dest at output
  have endEq : l.triples+o.first*3+o.field.spans.length*3=l.triples+3*(o.first+o.field.spans.length) := by ring
  have safe : readOwned.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readOwned,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      tasks,six,pairs,triples,compact,stride,counts,cursor,one,Nat.mul_comm i 6,Nat.mul_comm i 7,
      number,width,base,size,start,spans,Nat.mul_comm o.global 2,Nat.mul_comm o.first 3,
      Nat.mul_comm o.field.spans.length 3]
    omega
  obtain ⟨es,t,run,hc,regs⟩ := readOwned.runReadOnly pub mac m s safe
  refine ⟨_,_,run,hc,?_⟩
  simp (config := {decide := true}) [Owned.Ready,Layout.Ready,Owned.dest,regs,readOwned,Code.block,Code.evalNat,addressOp,
    count,tasks,six,pairs,triples,compact,stride,counts,cursor,one,Nat.mul_comm i 6,Nat.mul_comm i 7,
    number,width,base,size,start,spans,Nat.mul_comm o.global 2,Nat.mul_comm o.first 3,
    Nat.mul_comm o.field.spans.length 3,Nat.mul_add]
  omega

set_option maxRecDepth 6000 in
/-- Both compact task fields and the true encoded count are published. -/
theorem publish_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (task : readings s 49=l.tasks+7*i+2)
    (dest : readings s 51=o.dest l) (counter : readings s 52=l.counts+o.global)
    (cursor : readings s 20=o.dest l+o.field.bytes.length) (room : o.Fits l i w) :
    BoundedRun pub mac publish s m publish.slots (fun z =>
      l.Ready (i+1) z.reg ∧ z.mem=Function.update (Function.update (Function.update (readings m)
        (l.tasks+7*i+2) (o.dest l)) (l.tasks+7*i+3) o.field.bytes.length) (l.counts+o.global) o.field.bytes.length) := by
  obtain ⟨count,tasks,six,pairs,triples,compact,stride,counts,index,one⟩ := ready
  have taskFit := room.task
  have inc := room.advance
  have safe : publish.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [publish,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      NatState.ofWords,addressOp,addressOpFits,task,cursor,dest,index,one]
    omega
  apply (publish.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  simp (config := {decide := true}) [Layout.Ready,publish,Code.block,Code.fixedEval,Code.evalNat,
    NatState.ofWords,addressOp,count,tasks,six,pairs,triples,compact,stride,counts,index,one,task,cursor,dest,counter]

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleRoutingReturn

/-! # Returning bundle-header and routing words from one shared geometry execution

The two stable-sort banks follow the ordinary routing and private-placement columns.
Further geometry output can follow them, retaining its original validity wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA ParseBatchSort PackedHistogram CellPacketGeometry CellAddressCircuit
open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} [Fintype σ] {s m n d k w J A o b u W : ℕ} (banks : CellBanks.Layout)
variable (F : Fields s m n banks.cells d k w σ)

/-- The two dense sort banks for the true original site rows, with no extra native calls. -/
noncomputable def headerBanks (b : ℕ) (old : Fin J → Fin s) (desc gap : ℕ)
    (shape : Fin J → Shape) (valid : Frame σ Unit) : Frame σ (Fin (2^b+2^b) × Fin w) :=
  (geometry (source banks.cells b (geometryHeaders F old desc (bankConfig banks gap valid) shape))).select Sum.inl

/-- Append the rest of the required geometry result after the header words. -/
noncomputable def withHeaderBanks (b : ℕ) (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rest : Frame σ (Outputs o w)) : Frame σ (Outputs ((2^b+2^b)+o) w) :=
  GeometryOutput.prepend (headerBanks banks F b old desc gap shape valid) rest

/-- The true geometry interpreter writes the routing rows, both header-sort banks,
and any additional public outputs to distinct consecutive intervals in its own RAM. -/
theorem routing_return (old : Fin J → Fin s) (ports : Fin A → Fin n) (desc gap : ℕ)
    (shape : Fin J → Shape) (valid : Frame σ Unit) (rest : Frame σ (Outputs o w))
    (hk : k ≤ w) (width : w ≤ W) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s₀ : RoutingISA.Bank W) (m₀ : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    let suff := withHeaderBanks banks F b old desc gap shape valid rest
    let t := compile (RoutingOutputs.full F hk old ports suff) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let dest := l.dest+m*3+RoutingOutputs.count m banks.cells J A
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m₀ f st L P l base start src t x →
    rest.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s₀ m₀ es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(RoutingOutputs.count m banks.cells J A+((2^b+2^b)+o))) w ∧
      RoutingOutputs.Image F old ports input l.dest (readings mz) ∧
      (∀ i : Fin (2^b+2^b), readings mz (dest+i.val) =
        value (fun j => (geometry (source banks.cells b up)).eval input (.inl (i,j)))) ∧
      (∀ i : Fin o, mz (dest+(2^b+2^b)+i.val) = word W (value (fun j => rest.eval input (.inl (i,j))))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m₀ addr := by
  intro up suff t input dest place physical accepted
  have pass : suff.eval input (.inr ()) = true := (GeometryOutput.prepend_valid ..).trans accepted
  obtain ⟨es,z,mz,run,ticks,image,out,keep⟩ := RoutingOutputs.export_runs F hk width old ports suff pins x pub mac
    s₀ m₀ f st L P l base start src fit space place physical pass
  refine ⟨es,z,mz,run,ticks,image,fun i => ?_,fun i => ?_,keep⟩
  · have result := congrArg Fin.val (out (i.castAdd o))
    simp only [suff,withHeaderBanks,GeometryOutput.prepend_first,Fin.val_castAdd,headerBanks,Frame.select_eval] at result
    exact result.trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width)))
  · simpa only [suff,withHeaderBanks,GeometryOutput.prepend_rest,Fin.val_natAdd,dest,Nat.add_assoc] using
      out (Fin.natAdd (2^b+2^b) i)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end
