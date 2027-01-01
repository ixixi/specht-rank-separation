module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0439
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0175
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0438B
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0440
public import OAI.Computability.BorderVNP.PlaneProof.S0409

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderSources

/-! # The residue-reader controls and both bit indices on physical startup paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalResidueRAM TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots Pins

variable {w : ℕ}

private theorem word_of_value (x : Word w) {v : ℕ} (hx : x.val=v) : x=word w v := by
  subst v
  exact Fin.ext (by simp [word])

/-- The real booted packet and the actual ordinary entry pointer supply
exactly the four word operands consumed by the final reader. -/
theorem boot_controls {d : ℕ} {L : Pins.Layout} {F : ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w d} {pub : Arg → Word w}
    {hdr : List Bool} {st : Bank w} {m : Memory w} (loaded : BootHeaderState F f A p pub hdr st m)
    {start : ℕ} (operand : pub 20=word w start) :
    packFrame pub m A.dst start p.entry.length := by
  obtain ⟨hd,hc,hw⟩ := loaded.frame.extension
  exact ⟨word_of_value _ hd,(loaded.core 19).trans operand,word_of_value _ hc,word_of_value _ hw⟩

/-- Pointwise survival of the four scalar reads and all genuine packed bits
transports the actual staged circuit and its operands to the final memory. -/
theorem reader_packet_after {d : ℕ} {L : Pins.Layout} {F : ProcessorFields L} {f : BroadcastFrame}
    {A : AdviceLayout} {p : ReferencePacket w d} {pub : Arg → Word w} {hdr : List Bool} {st : Bank w}
    {boot out : Memory w} (loaded : BootHeaderState F f A p pub hdr st boot)
    {start : ℕ} (operand : pub 20=word w start)
    (fields : ∀ k ∈ ([19,28,29,30] : List ℕ), out ((pub 0).val+k) = boot ((pub 0).val+k))
    (bytes : ∀ j < p.entry.length*w, out (A.dst+j)=boot (A.dst+j)) :
    packFrame pub out A.dst start p.entry.length ∧
      DiagonalTallyBits.WordsAt out A.dst (p.entry.map wordBits) := by
  obtain ⟨hd,hs,hc,hw⟩ := boot_controls loaded operand
  refine ⟨⟨(fields 28 (by decide)).trans hd,(fields 19 (by decide)).trans hs,
    (fields 29 (by decide)).trans hc,(fields 30 (by decide)).trans hw⟩,?_⟩
  apply DiagonalTallyBits.words_congr boot out A.dst w (p.entry.map wordBits) loaded.entry
  · intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact length_wordBits v
  · intro j low high
    rw [List.length_map] at high
    have eq : A.dst+(j-A.dst)=j := by omega
    simpa only [eq] using bytes (j-A.dst) (by omega)

/-- Every physical return of the lead team's index preparation on its observed
guess tape contains both the guessed row and the independent live column. -/
theorem lead_pin_words {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (pin guess : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w)
    (physical : (G.processorFields 0 pin ext ibase hbase starbase).ContainsInput m)
    (frame : Frame (G.pinLayout 0 ibase hbase starbase) (readings pub) (readings m))
    (hframe : readings pub 0+24 < 2^w) (hs : (G.pinLayout 0 ibase hbase starbase).stride < 2^w)
    (hc : r*(G.program.length+t)<2^w) (room : d≤r*(G.program.length+t))
    (fit : LoopFits w (G.pinLayout 0 ibase hbase starbase))
    (sep : Separated (G.pinLayout 0 ibase hbase starbase))
    (actual : Pins.Return pub mac s m) (guessed : actual.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess) :
    (∀ j, actual.val.2.2 (ibase+j.val)=wordBit w (guess j)) ∧
      (∀ j, actual.val.2.2 (hbase+j.val)=wordBit w (pin j)) := by
  obtain ⟨es,z,mz,run,_,choices,sub,col⟩ := G.preparePinIndices 0 pin guess ext ibase hbase starbase
    pub mac m s physical frame hframe hs hc room fit sep
  let a : Pins.Return pub mac s m := ⟨⟨es,z,mz⟩,run⟩
  have same : actual=a := Pins.return_eq_of_stream (u:=[]) (v:=[]) (by
    change actual.val.1.flatMap TeamRAM.Event.choices++[] = es.flatMap TeamRAM.Event.choices++[]
    simpa only [List.append_nil,guessed,ite_true] using choices.symm)
  rw [same]
  refine ⟨fun j ↦ ?_,fun j ↦ col rfl j⟩
  simpa [a,liveBit,j.isLt,wordBit,TeamTapeInputEmit.word] using sub j.val (j.isLt.trans_le room)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrepSeed

/-! # Width words of the true routed verifier at the grouped seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PreparedBins TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0438B (endPin seedFit)
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} {G : Wiring teams r time pins link inner n Edge}

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*TeamScales.logWidth r n
local notation "B" => boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0
local notation "size₀" => seedSiteCapacity n r axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "data₀" => AddressCircuit.ProductSlots axes (depth S (d+1) 0+1)
local notation "header" => WorkWords.grouped tiles extent

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0))

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    [Fintype Edge] {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "birth" v => W.seedBorn position tag sites edges ports channels groups v copies

/-- The actual private program at each grouped original row, presented in the finite port
enumeration of the outer machine at its initial epoch. -/
noncomputable def seedBirthPrograms (words : O → Bool) :
    Site.Programs (seedState S G d order position copies table words).pack.layout :=
  fun v => Site.Lineage.start (birth v) (incoming_instances (seedBundle G axes d order position copies) v
    (f := Fin.fintype tiles) (g := portFintype (k := fan S) (b := 0) (P := Fin tiles)))

/-- The actual one-copy stride and incidence area are both paid by the seed's box capacity. -/
theorem seedBirthPrograms_fit (words : O → Bool) (room : copies*(2*cap) < 2^w) (v : Fin axes → Deck (d+2)) :
    ((seedBirthPrograms S order position W tag sites edges ports table words v).program).size < 2^w := by
  let N := W.seedGrouped position
  let stride := BottomReports.bottomStride (3*size₀+incoming N v) size₀
  have cap₀ : stride ≤ cap := (Nat.le_add_left _ _).trans (W.seedBorn_room position v)
  have hi : incoming N v ≤ stride := by unfold stride BottomReports.bottomStride; omega
  change copies*stride + incoming (BottomRepeat.wide N copies) v < _
  rw [incoming_wide,← Nat.mul_add]
  exact (Nat.mul_le_mul_left copies (show stride + incoming N v ≤ 2*cap by omega)).trans_lt room

/-- Starting at a ready geometric seed, the augmented frame reads its real routed birth
programs and the grouped exterior header simultaneously, on every private input. -/
theorem seedWidthFrame_reads (x : σ → Bool) (budget : ℕ → ℕ)
    (good : Good (S := S) (start := d+1) (shape := B) («w» := w) (bits := fun _ : Fin tiles => extent) budget 0
      (seedState S G d order position copies table (base.eval x)))
    (room : copies*(2*cap) < 2^w) :
    let a := seedState S G d order position copies table (base.eval x)
    WidthReads (S := S) (start := d+1) (shape := B) («w» := w) (t := 0) (bits := fun _ : Fin tiles => extent) a
      (seedBirthPrograms S order position W tag sites edges ports table (base.eval x))
        ((seedWidthFrame S plan base).eval x) ∧
      (header).Reads a.pack.layout a.rows.site (Function.Embedding.refl _) := by
  intro a
  let N := W.seedGrouped position
  let boxes := fun v => W.seedStored position tag sites edges ports channels groups v
  have hp := seed_header_reads (d := d) (copies := copies) S G order position table (base.eval x)
  have wf := (seed_widths S plan).fit
  have full (j : Fin (B 0).sites) : j ∈ Set.range a.rows.site := by
    let u := Fin.cast (congrArg Shape.sites (gridShape_zero S d)) j
    exact ⟨a.pack.layout.attach u, Fin.ext ((seedState_rows S G d order position copies table (base.eval x)).1 u)⟩
  have geo := BottomPrep.frame_geometry (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀ x
  refine ⟨⟨geo,fun b => ?_⟩,hp⟩
  let stride (v : N.Site) := BottomReports.bottomStride (3*size₀+incoming N v) size₀
  let amount (v : N.Site) := if b then copies*stride v+incoming (BottomRepeat.wide N copies) v else copies*stride v
  have fitted (v : N.Site) : copies*stride v + incoming (BottomRepeat.wide N copies) v < 2^w :=
    seedBirthPrograms_fit S order position W tag sites edges ports table (base.eval x) room v
  have h := BottomPrep.frame_covers (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀
    N a.rows.site a.rows.edge a.dummy (Function.Embedding.refl _) boxes x good.ready.names hp wf
    (fun j => iff_of_true rfl (full j))
    fitted b
  change Covers a.rows.site amount (assignedColumn b) ((seedWidthFrame S plan base).eval x) at h ⊢
  exact h

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryOutput

/-! # The physical output of the retained emitter gives the exact sorted network directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Crossing Shortening Packing Packing.Inherited FrozenTape VPVNP.VerifierNetwork ParseBatchSort
open CellSparse Packet LiveWords SiteWords Packing.BankPacket
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0435 (branchDirectory runtimeArgs runtimeFields)

/-- The two checked static marker capacities together with a real physical
forward permutation and its complete per-cell RAM image. -/
def Published {A O E : Type} {c : ℕ} (G : SiteWords.Directory A O c) (p d dest H : ℕ)
    (pointer : O → E) (arg : E → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∃ hf : c+G.words.length+c≤2^p, ∃ hs : c+(CellPacketGeometry.Schema.coords (G.referenceRows pointer).length).length+c≤2^d,
  ∃ π : Equiv.Perm (Fin (2^p)), CellPacketGeometry.Schema.Buffers G hf hs dest H
    (fun i => ((G.referenceRows pointer).get i).2) (fun i => ((G.referenceRows pointer).get i).1) arg mem π

private theorem published {A O E : Type} {c : ℕ} {G : SiteWords.Directory A O c} {p d dest H : ℕ}
    (pointer : O → E) {arg : E → ℕ} {mem : ℕ → ℕ} {hf : c+G.words.length+c≤2^p}
    {hs : c+(CellPacketGeometry.Schema.coords (G.referenceRows pointer).length).length+c≤2^d} {π : Equiv.Perm (Fin (2^p))}
    (h : CellPacketGeometry.Schema.Buffers G hf hs dest H
      (fun i => ((G.referenceRows pointer).get i).2) (fun i => ((G.referenceRows pointer).get i).1) arg mem π) :
    Published G p d dest H pointer arg mem := ⟨hf,hs,π,h⟩

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin n) (ports : P ↪ Fin p) (state : N.Site → Site)
local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "args₀" => F.arguments x
local notation3 "hist₀" => F.history.eval x
local notation3 "bind₀" => F.binding.eval x
local notation3 "G₀" => directory S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box
local notation3 "fields₀" => fun (i : Fin (roster a S L).length) => scalarArgs (cap := cap) S L hist₀ bind₀ off box ((roster a S L).get i)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (keysFit : C+1<2^k)
variable (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
variable (baseOwner : Fin (roster a S L).length → Fin (C+1))
variable (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- One true joint geometry output supplies both ordered RAM buffers of every
cell. Source arithmetic and range validity are derived from physical field,
factor and network-record bounds; no per-slot sorted-data hypotheses enter. -/
theorem Feeds.buffers (fs : Orig → List Factor)
    (historical : S.Image hist₀ (sid.trans Fin.valEmbedding) state)
    (last : L.Section bind₀ (sid.trans Fin.valEmbedding) (FinalCell.binding N cell sid edges ports state))
    (resolved : ∀ i, (boxes i).map (Source.factors fs)=FinalCell.slots sid (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (sid v) = CellAddresses.siteBase N cell (cell v) sid (fun u => (state u).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (sid v) = FinalCell.firstBox sid (fun i => (cells i).val) state v)
    (tc : ∀ i, value (fun j => F.table.eval x (i,.inl j))=(cells i).val)
    (ts : ∀ i b, value (fun j => F.table.eval x (i,.inr (b,j)))=(if b then box else off) i)
    (wide : 2^(T₀).recordDepth ≤ 2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+L.rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w)
    (reportRows : ∀ c, (rep c).length<2^w) (vectors : ∀ c r, r∈rep c → r.length<2^w)
    (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (cells i).val) N cell sid edges ports state
      c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : dest+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : H<2^w)
    (mem : ℕ → ℕ) (read : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth),
      mem (dest+i.val)=value (fun j => (F.ordered S L boxes sh lh priv rep hd ht room
        (Nat.lt_trans (Nat.lt_succ_self C) keysFit) hs hl baseOwner pointer pad dest H).eval x (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth dest H pointer ((T₀).arguments args₀ fields₀) mem := by
  let croom : C<2^k := Nat.lt_trans (Nat.lt_succ_self C) keysFit
  let up := source (cap := cap) S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
    hd ht room croom hs hl
  let keys := anchors S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w) hd ht room
  let owner := cellOf S L hist₀ bind₀ cells
  let anch := anchor (a := a) S L hist₀ bind₀
  let input := F.frame.eval x
  obtain ⟨ha,hc,ea,ef⟩ := F.bus S L x cells off box sid state _ historical last hd ht room croom hs hl tc ts
  change runtimeArgs up input = args₀ at ea
  change runtimeFields up input = fields₀ at ef
  have linked : ∀ i, owner (anch i)=owner i := anchored S L hist₀ bind₀ cells
  have dEq : branchDirectory (T₀) up input owner anch = G₀ := by
    change ((T₀).directory owner _ _).regroup anch = _
    rw [ea,ef]
    rfl
  have cnt := cell_counts_fit S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box boxRoom rowRoom
  have fit z := rowPin_fits_final S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box N cell sid edges ports state fs
    historical last resolved bitBase boxBase hs hl capRoom three limit limitRoom bounds z
  have rfit (z : (T₀).RowPin) : ((tape ((T₀).format z.1))[z.2.val]).Fits w (runtimeFields up input z.1) :=
    by rw [ef]; exact fit z
  have literals := History.literal_fits S L boxes sh lh priv rep known reportRows vectors
  have outputs (i) : mem (dest+i.val) = value (fun j => ((T₀).orderedFrame up keys baseOwner pointer pad dest H).eval input (.inl (i,j))) :=
    (read i).trans (congrArg value (funext fun j => F.ordered_eval S L boxes sh lh priv rep hd ht room croom hs hl
      baseOwner pointer pad dest H x (.inl (i,j))))
  obtain ⟨π,out⟩ := (T₀).ordered_buffers up keys baseOwner pointer pad dest H input owner anch linked wide keysFit
    ha hc (fun c => dEq.symm ▸ (cnt c).1) (fun c => dEq.symm ▸ (cnt c).2) rfit literals
    sourceRoom descRoom header (by omega) mem outputs
  have image : Published (branchDirectory (T₀) up input owner anch) (T₀).publicDepth (T₀).chunkDepth dest H pointer
      ((T₀).arguments (runtimeArgs up input) (runtimeFields up input)) mem := published pointer out
  rw [dEq,ea,ef] at image
  exact image

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
