module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0459B
public import OAI.Computability.BorderVNP.PlaneProof.S0458
public import OAI.Computability.BorderVNP.PlaneProof.S0257
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0402
public import OAI.Computability.BorderVNP.PlaneProof.S0457B
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0214

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalActualPacketCost

/-! # Gate and output cost of the physically retained chronological packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
open CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.History CellPacketGeometry.History.Native
open Packing.Inherited.FrozenTape CellSparse.Packet

variable {I X Y Move H Row₀ Payload₀ Row₁ Payload₁ Field Orig : Type} [Fintype I] [Fintype X] [Fintype Y]
  [Fintype Move] [Fintype H] [Fintype Row₀] [Fintype Payload₀] [Fintype Row₁] [Fintype Payload₁] [Fintype Field]
  {q d V E C b w L R n J v reserve a cap k dh dt qa : ℕ}
  (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C≤2^b)
  (p : Params) (vf : V≤2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)
  (hb : b≤w) (old : Fin J → Fin V) (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w))
  (read : RouteRows.Pins Move q (d+1) V E w → Y) (controls : Fin v → Fin (2^w))
  (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) H)
  (F : Feeds ((Wires Move q d V E w b ⊕ Bool) ⊕ H) Row₀ Payload₀ Row₁ Payload₁ Field a dh dt k w)
  (S : Schema Row₀ Payload₀) (T : Schema Row₁ Payload₁) (boxes : Fin a → List (Source.Box Orig))
  (sh : ∀ r, (S.tags r).length≤cap) (th : ∀ r, (T.tags r).length≤cap)
  (priv : Fin (C+1) → Field) (rep : Fin (C+1) → List (List Field)) (hd : dh≤qa) (ht : dt≤qa)
  (room : a<2^qa) (croom : C<2^k) (hs : ∀ r, S.width r≤w) (hl : ∀ r, T.width r≤w)
  (base : Fin (roster a S T).length → Fin (C+1)) (pointer : Orig → (template S T boxes sh th priv rep).Fields)
  (pad : (roster a S T).length < 2^qa) (dest header : ℕ)

local notation3 (prettyPrint := false) "template₀" => template S T boxes sh th priv rep
local notation3 (prettyPrint := false) "packet₀" => F.ordered S T boxes sh th priv rep hd ht room croom hs hl base pointer pad dest header
local notation3 "cables" => E+p.slots
local notation3 "sites" => (p.R+1)*p.sites
local notation3 (prettyPrint := false) "src₀" => boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
local notation3 (prettyPrint := false) "B₀" => FieldExport.fields (TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width) p name

omit [Fintype I] in
/-- Count every gate of the returned native terminal frame and every emitted
word bit. The four actual chronological producers, current auxiliary source,
and retained pin frame enter the shared term once. Their packet data include
the entire final binding table and signed report metadata. -/
theorem retainedFeed_bits (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b≤L ∧ w≤L ∧ Nat.clog 2 R≤L)
    (wk : k≤L) (wa : qa≤L) (wp : (template₀).publicDepth≤L) (wd : (template₀).chunkDepth≤L)
    (wb : (template₀).recordDepth≤L) (wh : Nat.clog 2 ((roster a S T).length+(C+1))≤L)
    (wl : Nat.clog 2 ((a+1)+(roster a S T).length)≤L) :
    let o := Total (template₀).publicDepth (template₀).chunkDepth
    let out := cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+o)))
    let emit := Retained.emitter B₀ hb old id (Retained.privateControls B₀ old controls packet₀) (withSewnFields src₀) keep
    let shared := aux.size+keep.size+F.history.size+F.binding.size+F.table.size+F.field.size
    emit.size+out*w ≤ shared+(20000*R+16008000*sourceVolume S T boxes rep+v)*(L+1)^3 := by
  intro o out emit shared
  have packet := F.ordered_cubic S T boxes sh th priv rep hd ht room croom hs hl base pointer pad dest header L
    wk widths.2.1 wa wp wd wb wh wl
  have full := retainedPacket_bits enum number cf p vf host width name hb old aux read controls keep packet₀ rows key widths
  have count : o≤1280*sourceVolume S T boxes rep := (template₀).output_linear.trans
    ((Nat.mul_le_mul_left 20 (publicVolume_le_source S T boxes sh th priv rep)).trans_eq (by ring))
  have wide : w≤(L+1)^3 := widths.2.1.trans (by nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)])
  have bits := Nat.mul_le_mul (Nat.add_le_add_left count (3*R+v)) wide
  have positive : 4≤4*R*(L+1)^3 := by
    have hr : 1≤R := by omega
    have hL : 1≤(L+1)^3 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    exact (by decide : 4≤4*1*1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hL)
  change emit.size+out*w ≤ aux.size+keep.size+(packet₀).size+16000*R*(L+1)^3+4+(3*R+v+o)*w at full
  change (packet₀).size ≤ F.history.size+F.binding.size+F.table.size+F.field.size+
    16006010*sourceVolume S T boxes rep*(L+1)^3 at packet
  dsimp only [shared]
  simp only [Nat.add_mul,Nat.mul_assoc] at bits positive full packet ⊢
  omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomDirectories

/-! # The five selected geometry addresses as actual output columns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open CellPacketGeometry

/-- Read addresses in the joint private-packet geometry and the marked
bundle sort. The former starts after both banks of the public-word sort.
The latter starts after the 37 scalar controls and their preceding
additional output columns. -/
def GeometryDirectories.published (wordBase publicBits descriptorBits cells chunks
    control preceding bundleBits : ℕ) : GeometryDirectories where
  sorted := descriptorBank wordBase publicBits
  padded := 2^descriptorBits
  stops := cells+3*chunks
  bundlePayload := control+37+preceding
  bundleInverse := control+37+preceding+2^bundleBits

/-- The actual first and exclusive-stop ordinals used by the primary
task builder are the two markers of this same descriptor-sort section. -/
theorem GeometryDirectories.published_markers {cells chunks d : ℕ}
    (wordBase publicBits control preceding bundleBits : ℕ) (c : Fin cells)
    (fit : cells+(Schema.coords chunks).length+cells≤2^d) :
    let g := GeometryDirectories.published wordBase publicBits d cells chunks control preceding bundleBits
    g.sorted+g.padded+c.val=descriptorBank wordBase publicBits+2^d+(Markers.start fit c).val ∧
    g.sorted+g.padded+(g.stops+c.val)=descriptorBank wordBase publicBits+2^d+(Markers.stop fit c).val ∧
      g.stops+cells≤g.padded := by
  rw [Schema.coords_length] at fit
  simp only [published,Markers.start,Markers.stop,Schema.coords_length,fit,and_self]

/-- Both read bases of the native six-word retained-bundle directory are
the physically emitted payload and inverse banks. -/
theorem GeometryDirectories.published_bundle (wordBase publicBits descriptorBits cells chunks
    control preceding bundleBits : ℕ) :
    let g := GeometryDirectories.published wordBase publicBits descriptorBits cells chunks control preceding bundleBits
    g.bundlePayload=control+37+preceding ∧ g.bundleInverse=g.bundlePayload+2^bundleBits := ⟨rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySignedPublished

/-! # Published signed pointers and cell-local received source metadata

The original payload appears at its emitted pointer in the particular receiving
cell identified by the actual original roster. Between delivery and the typed
task builder only the addressed header and used body of a selected original
need survive, together with the three public source intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Crossing Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellAddressCircuit SiteWords LiveWords ParseBatchSort RoutingISA RoutingISA.CellPacket VPVNP.BurstRAM

section Signed

variable {a m n C d k w entries g digits s p q dest H : ℕ} {σ I Orig : Type} [Fintype σ]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box Orig)) (entry : Fin entries → Fin a)
variable (arena stride gap desc : ℕ) (x : σ → Bool)
variable (T : Template (FinalReports.Spare.Field C g digits (Fin entries)) I (Fin entries) s (C+1))
variable (fields : Fin s → I → ℕ) (G : SiteWords.Directory (Fin s) (Fin entries) (C+1)) (mem : ℕ → ℕ)

local notation3 "signedArgs" => fun e => value (fun b => (SignedFields.frame F boxes entry arena stride gap desc g digits).eval x (e,b))
local notation3 "emittedSlot" => fun j : Fin entries => (signedArgs) (.inr j)
local notation3 "ptr" => fun j : Fin entries => (Sum.inl (Sum.inr j) : T.Fields)

/-- Every real cell's preserved public intervals have descriptors addressed
by the signed circuit's original pointer fields. The section bounds come from
the actual published marker columns. -/
theorem Published.signedCells (h : Published G p q dest H ptr (T.arguments signedArgs fields) mem) (fs : Fin entries → List Factor) :
    ∃ hf : (C+1)+G.words.length+(C+1)≤2^p,
    ∃ hs : (C+1)+(CellPacketGeometry.Schema.coords (G.referenceRows ptr).length).length+(C+1)≤2^q,
    ∀ c : Fin C, ∀ ext scratch burst external,
      let words := sectionRange mem dest (Markers.start hf c.castSucc) (Markers.stop hf c.castSucc)
      let table := sectionRange mem (descriptorBank dest p) (Markers.start hs c.castSucc) (Markers.stop hs c.castSucc)
      let placed := G.placed c.castSucc H emittedSlot fs words.1 table.1 ext scratch burst external
      let geom := words.1+((Supplement.prefixParts placed).flatMap Part.publicBuffer).length
      CellMemory placed geom (descriptorBank dest p+mem (descriptorBank dest p+(2^q+(Markers.stop hs c.castSucc).val))) mem := by
  obtain ⟨hf,hs,all⟩ := h.cells emittedSlot fs (fun _ => rfl)
  exact ⟨hf,hs,fun c => all c.castSucc⟩

end Signed

private theorem prefix_original {O : Type} (p : Placed O) (j : O) :
    Part.original j∈Supplement.prefixParts p ↔ j∈p.boxes.filterMap Sum.getRight? := by
  simp only [Supplement.prefixParts,List.mem_cons,reduceCtorEq,false_or,List.mem_map,List.mem_filterMap]
  constructor
  · rintro ⟨b,hb,h⟩
    rcases b with fs|i
    · exact nomatch h
    · exact ⟨.inr i,hb,congrArg some (Part.original.inj h)⟩
  · rintro ⟨b,hb,h⟩
    rcases b with fs|i
    · exact nomatch h
    · exact ⟨.inr i,hb,congrArg Part.original (Option.some.inj h)⟩

section Received

variable {a C cap d t J w description : ℕ} {R B U V E : Type}
variable (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (entry : Fin J ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "G₀" => directory S L (originalBoxes entry known) sh lh priv rep args x y cells off box

/-- An original present in this real cell's source prefix is owned by this
same cell according to the retained physical entry map. -/
theorem originalPrefix_receiver (c : Fin C) (p : Placed (Fin J)) (hb : p.boxes=(G₀).cellBoxes c.castSucc)
    (j : Fin J) (selected : Part.original j∈Supplement.prefixParts p) : cells (entry j)=c := by
  apply (originalDelivery_mem S L entry known sh lh priv rep args x y cells off box c j).mp
  rw [←hb]
  exact (prefix_original p j).mp selected

/-- Transport the real receiving cell's literal to the memory checkpoint read
by the task builder. Only meaningful bytes of selected descriptions are read. -/
theorem delivered_at_checkpoint (c : Fin C) (p : Placed (Fin J)) (hb : p.boxes=(G₀).cellBoxes c.castSucc)
    (received : Fin C → Memory w) (m : Memory w)
    (receipt : ∀ j, Delivered (description:=description) (readings (received (cells (entry j)))) (p.slot j) p.headerWidth (p.factors j))
    (kept : ∀ j, Part.original j∈Supplement.prefixParts p → ∀ b : Fin description, b.val<(siteData p.headerWidth (p.factors j)).length →
      readings m (p.slot j+b.val)=readings (received c) (p.slot j+b.val))
    (j : Fin J) (selected : Part.original j∈Supplement.prefixParts p) :
    Delivered (description:=description) (readings m) (p.slot j) p.headerWidth (p.factors j) := by
  have h := receipt j
  rw [originalPrefix_receiver S L entry known sh lh priv rep args x y cells off box c p hb j selected] at h
  exact fun b used => (kept j selected b used).trans (h b used)

/-- Published geometry and the genuine per-owner received bytes provide the
three public source sections and private opaque chunks read from the same
post-builder memory. All preservation is restricted to those sections. -/
theorem CellMemory.metadata_received (c : Fin C) (owned : Supplement.Batch.Owned (Fin J))
    (hb : owned.placed.boxes=(G₀).cellBoxes c.castSucc) {exclusive : ℕ} {origin : ℕ → ℕ}
    (pub : CellMemory owned.placed owned.geometry exclusive origin) (received : Fin C → Memory w) (m : Memory w)
    (receipt : ∀ j, Delivered (description:=description) (readings (received (cells (entry j))))
      (owned.placed.slot j) owned.placed.headerWidth (owned.placed.factors j))
    (kept : ∀ j, Part.original j∈Supplement.prefixParts owned.placed → ∀ b : Fin description,
      b.val<(siteData owned.placed.headerWidth (owned.placed.factors j)).length →
      readings m (owned.placed.slot j+b.val)=readings (received c) (owned.placed.slot j+b.val))
    (descKept : ∀ i : Fin (descriptors (Supplement.prefixChunks owned.placed)).length,
      readings m (owned.placed.descriptorBase+i.val)=origin (owned.placed.descriptorBase+i.val))
    (pubKept : ∀ i : Fin ((Supplement.prefixParts owned.placed).flatMap Part.publicBuffer).length,
      readings m (owned.placed.publicBase+i.val)=origin (owned.placed.publicBase+i.val))
    (geomKept : ∀ i : Fin (fieldList record owned.placed.rows++fieldList vector owned.placed.reports).length,
      readings m (owned.geometry+i.val)=origin (owned.geometry+i.val))
    (room : ∀ j, owned.placed.headerWidth+(boxBody (owned.placed.factors j)).length≤description)
    (fits : ∀ j, (boxBody (owned.placed.factors j)).length<2^owned.placed.headerWidth)
    (extra : WordsAt (readings m) owned.layout.supplement (owned.extra.flatMap record)) :
    Supplement.Batch.Original owned.metadata owned.layout owned.geometry owned.extra m :=
  pub.metadata owned m descKept pubKept geomKept
    (delivered_at_checkpoint S L entry known sh lh priv rep args x y cells off box c owned.placed hb received m receipt kept)
    room fits extra

end Received
end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedProgramMass

/-! # The scaled immutable program mass in the chosen diagonal schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Any fixed charge per physical node is absorbed by the strict exponent gap of the original parse bound. -/
theorem eventually_scaled_seed_mass {α τ : ℝ} (ha : 0<α) (small : α<1/1000)
    (ht : 0<τ) (tiny : τ<α/100) {C : ℕ} (factorPos : 1≤C) (growth : τ*Real.logb 2 C ≤ 2*α)
    (q degree headerFactor c : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ r depth : ℕ, 1≤r →
      let V := GridHosts.tileCount q depth
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q)<V →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let M := C^T*baseMass degree cap H b dB
      c*M ≤ TeamScales.width n (1/5) := by
  let β := 1/10+τ/5
  let A := seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  have sizes := eventually_seed_stored_of_parse ht (by linarith) q degree headerFactor
  have mass := eventually_le_rounded_width (show 2*α+α+β < 1/5 by dsimp [β]; linarith)
    (by norm_num) (by norm_num : (0:ℝ)<1) ((c:ℝ)*A)
  filter_upwards [sizes,mass,eventually_ge_atTop 1] with n nsize nm hn
  intro r d hr V hv large parse H cap dB b T M
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hC : 1≤(C:ℝ) := by exact_mod_cast factorPos
  have hfactor : ((C^T:ℕ):ℝ) ≤ (n:ℝ)^(2*α) := by exact_mod_cast epoch_growth_le hC hn ht.le growth
  have hb : (b:ℝ)≤(n:ℝ)^α := Nat.floor_le (by positivity)
  have one : 0<b := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have store : 1+H+dB ≤ (n:ℝ)^β := (nsize r d hr hv large parse).2
  have raw := (baseMass_scale n r q d degree b dB one).2
  have data : (baseMass degree cap H b dB:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast raw
  have factor' : (C:ℝ)^T ≤ (n:ℝ)^(2*α) := by exact_mod_cast hfactor
  apply (Nat.cast_le (α:=ℝ)).mp
  dsimp only [M]
  push_cast
  calc
    _ ≤ (c:ℝ)*((n:ℝ)^(2*α)*((A:ℝ)*(n:ℝ)^α*(n:ℝ)^β)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul factor' (data.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) store (by positivity) (by positivity))) (by positivity) (by positivity)
    _ = ((c:ℝ)*A:ℝ)*(n:ℝ)^(2*α+α+β) := by rw [Real.rpow_add hn0 (2*α+α) β,Real.rpow_add hn0 (2*α) α]; ring
    _ ≤ _ := by simpa only [one_mul] using nm

end Packing.DeckGrid

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
open PackedHistoryCircuit.Normalized.SelectedSchedule

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- One common length threshold pays all staged rows and their guards at the actual
cover level, for the prescribed replication count and true privately stored seed. -/
theorem JointSchedule.eventually_signed_program_mass (b : JointSchedule.{u} s E deg Q A B j) (header c : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      c*(S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d (TeamScales.width n s.α) header) ≤
        TeamScales.width n (1/5) := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have rate : (s.τ:ℝ)*Real.logb 2 S.publicProgramFactor ≤ 2*(s.α:ℝ) := (calibrated_program_rate S s).trans (by linarith)
  have caps := eventually_scaled_seed_mass α0 s.alpha_small τ0 s.tau_small positive rate q (Fintype.card (Direction q)) header c
  filter_upwards [b.eventually_lengths 0,caps,eventually_ge_atTop 1] with n h room hn
  intro r d
  have hr : 1 ≤ r := stretch_one ..
  let start := CoverScale.initialDepth (Cube D) r n
  have hstart : 1 ≤ start := Nat.succ_pos _
  have hd : d+1=start := by dsimp only [d,start] at *; omega
  have tile : GridHosts.tileCount q d = CoverScale.sites (Cube D) start := by
    rw [←hd]
    simp only [q,GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fac : CoverScale.factor (Fin q) = CoverScale.factor (Cube D) := by
    simp only [q,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]
  have raw := room r d hr
  exact raw (tile ▸ h.cover.2.2.2.1)
    (by rw [fac,tile]; exact h.cover.2.2.1) h.parse

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSewnCellLoads

/-! # The two per-cell record thresholds on the selected signed seed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {n r d T copies headerFactor Q R : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "g₀" => GridHosts.inputBlockWidth r n axes d
local notation "seedBits" => fun _ : Fin tiles => copies*g₀
local notation "admit" => Boundary.Good (S := S) (start := d+1) (bits := seedBits)
  (shape := boundaryShape S (d+1)) (w := 60*logWidth r n) (boundaryBudget S (initialMass (D := D) n r d copies headerFactor))
local notation "degree" => Fintype.card (DeckGrid.Direction axes)
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- On every reachable signed branch, the public records and expanded work of its wired
birth metadata meet the two prescribed thresholds on each final reduced tile after sewing. -/
def SewnCellLoads (count : (fan S)^T*copies = R+1) (ell : ℕ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge)
    (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D axes d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ q : (packHistory bottom M.epoch T).Index, ∀ tile : Cube D → Deck (depth S (d+1) T+1),
    let output := ((packHistory bottom M.epoch T).term q).val
    let data := Boundary.seedBirthFields W pos tag sites edges ports copies dB
    let records := fun ex => M.historyFields bottom (data ex) T q
    let sewn := enrichedSewnLayout G axes d order pos count M bottom rfl q
    let load := fun ex => localRecords sewn ex (records ex).prior (records ex).payload
      (fun v => reduceMove (depth S (d+1) T) (output.route.origin v) = tile)
    load false ≤ TeamScales.width n (1/100) ∧ load true ≤ TeamScales.width n (1/5)

/-- The two numerical bounds on the common batch apply to the actual initialized wired
program, its own private descriptors and the terminal obtained from that same word assignment. -/
theorem sewnCellLoads_of_seedStorage {α : ℝ} (count : (fan S)^T*copies = R+1) (ell : ℕ)
    (positive : 0 < g₀) (small : g₀ ≤ ell)
    (storage : SeedStorage axes n r d copies T (fan S) S.recordFactor headerFactor α) :
    plan.SewnCellLoads count ell := by
  intro t pins inner Edge finite G order pos g len state W tag ns ne np sites edges ports table words ready
    bottom M q tile output data records sewn load
  let channels := (groupedGridRows G axes d order pos copies).edge
  let groups := (Equiv.refl (Fin tiles)).toEmbedding
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  exact enrichedSewn_seedThresholds G axes d order pos count M bottom rfl W tag sites edges ports
    channels groups dB coord (Boundary.seed_origin S G d order pos copies table) positive small
    storage.1 storage.2.1 q tile

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Shortening Packing DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The row-major team enumeration and the occupied exterior blocks of the
selected grid fit the very same physical link for every later wiring. -/
theorem JointSchedule.eventually_signed_grid (b : JointSchedule.{u} s E deg Q A B j) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := TeamScales.width n s.α
    let R := b.physical.teamsPred n
    (fan S)^T*copies = R+1 ∧ 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ∧
      GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ b.physical.link n := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have fields := eventually_block_fields (Cube D) hα s.alpha_small hτ.le s.tau_small (epochCopies_pos S) s.copy_rate
  filter_upwards [fields,eventually_ge_atTop 1] with n bounds hn
  intro r d T copies R
  have hr : 1 ≤ r := stretch_one ..
  have count : (fan S)^T*copies = R+1 := (Nat.mul_comm ..).trans (b.sizes hn).1.symm
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have pos : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]
    omega
  have tile : GridHosts.tileCount (Fintype.card (Cube D)) d = CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n) := by
    rw [←hd]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fit := bounds r hr (r*n) (Nat.mul_pos hr hn) le_rfl
  rw [←tile] at fit
  exact ⟨count,fit.1,fit.2.2.2⟩

/-- On the same stretched processor sequence and selected depth, the word-block bounds
and both sewn record thresholds hold before the private witness or branch is chosen. -/
theorem JointSchedule.eventually_signedSewnCellLoads (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := TeamScales.width n s.α
    let R := b.physical.teamsPred n
    ∀ work : ℕ, ∀ plan : SeedPlan S n r d T copies header work,
      ∃ count : (fan S)^T*copies = R+1, plan.SewnCellLoads count (b.physical.link n) := by
  filter_upwards [b.eventually_geometricSeedStorage header,b.eventually_signed_grid] with n store grid
  intro r d T copies R work plan
  exact ⟨grid.1,plan.sewnCellLoads_of_seedStorage grid.1 _ grid.2.1 grid.2.2 store⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
