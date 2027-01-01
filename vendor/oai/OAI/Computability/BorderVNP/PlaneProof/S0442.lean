module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0436
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part09
public import OAI.Computability.BorderVNP.PlaneProof.S0344
public import OAI.Computability.BorderVNP.PlaneProof.S0435

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenFixedInstall

/-! # The fixed schedule's cable rectangle installs the attained private program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (port : P ↪ Fin np)
    (names : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)) → ℕ)
    (position : e.Entry → ℕ) (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    {R B : Type*} (S : Schema R B) {d : ℕ} (out : FrozenTape.Pins R B d → Bool)

local notation3 (prettyPrint := false) "A" => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "oldID" => CutCircuit.denseRows (raw (fun j => (c j).val.placed)).layout (st).slot
local notation3 (prettyPrint := false) "site" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "port₁" => Parallel.nestedPorts k port (i.val+1)
local notation3 (prettyPrint := false) "edge" => outputRows e (st).input (st).label (st).perm (st).orient (0,false) q oldID (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "physical" => r.resultCableRows i c q

set_option backward.isDefEq.respectTransparency false in
/-- The one physical kernel may use the fixed edge capacity throughout. Its site
and cable numbers still install the true saved private programs. -/
theorem fixed_installed_tape (sv : V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card A))
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card A))
    (img : S.Image out ((site).trans Fin.valEmbedding)
      (roundSites e (st).input (st).label (st).perm (st).orient (0,false) q (names i) position site physical port₁
        (fun z => (old z.1 z.2).program)
        (fun v => Layer.orderedCuts (st).input oldID port₁ v e (st).label (st).perm (names i) (st).orient (0,false) q physical))) :
    S.Image out ((r.program.advance i c q).val.names.sites.trans Fin.valEmbedding)
      (fun v => (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows port names) position i c q old v).program) := by
  apply r.installed_tape i c q port names position old S out sv se
  exact round_image_cast e (st).input (st).label (st).perm (st).orient (0,false) q site site physical edge
    oldID port₁ (names i) position (fun z => (old z.1 z.2).program) S out rfl
    (congrArg (fun z => edgeCapacity e z (Fintype.card A)) (r.installed i c).capacity.symm)
    (fun _ => rfl) (fun _ => rfl) img

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnWirePrivatePorts

/-! # Identifying the flattened private port rows in the retained-wire intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype U] [Fintype Cable]
    {bits : A → ℕ} (L : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout L lane) Free Cable cw)
    (gw : U → ℕ) (owner : U → L.Site)
    {ae ap aq be bp : ℕ} (oldEdge : L.Edge ↪ Fin ae) (before : A ↪ Fin ap) (other : A ↪ Fin aq)
    (edge : (L.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)

/-- Relabelling the port capacity by equality and preserving each actual row number
preserves the full old-to-new cable interval. -/
theorem wireInterval_ports (capacity : ap=aq) (same : ∀ z, (before z).val=(other z).val)
    (v : L.Site) (z : Incident L v) :
    wireInterval L lane B gw owner oldEdge before edge port v z =
      wireInterval L lane B gw owner oldEdge other edge port v z := by
  subst aq
  obtain rfl : before=other := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorDescriptorOrder

/-! # The real inverse descriptor-sort ranks respect the physical cell order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0269 (field keyPin natBit)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (key_mono)

/-- Ranks in the returned inverse chunk sort, at the two marker indices for
every cell (including the spare). -/
structure DescriptorRanks (C stops db bank : ℕ) (mem : ℕ → ℕ) : Prop where
  startBound : ∀ c : Fin C, mem (bank+(2^db+c.val))<2^db
  stopBound : ∀ c : Fin C, mem (bank+(2^db+(stops+c.val)))<2^db
  separate : ∀ a b : Fin C, a<b →
    mem (bank+(2^db+(stops+a.val))) < mem (bank+(2^db+b.val))

/-- Both physical inverse-sort banks, including the public-word bound needed
when scanning the immutable public buffer up to the descriptor bank. -/
structure PacketRanks (C stops p d dest : ℕ) (mem : ℕ → ℕ) : Prop
    extends DescriptorRanks C stops d (descriptorBank dest p) mem where
  publicBound : ∀ j : Fin (2^p), mem (dest+(2^p+j.val))<2^p

/-- The complete ranks survive later writes when the real inverse-sort words
are retained. The only capacity used here is the fixed size of that sort. -/
theorem DescriptorRanks.readback {C stops d bank : ℕ} {first last : ℕ → ℕ}
    (rank : DescriptorRanks C stops d bank first) (space : stops+C≤2^d)
    (agree : ∀ j : Fin (2^d), last (bank+(2^d+j.val))=first (bank+(2^d+j.val))) :
    DescriptorRanks C stops d bank last := by
  have start (c : Fin C) := agree ⟨c.val,by have := c.isLt; omega⟩
  have stop (c : Fin C) := agree ⟨stops+c.val,by have := c.isLt; omega⟩
  refine ⟨fun c => (start c).trans_lt (rank.startBound c),fun c => (stop c).trans_lt (rank.stopBound c),?_⟩
  intro a b less
  exact (stop a).trans_lt ((rank.separate a b less).trans_eq (start b).symm)

namespace Schema

variable {σ E : Type} [Fintype σ] [Fintype E] {C N M k w p d : ℕ}

/-- Marker keys are hardwired to the cell ordinal. No hypothesis on the
data keys or the private descriptors is needed for their inverse ranks. -/
theorem packet_marker_ranks_of_output (fit : C+N+C≤2^p) (space : C+(coords M).length+C≤2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val)=value (fun j =>
      (joint (source C p d upstream) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    PacketRanks C (C+(coords M).length) p d dest mem := by
  let frame := source C p d upstream
  let up := frame.eval x
  let key := fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))
  obtain ⟨π,_,_,publicRanks,second⟩ := joint_values frame (expression C d fit dest H refs) x (by omega) hd
  obtain ⟨τ,order,_,inverse⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  have ranks (i : Fin (2^d)) : mem (descriptorBank dest p+(2^d+i.val))=(τ.symm i).val := by
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd]
      using (output (outputIndex (.inr (.inr i)))).trans (inverse i)
  have left (c : Fin C) : key (Markers.start space c)=c.val := by
    simp [key,up,frame,source,Frame.step_eval,field,keyPin,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      Nat.mod_eq_of_lt (c.isLt.trans keysFit)]
  have right (c : Fin C) : key (Markers.stop space c)=c.val := by
    simp [key,up,frame,source,Frame.step_eval,field,keyPin,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      Nat.mod_eq_of_lt (c.isLt.trans keysFit)]
  constructor
  swap
  · intro j
    exact ((output (outputIndex (.inl (.inr j)))).trans (publicRanks j)).trans_lt (π.symm j).isLt
  refine ⟨fun c => (ranks (Markers.start space c)) ▸ (τ.symm (Markers.start space c)).isLt,
    fun c => (ranks (Markers.stop space c)) ▸ (τ.symm (Markers.stop space c)).isLt,?_⟩
  intro a b less
  change mem (_+(2^d+(Markers.stop space a).val)) < mem (_+(2^d+(Markers.start space b).val))
  rw [ranks,ranks]
  by_contra! bad
  have rev := key_mono key τ order (show τ.symm (Markers.start space b)≤τ.symm (Markers.stop space a) from bad)
  simp only [Function.comp_apply,Equiv.apply_symm_apply,left,right] at rev
  exact (Nat.not_le_of_gt less) rev

end Schema

namespace LiveWords

open Packing.BankPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}

/-- The native site-major directory inherits these ranks without assumptions on
the current branch's records, strings, or owners. -/
theorem Template.ordered_descriptor_ranks (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s<2^q) (dest H : ℕ) (x : σ → Bool) (keysFit : C<2^k)
    (sourceFit : dest+2^T.publicDepth<2^w) (hd : 2^T.chunkDepth≤2^w) (header : H<2^w) (one : 1<2^w)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val)=
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    PacketRanks C (C+(Schema.coords T.chunkLabels.length).length) T.publicDepth T.chunkDepth dest mem :=
  Schema.packet_marker_ranks_of_output T.sort_rooms.1 T.sort_rooms.2.1 dest H (T.reference baseOwner pin)
    (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad) x keysFit sourceFit hd header one mem output

end LiveWords

namespace History.Native

open Packing.Inherited FrozenTape LiveWords CellSparse Packet GeometryFrameEncoding

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- Read the sorted descriptor ranks from the same retained terminal bus that
produces the finite evaluator's cell packet. The record payload and the
private geometry may vary arbitrarily between returned histories. -/
theorem Feeds.ordered_descriptor_ranks (F : Feeds σ R B U V E a d t k w)
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (hd : d≤q) (ht : t≤q) (room : a<2^q) (keysFit : C+1<2^k)
    (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
    (pad : (roster a S L).length<2^q) (dest H : ℕ) (x : σ → Bool) (mem : ℕ → ℕ)
    (sourceFit : dest+2^(template S L boxes sh lh priv rep).publicDepth<2^w)
    (descFit : 2^(template S L boxes sh lh priv rep).chunkDepth≤2^w) (header : H<2^w) (one : 1<2^w)
    (output : ∀ i : Fin (Total (template S L boxes sh lh priv rep).publicDepth (template S L boxes sh lh priv rep).chunkDepth),
      mem (dest+i.val)=value (fun j => (F.ordered S L boxes sh lh priv rep hd ht room
        (Nat.lt_trans (Nat.lt_succ_self C) keysFit) hs hl base pointer pad dest H).eval x (.inl (i,j)))) :
    let T := template S L boxes sh lh priv rep
    PacketRanks (C+1) (C+1+(CellPacketGeometry.Schema.coords T.chunkLabels.length).length)
      T.publicDepth T.chunkDepth dest mem := by
  let croom := Nat.lt_trans (Nat.lt_succ_self C) keysFit
  let upstream := source (cap := cap) S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
    hd ht room croom hs hl
  let origin := anchors S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w) hd ht room
  apply (template S L boxes sh lh priv rep).ordered_descriptor_ranks upstream origin base pointer pad dest H
    (F.frame.eval x) keysFit sourceFit descFit header one mem
  intro i
  exact (output i).trans (congrArg value (funext fun j => F.ordered_eval S L boxes sh lh priv rep hd ht room
    (Nat.lt_trans (Nat.lt_succ_self C) keysFit) hs hl base pointer pad dest H x (.inl (i,j))))

end History.Native

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end
