module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0316
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0336
public import OAI.Computability.BorderVNP.PlaneProof.S0207
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0335

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalProfileGuardTags

/-! # Local tagged observation fiber for a profile selector or terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Packing.Inherited BankSite CellSparse Diagonal.CellEntries
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_left bits_right)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0331 (exterior read_inputs)
open scoped Classical

/-- A field and a tagged table with the same Boolean indicator agree on success, and
the passing tagged indicator has zero scalar multiplicity at every position. -/
theorem guard_agrees {K Param Gadget : Type*} [Field K] (check : Prop) [Decidable check] :
    let f := if check then (1 : K) else 0
    let z := if check then (1 : Entry Param Gadget) else 0
    (f = 1 ↔ z ≠ 0) ∧ ∀ a, (counters z).2 a = 0 := by
  by_cases h : check <;> simp only [h,ite_true,ite_false,ne_eq,zero_ne_one,one_ne_zero,
    not_false_eq_true,not_true_eq_false,eq_self,iff_self,true_and]
  all_goals intro a; rfl

/-- Read a guard on the actual incident and exterior inputs. Its unique work vector
depends only on those inputs. Its successful native report is empty. -/
theorem guard_tag_read {D ne np : ℕ} {P K Param Gadget : Type} [Fintype P] [Field K]
    {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    (aux : N.Site → ℕ) (rows : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (site : Site) (work : site.work = aux v) (inc : site.incoming = incoming N v)
    (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val)
    (table : N.Tables K) (target : N.Assignment → Fin site.work → Bool)
    (observe : ∀ ext bank,
      let y := (cellView N aux bank).wires rows ports v
      site.observe bank = if (fun k : Fin site.work => bank k.val) = target y ∧
        N.read table y ext v = 1 then some [] else none)
    (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ a : Attached N v, Fin (bits a.val) → Bool)
    (tag : Entry Param Gadget) (number : Gadget ↪ ℕ)
    (agree : (table v z x = 1 ↔ tag ≠ 0) ∧ ∀ a, (counters tag).2 a = 0) :
    Nonempty (site.TagRead (inputWords N rows ports v z x ∘ Fin.cast inc) (fun _ => True) tag number) := by
  let raw := inputWords N rows ports v z x
  let inp := raw ∘ Fin.cast inc
  let zero := fun _ : Fin (aux v) => false
  let base := Inherited.bits zero raw
  let y := (cellView N aux base).wires rows ports v
  let ext := exterior N v x
  have ht : N.read table y ext v = table v z x := read_inputs N rows ports v aux noLoop zero z x table
  refine ⟨⟨target y,[],trivial,?_,?_⟩⟩
  · intro g os _
    let b := Inherited.bits g inp
    have hw : (cellView N aux b).wires rows ports v = y := by
      apply view_wires_eq N v aux rows ports noLoop b base
      intro i
      calc
        b (aux v+i.val) = b (site.work+(Fin.cast inc.symm i).val) := congrArg b (by rw [work]; rfl)
        _ = inp (Fin.cast inc.symm i) := bits_right g inp _
        _ = raw i := rfl
        _ = base (aux v+i.val) := (bits_right zero raw i).symm
    have hg : (fun i : Fin site.work => b i.val) = g := funext (bits_left g inp)
    have h := observe ext b
    dsimp only at h
    rw [hw,hg,ht,agree.1] at h
    change site.observe b = some os ↔ _
    rw [h]
    by_cases ok : g = target y ∧ tag ≠ 0
    · simp [ok,eq_comm]
    · rw [ite_eq_right ok]
      simp only [reduceCtorEq,false_iff]
      tauto
  · intro _ a
    rw [agree.2 a]
    rfl

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSignFreeSites

/-! # Positive private factors after paid rounds and sorted cell-directory assembly -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

omit [NeZero D] in
/-- A paid entry is stored by its genuine table position, so reading it contributes
the positive factor observation even if its eventual field value is zero. -/
theorem paid_signFree (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).SignFree := trivial

variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Each physical paid site emits exactly its own one-copy position lookup. -/
theorem PaidSite.physical_signFree (symbol : S) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidSite.physical e p bin perm positive first q symbol a v edgeID portID position).SignFree := by
  change ∀ fs ∈ [[PaidBox.tableFactor e position a v]], ∀ f ∈ fs, f.SignFree
  simpa only [List.forall_mem_singleton] using paid_signFree e position a v

/-- One actual shortening round keeps old site factors, inserts only the real paid
position table, and adds empty private directories for origins and terminals. -/
theorem roundSites_signFree (prior : ∀ v, (old v).SignFree) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).SignFree := by
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (prior v).retain _ _
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.SignFree
    simp
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.SignFree
    simp
  · exact PaidSite.physical_signFree e p bin perm positive first q position edgeID portID a i v

/-- Every private table read by the final cell remains sign-free in the actual
stable public order, including cells whose filtered list of resident sites is empty. -/
theorem sortedDirectory_signFree {D ns ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : N.Site → Site) (c : ℕ) (reports : List (List ℕ))
    (allSites : ∀ v, (state v).SignFree) :
    (FinalCell.directory owner N cell siteID edgeID portID state c reports).SignFree := by
  intro fs member f selected
  change fs ∈ (FinalCell.sites siteID owner c).flatMap (fun v => (state v).boxes) at member
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp member
  exact allSites v fs hv f selected

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFreeCanonical

/-! # The actual received free arguments on a fully assigned sewn path

A signed evaluation can use the same named input bank on every history
of a given raw substitution. The bijection leaves all assigned bits
in place and preserves the original cell factors and selected powers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM BorderVNP.Cube
open scoped Classical

variable {R r t pins link inner n w V g : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

/-- History-independent Boolean input, with zero on unused grouped lanes. -/
noncomputable def canonicalBank (bits : Fin pins → Bool) : Ports (fun _ : FreeBlock R V => g) :=
  fillFree hg room (freeBits G bits) fun _ => false

/-- The bank used in the numbered row reads the true literal and the raw
substitution at every live input lane. -/
theorem canonical_read (bits : Fin pins → Bool) (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    canonicalBank (G := G) hg room bits a.1 a.2 = freeBits G bits z :=
  fillFree_read hg room (freeBits G bits) (fun _ => false) z

variable {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
    (delivery : ReturnedDelivery G inputPin ext wire (freeDirectory R r (G.program.length+t) link V g entries desc)
      pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u)))
    (bits : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (extendGuess bits) (H u).initial)

local notation "actual" => receivedBank (V := V) (g := g) lp owner origin stride H
local notation "fixedBank" => canonicalBank (G := G) hg room bits

include delivery subst in
/-- Every participating receiver buffer agrees with the fixed named input
bank on the coordinates used by the compressed box tables. -/
theorem received_used (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    actual a.1 a.2 = fixedBank a.1 a.2 :=
  (received_raw_bank delivery hg room bits subst z).trans (canonical_read hg room bits z).symm

variable {D B cn cd b ht K s : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {N : Network D P (fun _ => 1)} {physical : PublicPort R r (G.program.length+t) link ≃ P}
    (hosts : BlockHosts N physical g) (t0 : Tracked Team Param Gadget B N)
    (packet : PacketPlacement (D := D) (P := FreeBlock R V) (bits := fun _ => g) Team cn cd b ht K
      (hosts.bundle.freeGroups hosts.groupOwner))
    (pos : TableEntry cn b ht K s → Gadget)

/-- Each passing assignment on the actual local memories contributes one
assignment on the same dense history and canonical substituted inputs. -/
noncomputable def receivedPassingEquiv :
    packet.Passing (hosts.grouped hg room t0) actual pos ≃ packet.Passing (hosts.grouped hg room t0) fixedBank pos :=
  groupedPassingEquiv (N := hosts.bundle.layout) _ (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tracked t0) actual fixedBank
    (received_used hg room delivery bits subst) packet pos

/-- The canonical assignment records the very same unary bits and all
the same local scalar multiplicities as the actual receiver assignment. -/
theorem receivedPassing_tally (a : packet.Passing (hosts.grouped hg room t0) actual pos) :
    packet.tally (hosts.grouped hg room t0) fixedBank pos
        (receivedPassingEquiv hg room delivery bits subst hosts t0 packet pos a) =
      packet.tally (hosts.grouped hg room t0) actual pos a :=
  grouped_passing_tally (N := hosts.bundle.layout) _ (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tracked t0) actual fixedBank
    (received_used hg room delivery bits subst) packet pos a

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkReplay

/-! # Propagating the installed private programs along the actual encoded tree

The induction follows the canonical histogram guess for each node. The
child program arrays are those of the true geometric replay, including
the change of external port indexing at a parallel boundary. The output
is the evaluated Boolean circuit on that guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Diagonal.ExternalSew Diagonal.CellEntries
open Epoch.Round VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable (codec : Codec F.system G) (step : Steps k b W G)

/-- A property of both the physical output words and the complete private
program family installed at this particular state. -/
abbrev PrivateOutput (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
    (W : ℕ → Type) := ∀ n (a : A n), Site.Programs (view n a).pack.layout → (W n → Bool) → Prop

variable (read : PrivateOutput view W)

/-- Restrict the installed initial bank to one child of the current parallel
leaf collection, keeping the exact width transport used by the private replay. -/
noncomputable def privateChild {n : ℕ} (a : Leaves k (A 0) (n+1))
    (initial : Site.Programs (parallelLeaves (fun t => (view 0 t).pack) (n+1) a).layout) (j : Fin k) :
    Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n (a j)).layout :=
  let children := fun i : Fin k => (parallelLeaves (fun t => (view 0 t).pack) n (a i)).layout
  fun v => (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))

variable {σ : Type} [Fintype σ] (x : σ → Bool)

/-- Leaf widths are supplied by the actual initial-bank circuits. -/
def PrivateLeaves : (n : ℕ) → (a : Leaves k (A 0) n) →
    Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n a).layout →
    Leaves k (Frame σ (W 0)) n → Prop
  | 0, a, initial, f => read 0 a (fun v => (initial v).castWidth (incoming_instances _ _)) (f.eval x)
  | n+1, a, initial, fs => ∀ j, PrivateLeaves n (a j) (privateChild a initial j) (fs j)

/-- Apply the verified successor readback on each real node in order. Its
predecessor banks are exactly those of the recursively installed programs.
Every earlier rectangle is a shared subcircuit of the result. -/
theorem private_output
    (next : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (programs : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (y : Fin k → W i.val → Bool),
      (∀ j, read i.val (c j) (programs j) (y j)) →
      read (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q programs)
        (fun z => (step i.val i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word i.val i.isLt c q)) (.inl z)))
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n a).layout)
    (fs : Leaves k (Frame σ (W 0)) n) (h : PrivateLeaves read x n a initial fs)
    (q : (F.system.histories n hn a).Index) :
    read n (RowTrace.state F.system n hn a q) (F.replayPrivatePrograms store rows number n hn a initial q)
      (output step n hn fs x (encode codec n hn a q)) := by
  induction n with
  | zero =>
    rw [show output step 0 hn fs x (encode codec 0 hn a q) = fs.eval x from output_zero step fs x _]
    exact h
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let c (j : Fin k) := RowTrace.state F.system n i.isLt.le (a j) (q.1 j)
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n i.isLt.le (a j)
      (privateChild a initial j) (q.1 j)
    let y (j : Fin k) := output step n i.isLt.le (fs j) x (encode codec n i.isLt.le (a j) (q.1 j))
    have ok (j : Fin k) : read n (c j) (old j) (y j) := ih i.isLt.le (a j) _ (fs j) (h j) (q.1 j)
    have hout : output step (n+1) hn fs x (encode codec (n+1) hn a q) =
        fun z => (step n i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word n i.isLt c q.2)) (.inl z) :=
      funext (output_succ step n hn fs x (encode codec (n+1) hn a q))
    rw [hout]
    exact next i c q.2 old y ok

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCableOrderCast

/-! # Reindexing the padded sparse cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical

variable {D C ne ne' : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne=ne')

/-- Transporting the length of the ambient sparse cable table preserves
the order of the occupied crossing edges. -/
theorem cableOrder_cast :
    cableOrder N cell (edge.trans (finCongr he).toEmbedding) = cableOrder N cell edge := by
  subst ne'
  rfl

/-- On the transported table each live bit occupies its original directed
packet slot, including its ordinal within the cable. -/
theorem packedSlotEmbedding_cast_cables {n d : ℕ} (labels : Fin C → Label (n+1) d) (blocks bc : ℕ)
    (pack : ∀ u, load (cablePair (cableOrder N cell edge) (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (cableOrder N cell edge).symm) u ≤ blocks*bc)
    (pack' : ∀ u, load (cablePair (cableOrder N cell (edge.trans (finCongr he).toEmbedding))
      (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (cableOrder N cell (edge.trans (finCongr he).toEmbedding)).symm) u ≤ blocks*bc) :
    packedSlotEmbedding N cell (cableOrder N cell (edge.trans (finCongr he).toEmbedding)) labels blocks bc pack' =
      packedSlotEmbedding N cell (cableOrder N cell edge) labels blocks bc pack := by
  subst ne'
  rfl

variable [Fintype P] {np : ℕ} (port : P ↪ Fin np) (dir : Directory.Layout)
    (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (bounds : dir.DestinationBounds)

/-- Every native destination key retains both its receiving cell and its
slab address under a transport of the padded cable count. -/
theorem destination_cast_cables :
    destination N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      destination N cell edge port dir old live gap := by
  subst ne'
  rfl

local notation3 (prettyPrint := false) "demand[" e "]" => rows N cell e port dir old live gap
local notation3 (prettyPrint := false) "labels[" e "," n "," d "," hd "]" =>
  meanPackedLabel N cell (receiver N cell e port dir old live gap bounds)
    (fun i : Fin (demand[e]).length => (demand[e])[i.val].width) (List.finRange C) n d hd

/-- The selected product labels use the genuine occupied demand widths and
receiver cells. Reindexing the padded cable interval fixes that entire choice. -/
theorem meanPackedLabel_cast_cables (n d : ℕ) (hd : 0<d) :
    labels[edge.trans (finCongr he).toEmbedding,n,d,hd] = labels[edge,n,d,hd] := by
  subst ne'
  rfl

local notation3 (prettyPrint := false) "ordered[" e "]" => cableOrder N cell e
local notation3 (prettyPrint := false) "bins[" e "," n "," d "," hd "]" =>
  cablePair (ordered[e]) (crossSrc N cell) (crossDst N cell) labels[e,n,d,hd]
local notation3 (prettyPrint := false) "castEdge" => edge.trans (finCongr he).toEmbedding

/-- The true demand labels on the transported table have the original
capacity and send every occupied bit to the prescribed target slot. -/
theorem existsOpenedSlot_cast_cables (n d : ℕ) (hd : 0 < d) (blocks bc : ℕ)
    (target : LiveBit N cell ↪ Slot n d blocks bc)
    (pack : ∀ j, load bins[edge,n,d,hd] (crossWidth N cell ∘ (ordered[edge]).symm) j ≤ blocks*bc)
    (same : packedSlotEmbedding N cell (ordered[edge]) labels[edge,n,d,hd] blocks bc pack = target) :
    ∃ pack' : ∀ j, load bins[castEdge,n,d,hd] (crossWidth N cell ∘ (ordered[castEdge]).symm) j ≤ blocks*bc,
      packedSlotEmbedding N cell (ordered[castEdge]) labels[castEdge,n,d,hd] blocks bc pack' = target := by
  subst ne'
  exact ⟨pack,same⟩

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end
