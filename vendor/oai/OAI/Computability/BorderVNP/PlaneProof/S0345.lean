module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0157
public import OAI.Computability.BorderVNP.PlaneProof.S0305
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0261
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0334
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0336
public import OAI.Computability.BorderVNP.PlaneProof.S0295
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0281
public import OAI.Computability.BorderVNP.PlaneProof.S0282

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedNativeDemandPacket

/-! # The signed physical packet for the numbered cell and cable directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical
open scoped Classical

variable {D C ne np r : ℕ} {P Team K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds)
    (cube : FixedCube K) (teams : Fin (r+1) ≃ Team) {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The selected packet uses physical sparse-cable order and the native ascending
cell scan. Its greedy scheduling sees exactly the certified delivery list. -/
noncomputable def packet
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    PacketPlacement Team cube.pred d cube.b cube.h cube.copies N :=
  PacketPlacement.ofNativeMean teams cube.width N cell recv cost (cableOrder N cell edge)
    (List.finRange C) (List.nodup_finRange _) (by ext; simp) hd cube.block_pos budget

/-- Deterministic native team stored for every selector and every group
of the common signed packet, including groups with zero outgoing volume. -/
theorem packet_owner (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1)))
    (sel : Packet cube.pred d (blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h) (g : Fin d) :
    teams.symm ((packet N cell edge port dir old live gap bounds cube teams hd budget).team sel g) =
      greedyOwner r cube.b cube.width (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd)
        recv cost sel g :=
  teams.symm_apply_apply _

/-- The physical scheduler writes the owner of the packet selected on this
same published geometry, for the actual passing length declaration. -/
theorem packet_owner_stored {l : GroupWeights.Layout} {tl : TeamNative.Layout}
    (teamOrder : Fin (tl.r+1) ≃ Team) (positive : 0<l.groups)
    (budget : PackedLabelBudget N cell recv cost volume cap (l.groups^(cube.pred+1)))
    (ids : Fin C ≃ Fin l.cells) {before after : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult l tl before after)
    (sel : Packet cube.pred l.groups (blocksFor volume (cube.h*cube.b) (l.groups^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h)
    {decl : LengthDeclaration cube.pred l.groups} (accepted : passesLengths cube.b cube.width sel decl)
    (image : GroupWeights.PhysicalImage l before (blocksFor volume (cube.h*cube.b) (l.groups^(cube.pred+1)))
      cube.b cube.copies cube.h decl (meanPackedLabel N cell recv cost (List.finRange C) cube.pred l.groups positive ∘ ids.symm)
      (ids ∘ recv) cost) (g : Fin l.groups) :
    after (tl.owners+g.val) =
      (teamOrder.symm ((packet N cell edge port dir old live gap bounds cube teamOrder positive budget).team sel g)).val :=
  PacketPlacement.ofNativeMean_owner_stored teamOrder cube.width N cell recv cost ids (cableOrder N cell edge)
    (List.finRange C) (List.nodup_finRange _) (by ext; simp) positive cube.block_pos budget scheduled sel accepted image g

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingPublishedRun

/-! # Native private placement and demand publication in one execution

From the actual geometry result, run the original-site prefix pass and then the compact
directory writer in the same memory. The output includes exactly the positive rows and
the true row count. Address room is obtained from the real cell-bank sizes and public
dimensions. An arbitrary value read by an unused terminal slice places no constraint on
the initial memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k b W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1000000 in
/-- One real native instruction trace computes the occupied placements and all seven-word
delivery records. Its two portions make no guesses and have positive sign. -/
theorem Image.publish_directory (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k b σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : Fin (dir.teams*dir.sites) → P)
    (origin base gap extent : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin (readings mem))
    (header : Header (pub 0).val origin m C dir.entries (readings mem))
    (shape : Directory.ISA.frameLayout (readings pub) (readings mem) = dir)
    (dest : frameField (readings pub) (readings mem) 8 = base)
    (readGap : readings mem (readings mem ((pub 0).val+92)+8) = gap)
    (controlRoom : readings mem ((pub 0).val+92)+8 < 2^W)
    (before : (pub 0).val+92 < base) (reserve : base+7*dir.candidates ≤ origin)
    (bounds : dir.DestinationBounds) (teams : 0 < dir.teams) (fields : 0 < dir.fields)
    (sites : dir.processors ≤ dir.sites) (originals : dir.entries ≤ dir.teams*dir.sites)
    (cap : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent) :
    let head := (pub 0).val
    let b₀ := bases origin m C dir.entries
    let q := privateLayout head origin m C dir.entries dir.description gap
    Directory.ISA.wordBound (Directory.ISA.placementBound dir b₀.privatePairs b₀.livePairs extent) < 2^W →
    ∃ (es fs : List (TeamRAM.Event W)) (t u : Bank W) (mid : Memory W),
      let rows := dir.directory (Directory.ISA.placement (readings mid) b₀.privatePairs)
        (Directory.ISA.placement (readings mid) b₀.livePairs)
      let result := Directory.ISA.publish mid head base rows
      Runs pub mac PrivatePlacement.program bank mem es t mid ∧ q.Image (readings mem) dir.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program t mid fs u result ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) bank mem (es++fs) u result ∧
      traceCost (es++fs) ≤ PackedHistoryCircuit.deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus := by
  intro head b₀ q room
  let B := Directory.ISA.placementBound dir b₀.privatePairs b₀.livePairs extent
  have small : B < 2^W := by
    refine lt_of_le_of_lt ?_ room
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have limits : b₀.livePairs ≤ B ∧ extent ≤ B := by dsimp [B,Directory.ISA.placementBound]; omega
  have lo : origin ≤ b₀.livePairs := by dsimp [b₀,bases]; omega
  have hl : base ≤ origin := (Nat.le_add_right ..).trans reserve
  have headerRoom := before.trans_le (hl.trans (lo.trans limits.1))
  have entries : readings mem (head+66) = dir.entries := congrArg Directory.Layout.entries shape
  have desc : readings mem (head+69) = dir.description := congrArg Directory.Layout.description shape
  obtain ⟨es,t,mid,run,ct,pref⟩ := img.private_run N cell aux siteID edgeID portID F net code fit original live
    pub mac bank mem origin dir.description gap header entries desc readGap (headerRoom.trans small) controlRoom
    (limits.1.trans_lt small) (fun c => (cap c).trans_lt (limits.2.trans_lt small))
  change q.Image (readings mem) dir.entries (readings mid) at pref
  have kept (j : ℕ) (hj : j≤92) : frameField (readings pub) (readings mid) j =
      frameField (readings pub) (readings mem) j := by
    apply private_before_ends pref
    change head+j < (bases origin m C dir.entries).ends
    dsimp only [bases]
    omega
  have now : Directory.ISA.frameLayout (readings pub) (readings mid) = dir := by
    rw [←shape]
    dsimp only [Directory.ISA.frameLayout]
    rw [kept 1 (by decide),kept 2 (by decide),kept 3 (by decide),kept 4 (by decide),
      kept 66 (by decide),kept 67 (by decide),kept 68 (by decide),kept 69 (by decide),kept 70 (by decide)]
  have offsets := img.occupied_offsets N cell aux siteID edgeID portID F net code fit original live
    head origin dir.description gap extent (readings mem) (readings mid) pref cap
  have hp : origin ≤ b₀.privatePairs := by dsimp [b₀,bases]; omega
  obtain ⟨fs,u,writer,cf⟩ := Directory.ISA.occupied_program_runs pub mac t mid dir base b₀.privatePairs b₀.livePairs
    extent bounds teams fields sites originals now ⟨(kept 8 (by decide)).trans dest,
      (kept 64 (by decide)).trans header.privatePairs,(kept 65 (by decide)).trans header.livePairs⟩
    offsets.1 offsets.2 room (by change head+70<base; omega) ⟨reserve.trans hp,reserve.trans lo⟩
  have joint := run.seq writer
  refine ⟨es,fs,t,u,mid,run,pref,writer,joint,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add ct cf
  · exact joint.unsigned_events (by decide)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorNativeBucket

/-! # Feeding the actual stable-bucket output to the native sparse writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM FragmentBucket Diagonal.ExternalSew.Fragments

/-- The chronological stable-bucket subsequence of the three producer passes
is the span list passed to the private restoration proof. -/
theorem span_list {l : FragmentBucket.Layout} (tag : Fin l.rows → Fin l.cells)
    (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool) (c : Fin l.cells) (qs : List Quad)
    (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell) :
    ((List.finRange l.rows).filter (fun i => tag i=c)).map (fun i => (q i).span data) =
      spans qs data c.val := by
  rw [← enumeration,spans,List.ofFn_eq_map,List.filter_map,List.map_map]
  congr 2
  funext i
  change decide (tag i=c)=decide ((q i).cell=c.val)
  rw [← owner]
  by_cases e : tag i=c
  · simp [e]
  · simp [e]; exact fun h => e (Fin.ext h)

/-- The actual physical cell base and count, read from the two-word header
after the native stable scatter, are the start and length of its true spans. -/
theorem cell_header {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells} {before z : NatState}
    (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool) (c : Fin l.cells) (qs : List Quad)
    (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before z) :
    z.mem (l.pairs+2*c.val)=start tag c.val ∧
    z.mem (l.pairs+2*c.val+1)=(spans qs data c.val).length := by
  refine ⟨result.starts c,?_⟩
  rw [result.counts,←span_list tag q data c qs enumeration owner,←stable_cell]
  simp

/-- All three fields at every sorted word address are the actual logical
offset, physical source and length. Reading those true inputs gives precisely
the spans of the genuine emitted stream in their original order. -/
theorem rows_from_bucket {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    : ∀ i : Fin (spans qs data c.val).length,
      Row m (l.triples+3*start tag c.val+3*i.val) (spans qs data c.val)[i] := by
  let P (rs : List Span) := ∀ i : Fin rs.length, Row m (l.triples+3*start tag c.val+3*i.val) rs[i]
  change P (spans qs data c.val)
  rw [←span_list tag q data c qs enumeration owner,←stable_cell]
  let atSlot (k : Fin (count tag c)) := (dest tag).symm (cellPos tag c k)
  intro i
  let k : Fin (count tag c) := ⟨i.val,by simpa using i.isLt⟩
  have field (j : Fin 3) : readings m (l.triples+3*start tag c.val+3*i.val+j.val)=FragmentRows.fieldValue (q (atSlot k)) j := by
      have h := result.fields (atSlot k) j
      change readings m (l.triples+3*(dest tag (atSlot k)).val+j.val)=_ at h
      simpa [atSlot,cellPos_val,k,Nat.mul_add,Nat.add_assoc] using h
  have idx : ((List.finRange (count tag c)).map (fun k => (q (atSlot k)).span data))[i.val]
        =(q (atSlot k)).span data := by simp [k]
  change Row m _ (((List.finRange (count tag c)).map (fun k => (q (atSlot k)).span data))[i.val])
  rw [idx]
  exact ⟨field 0,field 1,(field 2).trans (by simp [FragmentRows.fieldValue,Quad.span,Quad.words])⟩

/-- All three fields at every sorted word address are the actual logical
offset, physical source and length. Reading those true inputs gives precisely
the spans of the genuine emitted stream in their original order. -/
theorem stored_from_bucket {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    (reads : ∀ r ∈ spans qs data c.val, r.Reads m)
    (tb : ℕ) (tail : List Bool) (report : CompactWrite.Source m tb tail) :
    Stored m (l.triples+3*start tag c.val) tb (spans qs data c.val) tail :=
  ⟨rows_from_bucket q data c qs enumeration owner result,reads,report⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceSelected

/-! # Reindexing positive-tag wide-boot native traces onto their evaluation-body returns

Every bounded body return extends to the unique accepted full trace on the true
initialized RAM, with the original chronological choices and final registers.
Only the actual startup, broadcast and two dispatch ticks are deducted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0236 (within_prefix)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
  {boot eval : Code} {bank mem pre post after hs b mb}

private def enterBody (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (header : Runs pub mac readBroadcast post after hs b mb) (stable : f.Stable (readings b))
    (positive : (mb f.dst).val ≠ 0) (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
    Returns (dispatchTable boot eval) pub mac bank mem := by
  have branch : Runs pub mac (select eval) b mb (dispatchEvents f mb x.val.1) x.val.2.1 x.val.2.2 :=
    (select_iff f eval b mb stable).mpr ⟨_,rfl,by simpa only [positive,ite_false] using x.property⟩
  exact ⟨(pre++(hs++dispatchEvents f mb x.val.1),x.val.2),startup.seq (header.seq branch)⟩

private noncomputable def bodyReturnsEquiv (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (det : boot.deterministic = true) (header : Runs pub mac readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) :
    Returns eval pub mac (Function.update b 10 (mb f.dst)) mb ≃ Returns (dispatchTable boot eval) pub mac bank mem := by
  apply Equiv.ofBijective (enterBody f startup header stable positive)
  constructor
  · intro x y h
    have e := congrArg Subtype.val h
    change (pre++(hs++dispatchEvents f mb x.val.1),x.val.2) =
      (pre++(hs++dispatchEvents f mb y.val.1),y.val.2) at e
    obtain ⟨events,state⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (by simpa [dispatchEvents] using events) state)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨_,_,_,_,rfl,first,next⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := startup.unique_of_deterministic det first
    obtain ⟨_,_,_,_,rfl,bc,sel⟩ := Runs.seq_iff.mp next
    obtain ⟨rfl,rfl,rfl⟩ := header.unique_of_deterministic (by decide) bc
    obtain ⟨body,rfl,go⟩ := (select_iff f eval b mb stable).mp sel
    exact ⟨⟨(body,z,mz),by simpa only [positive,ite_false] using go⟩,rfl⟩

private theorem prefixBounds (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (det : boot.deterministic = true) (unsigned : boot.unsigned = true)
    (header : Runs pub mac readBroadcast post after hs b mb) :
    Within (pre.length+hs.length+2) 0 0 (dispatchPrefix f mb pre hs) ∧
    traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
  have cost : traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
    simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
    change traceCost pre + (traceCost hs + 2) = _
    rw [startup.deterministic_cost det,header.deterministic_cost (by decide)]
    omega
  have ordinary {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt)
      (d : c.deterministic = true) (u : c.unsigned = true) (e) (he : e ∈ es) :
      e.action.extra = 0 ∧ e.choices = [] := by
    obtain ⟨p,hp⟩ := ordinary_of_deterministic r d e he
    exact ⟨by rw [hp]; rfl,(r.unsigned_events u e he).1⟩
  have unitEvents (e : TeamRAM.Event w) (he : e ∈ dispatchPrefix f mb pre hs) :
      e.action.extra = 0 ∧ e.choices = [] := by
    simp only [dispatchPrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h | h | rfl | rfl
    · exact ordinary startup det unsigned _ h
    · exact ordinary header (by decide) (by decide) _ h
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  exact ⟨⟨cost.le,fun e he => (unitEvents e he).1.le,fun e he => by rw [(unitEvents e he).2]; rfl⟩,cost⟩

/-- Bijection from charged body returns at the actual post-broadcast memory onto full
native traces. The event equation identifies the appended trace, including every
old word and every branch choice in the private library. -/
theorem charged_positiveBodyEquiv {L : Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (startup : Runs pub mac wideStartup bank (processorMemory fields w) pre post after)
    (header : Runs pub mac readBroadcast post after hs b mb) (stable : f.Stable (readings b))
    (positive : (mb f.dst).val ≠ 0) (he : eval.withoutAccept = true)
    (ticks burst clock : ℕ) (fits : pre.length+hs.length+2 ≤ ticks) :
    let M := processorMachine (dispatchTable wideStartup eval) pub mac bank fields
    ∃ E : {x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb //
        Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1} ≃ NativePath M ticks burst clock,
      ∀ x, (E x).val = dispatchPrefix f mb pre hs ++ x.val.val.1 := by
  intro M
  let lift := bodyReturnsEquiv (eval := eval) f startup (by decide) header stable positive
  have hc := dispatchTable_withoutAccept (boot := wideStartup) (by decide) he
  let conv := lift.trans (returnAcceptEquiv (dispatchTable wideStartup eval) pub mac bank (processorMemory fields w) hc)
  have events (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
      (conv x).val.2 = dispatchPrefix f mb pre hs ++ x.val.1 := by
    change pre++(hs++dispatchEvents f mb x.val.1) = _
    simp [dispatchPrefix,dispatchEvents]
  have budgets (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
      Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1 ↔
        Within ticks burst clock (conv x).val.2 := by
    rw [events]
    have hp := prefixBounds f startup (by decide) (by decide) header
    exact (within_prefix hp.1 hp.2 fits).symm
  let E := (conv.subtypeEquiv budgets).trans
    (boundedAcceptEquiv (dispatchTable wideStartup eval) pub mac bank fields ticks burst clock)
  exact ⟨E,fun x => events x.val⟩

variable {R r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
  {u : Fin (R+1)} {ibase hbase starbase header dst : ℕ}

/-- The full positive-tag tuple really starts its evaluator body in the unique
post-broadcast bank and memory. The reindex uses the remaining exact tick budget,
preserves every event of the body, and prepends only the true deterministic prefix. -/
theorem BootSnapshot.positiveBody (snap : BootSnapshot G u pin ext ibase hbase starbase header dst
      wideStartup pub mac bank) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let M := processorMachine (dispatchTable wideStartup eval) pub mac bank fields
    f.Agrees (readings snap.mem) → readings snap.mem (f.addr f.partner 0) = 1 →
    traceCost snap.events + f.readTicks + 2 ≤ ticks →
    ∃ (hs : List (TeamRAM.Event w)) (b : Bank w) (mb : Memory w),
      Runs pub mac readBroadcast snap.registers snap.mem hs b mb ∧
      readings mb = f.copied (readings snap.mem) f.header ∧ f.Stable (readings b) ∧
      ∃ E : {x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb //
          Within (ticks-(snap.events.length+hs.length+2)) burst clock x.val.1} ≃ NativePath M ticks burst clock,
        ∀ x, (E x).val = dispatchPrefix f mb snap.events hs ++ x.val.val.1 := by
  intro f fields M agree positive ticksFit
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst snap.mem snap.input snap.fit).1
  obtain ⟨hs,b,mb,go,cost,stable,copied⟩ :=
    (readBroadcast_test f pub mac _ _ snap.frame snap.fit bits).complete agree
  change readings mb = f.copied (readings snap.mem) f.header at copied
  have branch : (mb f.dst).val ≠ 0 := by
    change readings mb f.dst ≠ 0
    rw [copied,←Nat.add_zero f.dst,f.copied_at _ snap.fit.branch,positive]
    decide
  have hfit : snap.events.length+hs.length+2 ≤ ticks := by
    rw [snap.run.deterministic_cost (by decide)] at ticksFit
    rw [go.deterministic_cost (by decide)] at cost
    omega
  exact ⟨hs,b,mb,go,copied,stable,charged_positiveBodyEquiv fields f snap.run go stable branch he _ _ _ hfit⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryProfileWithin

/-! # Ordinary events and field weight of the native history prefix

The pin chooser consumes one private bit at a branch. Its two arms and the public
history interpreter use ordinary memory accesses. This controls individual events
as well as the accumulated time and applies to every return of the prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem ordinary_choices {S : Type*} (i : Instr w S) {p bs vs z sign}
    (action : i.action = some (.ordinary p)) (step : i.advance bs vs = some (z,sign)) :
    bs.length ≤ 1 := by
  rcases bs with _ | ⟨b,_ | ⟨b',bs⟩⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · cases i <;> first | contradiction | simp_all [Instr.action]

private theorem positive_events {c : Code} {s m es z mz} (r : Runs pub mac c s m es z mz)
    (positive : c.positive = true) :
    ∀ e ∈ es, (∃ probe, e.action = .ordinary probe) ∧ e.choices.length ≤ 1 := by
  induction r with
  | @atom c s m a t sign bits hc ha hs =>
    have det : c.deterministic = true := by
      cases c <;> first | rfl | contradiction
    let atom := Runs.atom hc ha hs
    intro e he
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨probe,hp⟩ := FiniteDiagonal.ordinary_of_deterministic atom det _ (List.mem_singleton_self _)
    change a = .ordinary probe at hp
    exact ⟨⟨probe,hp⟩,ordinary_choices _ (ha.trans (congrArg some hp)) hs⟩
  | seq _ _ ih ih' =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp positive
    exact fun e he => (List.mem_append.mp he).elim (ih ha e) (ih' hb e)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp positive
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨none,rfl⟩,by first | exact Nat.zero_le _ | exact le_rfl⟩
    · exact ih (by split <;> assumption) e he
  | whileDone =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨none,rfl⟩,Nat.zero_le _⟩
  | whileStep _ _ _ ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨none,rfl⟩,Nat.zero_le _⟩
    · exact (List.mem_append.mp he).elim (ih positive e) (ih' positive e)

set_option maxRecDepth 4000 in
/-- Every returning pin and profile trace has ordinary one-tick positive events
and at most one private choice at each event. -/
theorem pinGeometry_trace {s m es z mz} (r : Runs pub mac pinGeometry s m es z mz) :
    traceCost es = es.length ∧ ∀ e ∈ es, (∃ probe, e.action = .ordinary probe) ∧
      e.action.extra = 0 ∧ e.choices.length ≤ 1 ∧ e.sign = .plus := by
  have good : pinGeometry.positive = true := by decide
  refine ⟨(DiagonalResidueRAM.plain_return pinGeometry (by decide) r).1,?_⟩
  intro e he
  obtain ⟨⟨pr,hp⟩,bit⟩ := positive_events r good e he
  exact ⟨⟨pr,hp⟩,by simp [hp,TeamTranscript.Action.extra],bit,r.positive good e he⟩

/-- The measured trace charge suffices for the native path's tick, burst and private
clock guards. -/
theorem pinGeometry_within {s m es z mz t} (r : Runs pub mac pinGeometry s m es z mz)
    (cost : traceCost es ≤ t) : Within t 0 1 es :=
  ⟨cost,fun e he => ((pinGeometry_trace r).2 e he).2.1.le,
    fun e he => ((pinGeometry_trace r).2 e he).2.2.1⟩

/-- At the actual processor entry the profile prefix has field weight one, for every
field and every library of private return functions. -/
theorem pinGeometry_pathProduct {Q Γ : Type} {F : Type*} [Field F] {m g : ℕ}
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    {s mem es z mz} (r : Runs pub (TeamSiteEvents.macros lib fuel) pinGeometry s mem es z mz) :
    FieldProcessor.pathProduct pinGeometry.program pub lib ret fuel ⟨0,s⟩ es = 1 :=
  FiniteDiagonal.pathProduct_ordinary_positive _ _ _ _ _ _ _ (execute_spec r.execute).1
    (fun e he => ((pinGeometry_trace r).2 e he).1)
    (fun e he => ((pinGeometry_trace r).2 e he).2.2.2)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedMergeRows

/-! # Merged site rows on the actual value stack with report operands

The cell's report words may follow the full guessed and supplied bank. All
staged incidence ties stay inside the preceding physical region. The site's
guarded observations read only its finite slab. Consequently appending these
operand bits preserves every local contribution before the count scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site)

private abbrev sizes := fun u => (state u).size
private noncomputable abbrev off (v : {v : N.Site // cell v = c}) := siteBase N cell c siteID (sizes N state) v
private noncomputable abbrev capacity := externalBase N cell c (sizes N state) + suppliedSize N cell c

/-- A live site's contribution to the final merged row list. -/
noncomputable def siteRows (base : N.Site → ℕ) (v : {v : N.Site // cell v = c}) : List Record :=
  (state v.val).placedRows (off N cell c siteID state v) (base v.val) ++ ties N cell c siteID edgeID portID state v

private theorem off_fits (v : {v : N.Site // cell v = c}) :
    off N cell c siteID state v+(state v.val).size ≤ capacity N cell c state :=
  (siteBase_fits N cell c siteID (sizes N state) v).trans (Nat.le_add_right _ _)

private theorem source_fits (v : {v : N.Site // cell v = c}) (r : Row N v.val) :
    physicalStart N cell c edgeID portID state v r + width N v.val r ≤ capacity N cell c state := by
  rcases r with e|p
  · change wireBase N cell c edgeID portID (sizes N state) v e + N.width e.val ≤ _
    unfold wireBase
    split
    · exact (CellSlabs.end_le_capacity _ _ _).trans
        ((Nat.le_add_right (guessedSize N cell c) (siteSize N cell c (sizes N state))).trans (Nat.le_add_right _ _))
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _
  · change portBase N cell c edgeID portID (sizes N state) v p + bits p.val ≤ _
    rw [portBase,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

private theorem local_fits (v : N.Site) (r : Row N v) :
    localStart N edgeID portID v r + width N v r ≤ incoming N v := by
  rcases r with e|p
  · exact wireEnd_le N edgeID portID v e
  · exact portEnd_le N edgeID portID v p

variable (hs : ∀ v, (state v).incoming = incoming N v)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (sizes N state)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private noncomputable abbrev region := bank N cell c (sizes N state) g a x

private theorem read_prefix (tail : List Bool) (j : ℕ) (hj : j < capacity N cell c state) :
    lookup (region N cell c state g a x ++ tail) j = lookup (region N cell c state g a x) j := by
  have h : j < (region N cell c state g a x).length := by
    simpa only [region,bank,List.length_append,List.length_ofFn,capacity,externalBase,Nat.add_assoc] using hj
  simp only [lookup,List.head?_drop,List.getElem?_append_left h]

include hs in
private theorem tie_read (v : {v : N.Site // cell v = c}) (r : Row N v.val) (boxes : List (List Factor)) (tail : List Bool) :
    (tie N cell c siteID edgeID portID state v r).Valid boxes (lookup (region N cell c state g a x ++ tail)) ↔
    (tie N cell c siteID edgeID portID state v r).Valid boxes (lookup (region N cell c state g a x)) := by
  change (∀ i < 1, ∀ j < _, _ = _) ↔ (∀ i < 1, ∀ j < _, _ = _)
  apply forall_congr'; intro i
  apply imp_congr_right; intro _
  apply forall_congr'; intro j
  apply imp_congr_right; intro hj
  have endS := off_fits N cell c siteID state v
  have hsize := hs v.val
  have endI := local_fits N edgeID portID v.val r
  have endP := source_fits N cell c edgeID portID state v r
  change off N cell c siteID state v+((state v.val).work+(state v.val).incoming) ≤ _ at endS
  have h₁ : off N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r+j <
      capacity N cell c state := by omega
  have h₂ : physicalStart N cell c edgeID portID state v r+j < capacity N cell c state := by omega
  simp only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one,
    read_prefix N cell c state g a x tail _ h₁,read_prefix N cell c state g a x tail _ h₂]

private theorem rows_observations (merged : List (List Factor)) (base : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) (bankBits : ℕ → Bool) :
    (⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ : Directory).observations bankBits =
    ((state v.val).placedDirectory merged (off N cell c siteID state v) (base v.val)).observations bankBits := by
  unfold Directory.observations
  congr 1
  have none (xs : List (Row N v.val)) : xs.flatMap (fun _ => ([] : List Occurrence)) = [] := by
    induction xs <;> simp_all
  simp only [Directory.occurrences,siteRows,List.flatMap_append,ties,List.flatMap_map,tie,none,List.append_nil,Site.placedDirectory]

variable {K : Type*} [Field K] (values : ℕ → K) (merged : List (List Factor)) (base : N.Site → ℕ)
    (loc : ∀ v, (state v).Local) (fit : ∀ v r, r ∈ (state v).rows → r.BoxRefFits (state v).boxes.length)
    (span : ∀ v : {v : N.Site // cell v = c}, base v.val + (state v.val).boxes.length ≤ merged.length)
    (get : ∀ v : {v : N.Site // cell v = c}, ∀ j < (state v.val).boxes.length,
      merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (fixed : ∀ v : {v : N.Site // cell v = c}, ∀ o ∈ (state v.val).directory.occurrences,
      o.factor.shift (off N cell c siteID state v) = o.factor)

include hs loc fit span get fixed in
/-- The local row list of a merged cell on its stack with arbitrary trailing reports
evaluates to the same signed site contribution as the true physical bank. -/
theorem guarded_siteRows (v : {v : N.Site // cell v = c}) (tail : List Bool) :
    MergeField.guarded values ⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩
        (lookup (region N cell c state g a x ++ tail)) =
    siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values) merged base g x v a := by
  let s := state v.val
  let off := off N cell c siteID state v
  let pre := region N cell c state g a x
  let after := lookup (pre++tail)
  let before := lookup pre
  let bindings := ties N cell c siteID edgeID portID state v
  have ht : (∀ r ∈ bindings, r.Valid merged after) ↔ ∀ r ∈ bindings, r.Valid merged before := by
    simp only [bindings,ties,List.forall_mem_map]
    apply forall_congr'; intro r
    exact imp_congr_right fun _ => tie_read N cell c siteID edgeID portID state hs g a x v r merged tail
  have ho : s.placedObserve merged off (base v.val) after = s.placedObserve merged off (base v.val) before := by
    rw [s.placed_observe merged off (base v.val) (fit _) (span v) (get v) (fixed v) after,
        s.placed_observe merged off (base v.val) (fit _) (span v) (get v) (fixed v) before]
    apply loc v.val
    intro j hj
    exact read_prefix N cell c state g a x tail _ ((Nat.add_lt_add_left hj off).trans_le (off_fits N cell c siteID state v))
  have hrows : (∀ r ∈ siteRows N cell c siteID edgeID portID state base v, r.Valid merged after) ↔
      (∀ r ∈ s.placedRows off (base v.val), r.Valid merged after) ∧ ∀ r ∈ bindings, r.Valid merged after :=
    List.forall_mem_append
  unfold MergeField.guarded
  rw [rows_observations N cell c siteID edgeID portID state merged base v after]
  by_cases hb : ∀ r ∈ bindings, r.Valid merged before
  · have hb' := ht.mpr hb
    have he : (∀ r ∈ siteRows N cell c siteID edgeID portID state base v, r.Valid merged after) ↔
        ∀ r ∈ s.placedRows off (base v.val), r.Valid merged after := hrows.trans (and_iff_left hb')
    unfold siteFactor
    rw [ite_eq_left hb,←ho]
    unfold Site.placedObserve
    dsimp only [Site.placedDirectory]
    by_cases hr : ∀ r ∈ s.placedRows off (base v.val), r.Valid merged after
    · rw [ite_eq_left (he.mpr hr),ite_eq_left hr]
    · rw [ite_eq_right (mt he.mp hr),ite_eq_right hr]; rfl
  · have hn := mt ht.mp hb
    unfold siteFactor
    rw [ite_eq_right hb,ite_eq_right (fun h => hn (hrows.mp h).2)]

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomScalarValue

/-! # Scalar contraction at a padded grouped bottom site

The two private padding ranges and the public incidence ties give a unique
extension of each tuple of fine wire guesses when the exterior grid padding
passes. The original scalar tables then read precisely their physical
fine-wire lanes in each copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_left bits_right)

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slab₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v

/-- Read one copy's true incidence vector from the cable-major repeated public input. -/
noncomputable def scalarSlice (copies : ℕ) (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (i : Fin copies) (j : Fin (incoming G v)) : Bool :=
  input (sourceOrder (BottomRepeat.wide G copies) channelID groupID v
    (BottomRepeat.repeatInput G v copies i ((sourceOrder G channelID groupID v).symm j)))

local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- Pull back the true grouped input to the compact fine supplied lanes. -/
noncomputable def scalarFine (copies : ℕ) (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (i : Fin copies) (j : Fin (suppliedSize N cell v)) : Bool := slice₀ copies input i (fineIndex j)

local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- The unique physical work prefix for a tuple of independent original fine-wire guesses. -/
noncomputable def scalarWork (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (g : Fin copies → Fin (guessedSize N cell v) → Bool) :
    Fin (copies*(slab₀ capFine fit).stride) → Bool :=
  ((slab₀ capFine fit).checkedGuessEquiv copies (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0) g).val

local notation "work₀" => scalarWork N cell position pack width owner lane aligned edgeID portID channelID groupID v

private theorem pair_value {a b : ℕ} (i : Fin a) (j : Fin b) :
    (finProdFinEquiv (i,j)).val = i.val*b+j.val := by change j.val+b*i.val = _; ac_rfl

private theorem work_bit {a b d : ℕ} (work : Fin (a*b) → Bool) (input : Fin d → Bool) (i : Fin a) (k : Fin b) :
    bits work input (i.val*b+k.val) = work (finProdFinEquiv (i,k)) := by
  rw [← pair_value i k]
  exact bits_left work input _

private theorem checked_lane (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool)
    (x : Fin b → Fin s.incoming → Bool) (use : Fin b → Fin s.used → Bool)
    (g : Fin b → Fin s.guessed → Bool) (i : Fin b) (k : Fin s.stride) :
    ((s.checkedGuessEquiv b u x use g).val) (finProdFinEquiv (i,k)) =
      s.complete (g i) (u i) (x i) (use i) k := by
  change s.complete _ _ _ _ _ = _
  simp only [Equiv.symm_apply_apply]

/-- The actual physical fine-wire read on the canonical extended work bank equals
the one-copy fine assignment used by the source site's own local factors. -/
theorem scalarWork_fine (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (g : Fin copies → Fin (guessedSize N cell v) → Bool) (i : Fin copies)
    (k : Fin (GridBoxes.stride N cell v)) :
    bits (work₀ copies capFine fit input g) input (i.val*(slab₀ capFine fit).stride+k.val) =
      copyBits N cell v (g i) (fine₀ copies input i) k := by
  let s := slab₀ capFine fit
  have hfit : GridBoxes.stride N cell v ≤ s.stride := by
    change _ ≤ (capFine+incoming G v)+0
    omega
  let j : Fin s.stride := ⟨k.val,k.isLt.trans_le hfit⟩
  rw [work_bit (work₀ copies capFine fit input g) input i j]
  refine (checked_lane s copies (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0) g i j).trans ?_
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective k
  rcases z with a | b
  · simp only [copyBits,Equiv.symm_apply_apply,Sum.elim_inl]
    change (s.complete _ _ _ _ ⟨a.val,_⟩) = _
    have ha : a.val < s.guessed := a.isLt
    simp only [Slab.complete,dite_eq_left ha]
    rfl
  · simp only [copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    change s.complete _ _ _ _ ⟨s.guessed+b.val,_⟩ = _
    have hb : b.val < s.supplied := b.isLt
    simp only [Slab.complete,Nat.not_lt.mpr (Nat.le_add_right s.guessed b.val),dite_false,
      dite_eq_left (Nat.add_lt_add_left hb s.guessed),Nat.add_sub_cancel_left]
    rfl

/-- The physical scalar site, with one immutable fine table list and the real
fine ties, zeroes and public cable padding, computes the product over copies
summed over independent original wire guesses. -/
theorem scalarBox_value {R : Type*} [CommSemiring R] (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (fs : List Factor) (entry : (Bool × Option ℕ) → R) (neutral : entry (false,none) = 1)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) :
    let s := slab₀ capFine fit
    (BottomRepeat.bornWith G channelID groupID v copies capFine s.stride (fs ++ W capFine)).value
      (fun os => (os.map entry).prod) input =
      if ∀ i, publicPad N cell position pack width owner channelID groupID v (slice₀ copies input i) then
        ∑ g : Fin copies → Fin (guessedSize N cell v) → Bool,
        ∏ c : Fin copies, BottomRepeat.boxProduct entry fs (bits (work₀ copies capFine fit input g) input) s.stride c.val
      else 0 := by
  intro s
  refine (BottomRepeat.bornWith_value_reindex G channelID groupID v copies s fs (W capFine) input
    (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0)
    (∀ i, publicPad N cell position pack width owner channelID groupID v (slice₀ copies input i))
    entry ?_ ?_).trans ?_
  · intro f hf bank off copy o ho
    rw [wiring_neutral N cell position pack width owner lane aligned edgeID portID channelID groupID v
      capFine f hf bank off copy o ho,neutral]
  · intro work
    have h := nonreport_wiring_iff N cell position pack width owner lane aligned edgeID portID channelID groupID v
      copies capFine fit (bits work input) [fs ++ W capFine]
    have hs : copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
        copies s.stride (bits work input) = slice₀ copies input := by
      funext i k
      apply bits_right
    dsimp only at h
    rw [hs] at h
    apply h.trans
    apply and_congr_left
    intro _
    apply forall_congr'
    intro c
    let read₁ := fun j => bits work input (c.val*s.stride+j)
    let read₂ := fun j => if hk : j < s.stride then work (finProdFinEquiv (c,⟨j,hk⟩)) else false
    refine (s.checks_iff read₁ (fine₀ copies input c) (slice₀ copies input c) Fin.elim0).trans
      (Iff.trans ?_ (s.checks_iff read₂ (fine₀ copies input c) (slice₀ copies input c) Fin.elim0).symm)
    have he : (fun k : Fin s.stride => bits work input (c.val*s.stride+k.val)) =
        fun k => if hk : k.val < s.stride then work (finProdFinEquiv (c,⟨k.val,hk⟩)) else false := by
      funext k
      simp only [k.isLt,dite_true,Fin.eta]
      exact work_bit work input c k
    exact Iff.of_eq (congrArg (s.Lanes (fine₀ copies input c) (slice₀ copies input c) Fin.elim0) he)
  · split_ifs <;> rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteBottomGridTables

/-! # Reindexing an actual finite grid cell's supplied inputs

The compact supplied word reads each crossing cable at its packed lane and
each exterior bit at the slot owned by its group. Summing the private fine
guesses at these inputs evaluates the original cell contraction with the
physical channel padding test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped Classical BigOperators

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [CommSemiring F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "grid" => Network.uniformGrid (Network.cellNetwork N cell position) src dst H
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

/-- One copy of the packed, grouped physical table is exactly the sum of the
private original-wire choices when all its public cable padding tests pass. -/
theorem oneCopy_entry (T : N.Tables F)
    (z : ∀ e : Incident G v, Fin ((G).width e.val) → Bool)
    (x : ∀ p : Attached G v, Fin (width p.val) → Bool) :
    (if pad (inputWords G channelID groupID v z x) then
      ∑ g, factor N cell v edgeID portID T g (fun k => inputWords G channelID groupID v z x (fineIndex k))
     else 0) =
      (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T)) v z x := by
  let w (e : Boundary N cell v) (k : Fin (N.width e.val.val)) := z
    ⟨pack.channel e.val,e.property.imp ((pack.src_eq e.val).trans) ((pack.dst_eq e.val).trans)⟩
    (pack.address ⟨e.val,k⟩).2
  let args (p : {p : P // cell (N.attach p) = v}) (_ : Fin 1) :=
    x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2
  let values : ∀ u : Supplied N cell v, Fin (suppliedWidth N cell v u) → Bool := fun u =>
    match u with | .inl e => w e | .inr p => args p
  have pull : (fun k => inputWords G channelID groupID v z x (fineIndex k)) =
      (suppliedWords N cell v edgeID portID).symm values := by
    apply (suppliedWords N cell v edgeID portID).injective
    rw [Equiv.apply_symm_apply]
    funext u k
    change inputWords G channelID groupID v z x (fineIndex (suppliedOrdinal N cell v edgeID portID u k)) = _
    rw [publicIndex_supplied]
    cases u with
    | inl e => exact inputWords_wire G channelID groupID v z x _ _
    | inr p => exact inputWords_port G channelID groupID v z x _ _
  have guard : pad (inputWords G channelID groupID v z x) ↔
      ∀ q : {q : Q // src q = v ∨ dst q = v}, pack.ZeroPad q.val (z q) := by
    simp only [publicPad,inputWords_wire]
  rw [pull,Network.externalTables,Network.ChannelPacking.tables,propext guard]
  split
  · convert! sum_factor N cell v edgeID portID position T w args using 2
    congr 2
    funext u
    cases u <;> rfl
  · rfl

omit [Fintype P] [Fintype A] in
/-- Grouping the physical repeated external port words commutes with reading
each copy's own channel and external subwords in the original grouped grid. -/
theorem repeated_entry (copies : ℕ) (T : N.Tables F)
    (z : Incident (BottomRepeat.wide G copies) v → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) v, Fin (copies*width p.val) → Bool) :
    (∏ i : Fin copies, (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T))
      v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k)))) =
    ((grid).repeatGrid copies).externalTables _ (Network.repeatLane width lane copies) owner
      (fun p => aligned p.2) ((grid).repeatTables copies (pack.tables (N.cellTables cell position T))) v z x := rfl

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTagProgramRead

/-! # Pointwise reads of original private site programs on parallel and sorted tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening PublicParallel Parallel DirectoryCircuit Diagonal.CellEntries
open scoped Classical

variable {D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}

/-- A local tagged table and the original private checker at this site
agree at each physically ordered input, with its independent original
choices fixed. Later retention adds forced words to the current bank. -/
def TagModel (N : Network D P bits) (rows : N.Edge ↪ Fin M) (ports : P ↪ Fin np) (v : N.Site)
    (p : Site.Lineage (Inherited.incoming N v)) (compatible : (Fin p.birth.work → Bool) → Prop)
    (tags : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ) : Prop :=
  ∀ z x, Nonempty (TagRead p.birth (p.retention.readInput (inputWords N rows ports v z x ∘ Fin.cast p.size))
    compatible (tags v z x) number)

/-- Reading the physically retained work yields the same tags and
occurrences as the birth program, including its forced staging suffixes. -/
theorem TagModel.current {N : Network D P bits} {rows : N.Edge ↪ Fin M} {ports : P ↪ Fin np} {v : N.Site}
    {p : Site.Lineage (Inherited.incoming N v)} {compatible : (Fin p.birth.work → Bool) → Prop}
    {tags : N.Tables (Entry Param Gadget)} {number : Gadget ↪ ℕ}
    (model : TagModel N rows ports v p compatible tags number) (loc : p.birth.Local) (z x) :
    Nonempty (TagRead p.program (inputWords N rows ports v z x ∘ Fin.cast p.size)
      (fun g => compatible (p.retention.original g)) (tags v z x) number) := by
  obtain ⟨h⟩ := model z x
  exact ⟨h.retained p.retention loc _⟩

/-- A child site's private input vector and its true tag agree on each
copy of a disjoint parallel input. The old row and port orders are reused. -/
theorem TagModel.parallel {copies : ℕ} (p : Fin copies → Pack D P bits (Entry Param Gadget))
    (rows : ∀ i, (p i).layout.Edge ↪ Fin M) (ports : P ↪ Fin np) (i : Fin copies) (v : (p i).layout.Site)
    (s : Site.Lineage (Inherited.incoming (p i).layout v)) (compatible : (Fin s.birth.work → Bool) → Prop)
    (number : Gadget ↪ ℕ) (h : TagModel (p i).layout (rows i) ports v s compatible (p i).table number) :
    let L := Packing.parallelPacks p
    TagModel L.layout (parallelName rows) (portRows copies ports) ⟨i,v⟩
      (s.castWidth (incoming_eq (fun j => (p j).layout) i v).symm) compatible L.table number := by
  intro L z x
  have atWord (k : Fin s.program.incoming) := parallel_inputWords (fun j => (p j).layout) rows ports i v z x
    (Fin.cast s.size k)
  exact (congrArg (fun word => Nonempty (TagRead s.birth (s.retention.readInput word) compatible
    (L.table ⟨i,v⟩ z x) number)) (funext atWord)).mpr (h _ _)

/-- Sorting the edge directory preserves the physical incoming words and
the original checker, with its full pointwise fiber. -/
theorem TagModel.dense (p : Pack D P bits (Entry Param Gadget)) (rows : p.layout.Edge ↪ Fin M)
    (ports : P ↪ Fin np) (v : p.layout.Site) (s : Site.Lineage (Inherited.incoming p.layout v))
    (compatible : (Fin s.birth.work → Bool) → Prop) (number : Gadget ↪ ℕ)
    (h : TagModel p.layout rows ports v s compatible p.table number) :
    let L := densePack p rows
    TagModel L.layout (CutCircuit.denseRows p.layout rows) ports v (s.castWidth (dense_incoming p.layout rows v).symm)
      compatible L.table number := by
  intro L z x
  have atWord (k : Fin s.program.incoming) := dense_inputWords p.layout rows ports v z x (Fin.cast s.size k)
  exact (congrArg (fun word => Nonempty (TagRead s.birth (s.retention.readInput word) compatible
    (L.table v z x) number)) (funext atWord)).mpr (h _ _)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI

end
