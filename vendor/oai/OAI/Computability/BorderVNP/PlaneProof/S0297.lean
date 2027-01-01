module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0287
public import OAI.Computability.BorderVNP.PlaneProof.S0224
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0286
public import OAI.Computability.BorderVNP.PlaneProof.S0223
public import OAI.Computability.BorderVNP.PlaneProof.S0264

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedChunk

/-! # Exact full-loop replay of the timed site on every physical choice supply -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteEvents TeamSiteChoices SupplyRun
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Every typed charged chunk executes on the installed time-limited physical processor.
The restored template suffices for the next burst, even after a zero-weight timeout. -/
theorem chunk_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
    (N : ℕ) (pub : Fin k → Word w) (last : Bool) {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (TeamRAM.Event w)} (chunk : Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t out, t ≤ Work.chunkBudget w m g (N+1) es + TimedBudget.calls (TimedBudget.meterCoefficient m g) N es ∧
      StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),chunkBits es++rest) base
        (loopLabel last (.clock (chunkSign sg es) (.enter z.pc)),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = fin.bank pub z ∧
      (rs++chunkSlots (c.elapsed.val+1) es).length+2*fin.block.val ≤ 4*H ∧ Framed base out := by
  induction chunk generalizing sg rs base with
  | nil =>
    refine ⟨0,base,by simp [TimedBudget.calls],.nil ..,?_,clock,?_,Framed.refl base⟩ <;>
      simpa only [chunkSlots,TeamEventRecords.historySlots,List.append_nil]
  | @cons s c e next es z fin act go fits cap later ih =>
    obtain ⟨t,mid,ht,first,wr,cb,room,fr⟩ := event_run P lib mark N pub last s next c sg e rs base
      (chunkBits es++rest) safe fits cap act go clock ready meter space
    obtain ⟨_,_,time,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨u,out,hu,path,wr',cb',room',fr'⟩ := ih (Loop.times sg (signBit e.sign)) _ mid hs cb wr (fr.meter meter) room
    have stamp : (c.charge e.action.extra).elapsed.val+1 = c.elapsed.val+1+(1+e.action.extra) := by omega
    refine ⟨t+u,out,?_,?_,?_,cb',?_,fr.trans fr'⟩
    · simp only [Work.chunkBudget_cons,TimedBudget.calls,List.map_cons,List.sum_cons] at hu ⊢
      omega
    · simpa only [chunkBits,List.flatMap_cons,List.append_assoc,chunkSign,List.foldl_cons] using first.trans path
    · simpa only [chunkSlots,TeamEventRecords.historySlots,stamp,List.append_assoc] using wr'
    · simpa only [chunkSlots,TeamEventRecords.historySlots,stamp,List.append_assoc] using room'

/-- A complete accepting or deferred native chunk reaches precisely the designated
physical local close with its canonical final bank, at the timed-site budget. -/
theorem close_complete (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) (N : ℕ) (last : Bool)
    {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (TeamRAM.Event w)}
    (chunk : Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin)
    (live : Option (Fin p)) (closed : Closed P pub z fin live)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t out, t ≤ TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es ∧
      StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),chunkBits es++rest) base
        (loopLabel last (.close (chunkSign sg es) live),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = fin.bank pub z ∧ Framed base out := by
  obtain ⟨t,mid,ht,run,wr,cb,_,fr⟩ := chunk_run P lib mark N pub last chunk sg rs base rest safe clock ready meter space
  let sup : Supply := fun _ => false
  have hfin := (chunk.clock safe).2.2.1
  rcases closed with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · obtain ⟨u,q,b,hu,endRun,qeq,beq⟩ := stop_run P lib mark pub N z fin sup .accepted (.accept h) last
      (chunkSign sg es) _ mid rest hfin cb wr
    have same := beq (by decide)
    subst b
    change q = _ at qeq
    subst q
    refine ⟨t+u,mid,?_,run.trans endRun,wr,cb,fr⟩
    unfold TimedBudget.body Processor.Row.nativeCost; omega
  · obtain ⟨u,q,b,hu,endRun,qeq,beq⟩ := stop_run P lib mark pub N z fin sup .handoff (.handoff h) last
      (chunkSign sg es) _ mid rest hfin cb wr
    have same := beq (by decide)
    subst b
    change q = _ at qeq
    subst q
    refine ⟨t+u,mid,?_,run.trans endRun,wr,cb,fr⟩
    unfold TimedBudget.body Processor.Row.nativeCost; omega

/-- On every branch supply, the true processor has a complete finite block path.
No termination assumption is made on the unmetered private program. Accepted and
deferred paths expose the actual canonical records and registers; rejection reaches
the genuine pre-sort zero terminal. -/
theorem supplied_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) (hm : ∀ j, (lib j).alphabet.blank ≠ mark j)
    (N : ℕ) (last : Bool) (s : TeamOpcode.State w p r) (c : Window w) (u : Supply)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ es z fin v, Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin ∧
      Prefix u (chunkBits es) ∧ SupplyRun.Run P pub (fun j => TimedSupply.shadow N (lib j)) (N+1)
        z fin (drop u (chunkBits es).length) [] z fin v ∧
      ∃ t q out, t ≤ TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es ∧
        StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),chunkBits es++suffix) base
          (q,suffix) out ∧ outcome P lib mark last (chunkSign sg es) z.pc q v ∧ (v ≠ .reject →
        Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) (out ∘ loopPort) ∧
        out ∘ loopPort ∘ Port.clock = fin.bank pub z ∧ Framed base out) := by
  obtain ⟨es,z,fin,v,ch,pre,h⟩ := TimedSupply.exists_history P pub lib mark hm N s c u safe
  obtain ⟨t,mid,ht,run,wr,cb,_,fr⟩ := chunk_run P lib mark N pub last ch sg rs base suffix safe clock ready meter space
  obtain ⟨u',q,out,hu,endRun,ok,eq⟩ := stop_run P lib mark pub N z fin _ v h last (chunkSign sg es) _ mid suffix
    (ch.clock safe).2.2.1 cb wr
  refine ⟨es,z,fin,v,ch,pre,h,t+u',q,out,?_,run.trans endRun,ok,fun hgood => eq hgood ▸ ⟨wr,cb,fr⟩⟩
  unfold TimedBudget.body Processor.Row.nativeCost; omega

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyCubeSuffixRead

/-! # Reading the physically assembled cube operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit DiagonalTallyMaterialize

/-- All source words and earlier cell descriptors outside the count update survive. -/
theorem Frame.image_before (f : Frame) (d : ℕ) (m : ℕ → ℕ) {a : ℕ}
    (ha : a<f.start) (hn : a≠d+35) : f.image d m a=m a := by
  rw [Frame.image,Function.update_of_ne hn,written_before _ _ _ ha]

/-- The actual five-word write for each vertex is readable in native memory. -/
theorem Frame.image_field (f : Frame) (d : ℕ) (m : ℕ → ℕ) (hdis : d+35<f.start)
    {i k : ℕ} (hi : i<f.count) (hk : k<5) :
    f.image d m (f.start+5*i+k) = f.field d (5*i+k) := by
  rw [Frame.image,Function.update_of_ne (by omega),Nat.add_assoc,written_at _ _ _ (by omega)]

/-- The compiled suffix reaches the genuine chosen ID and the designated true and
zero literal words at each owned vertex. -/
theorem Frame.packetOperand_resident {w : ℕ} (f : Frame) (d : ℕ) (m mt : Memory w)
    (out : readings mt=f.image d (readings m)) (i : ℕ) (hi : i<f.count)
    (hdir : d+95<f.start) (hids : f.ids+f.count≤f.start) (hz : f.zeroAddr<f.start)
    (trueAddr : ℕ) (ht : trueAddr<f.start)
    (hidframe : f.ids+i≠d+35) (hzframe : f.zeroAddr≠d+35) (htframe : trueAddr≠d+35)
    (hptr : (m (d+82)).val=trueAddr) (hzero : (m f.zeroAddr).val=0)
    (hone : (m trueAddr).val=1) :
    (packetOperand f.parameters (f.ids+i) f.zeroAddr (d+82) trueAddr (m (f.ids+i)).val).resident
      mt (f.start+5*i) := by
  have load (a : ℕ) (ha : a<f.start) (hn : a≠d+35) : (mt a).val=(m a).val := by
    change readings mt a=readings m a
    rw [out,f.image_before _ _ ha hn]
  have row (k : ℕ) (hk : k<5) :
      (mt (f.start+5*i+k)).val = f.field d (5*i+k) := by
    change readings mt (f.start+5*i+k) = _
    rw [out,f.image_field _ _ (by omega) hi hk]
  have hdr := row 0 (by decide)
  have a := row 1 (by decide)
  have b := row 2 (by decide)
  have c := row 3 (by decide)
  have e := row 4 (by decide)
  simp [Frame.field,Nat.mul_add_div (by decide : 0<5)] at hdr a b c e
  change (mt (f.start+5*i)).val=f.parameters ∧ (mt (f.start+5*i+1)).val=f.ids+i ∧
    (mt (f.ids+i)).val=(m (f.ids+i)).val ∧ (mt (f.start+5*i+2)).val=d+82 ∧
    (mt (f.start+5*i+3)).val=d+82+1 ∧ (mt (f.start+5*i+4)).val=f.zeroAddr ∧
    (mt f.zeroAddr).val=0 ∧ (mt (d+82)).val=trueAddr ∧ (mt trueAddr).val=1 ∧ True
  exact ⟨hdr,a,load (f.ids+i) (by omega) hidframe,b,c,e,(load _ hz hzframe).trans hzero,
    (load (d+82) (by omega) (by omega)).trans hptr,(load _ ht htframe).trans hone,trivial⟩

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout

/-! # Individual words returned by the native declaration decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open Cube.SelectorRead Finset

/-- A visited dense entry is exactly its decoded upper value or lower zero. -/
theorem Layout.imageEntry (l : Layout) (old : ℕ → ℕ) {k : ℕ} (hk : k < l.entries) :
    l.image old l.entries (l.dense+k) = l.value old k := by
  simp [Layout.image,hk]

/-- The compact decoder stores the precise coordinate word at the secondary
header's fifth offset. -/
theorem Layout.finalCoordinate (l : Layout) (old : ℕ → ℕ)
    (dense : l.header+5 < l.dense ∨ l.dense+l.entries ≤ l.header+5)
    (totals : l.header+5 < l.totals ∨ l.totals+l.a ≤ l.header+5) :
    l.finalImage old (l.header+5) = (decoded old l.source l.cw).val := by
  simp only [Layout.finalImage,HeaderTotals.image,Layout.image,
    ite_eq_right (show ¬(l.totals ≤ l.header+5 ∧ l.header+5 < l.totals+l.a) by omega),
    ite_eq_right (show ¬(l.dense ≤ l.header+5 ∧ l.header+5 < l.dense+l.entries) by omega),ite_true]

/-- The subsequent column pass preserves each decoded dense word. -/
theorem Layout.finalEntry (l : Layout) (old : ℕ → ℕ) {k : ℕ} (hk : k < l.entries)
    (separate : l.dense+l.entries ≤ l.totals ∨ l.totals+l.a ≤ l.dense) :
    l.finalImage old (l.dense+k) = l.value old k := by
  simp only [Layout.finalImage,HeaderTotals.image,
    ite_eq_right (show ¬(l.totals ≤ l.dense+k ∧ l.dense+k < l.totals+l.a) by omega),l.imageEntry old hk]

/-- Each public total is the exact natural sum of the dense decoded values in its column. -/
theorem Layout.finalTotal (l : Layout) (old : ℕ → ℕ) {j : ℕ} (hj : j < l.a) :
    l.finalImage old (l.totals+j) = ∑ k ∈ range (l.d*l.d), l.value old (k*l.a+j) := by
  simp only [Layout.finalImage,HeaderTotals.image,ite_eq_left (show l.totals ≤ l.totals+j ∧ l.totals+j < l.totals+l.a by omega),
    Nat.add_sub_cancel_left,HeaderTotals.sumAt]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [Nat.add_assoc]
  apply l.imageEntry
  calc k*l.a+j < (k+1)*l.a := by rw [Nat.add_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right l.a hk

/-- Every word outside the coordinate cell, dense claimed rows, and totals is
preserved, including the actual-row table in a disjoint allocation. -/
theorem Layout.finalOutside (l : Layout) (old : ℕ → ℕ) {x : ℕ} (coordinate : x ≠ l.header+5)
    (dense : x < l.dense ∨ l.dense+l.entries ≤ x) (totals : x < l.totals ∨ l.totals+l.a ≤ x) :
    l.finalImage old x = old x := by
  simp only [Layout.finalImage,HeaderTotals.image,Layout.image,
    ite_eq_right (show ¬(l.totals ≤ x ∧ x < l.totals+l.a) by omega),
    ite_eq_right (show ¬(l.dense ≤ x ∧ x < l.dense+l.entries) by omega),ite_eq_right coordinate]

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout

/-! # Recovering the physical origin of every emitted vertex record

The compact packet rank counts successful earlier trials. Multiplying it
by the half-cube size and adding the local vertex rank gives the triple's
actual location in the owned directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex Finset

variable {n d blocks : ℕ}

private theorem retain (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) {k l : ℕ} (hkl : k ≤ l) :
    let st := rowImage (blocks := blocks) i pair high base stride width out initial
    (st k).1 ≤ (st l).1 ∧ ∀ a < (st k).1, (st l).2 a = (st k).2 a := by
  induction hkl with
  | refl => exact ⟨le_rfl,fun _ _ => rfl⟩
  | @step l _ ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair l with
    | none => exact ih
    | some p =>
      refine ⟨Nat.le_add_right_of_le ih.1,fun a ha => ?_⟩
      exact (image_outside _ _ _ _ _ _ _ a (.inl (ha.trans_le ih.1))).trans (ih.2 a ha)

/-- In the completed row, the three words at each dense rank are the bank of
the specified packet, its stored selector, and the canonical index of the
specified vertex at the local grouping symbol. -/
theorem rowImage_at (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) (j : Fin (2^n)) :
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    let bank := bankAt base stride p
    let sel := (SelectorRead.decoded initial bank width).val
    let a := out+3*(selectedPrefix (blocks := blocks) i pair t.val * 2^n+j.val)
    let M := (rowImage (blocks := blocks) i pair high base stride width out initial (packetTrials n d blocks)).2
    M a = bank ∧ M (a+1) = sel ∧ M (a+2) = (Tally.vertexOrder (n+1) (owned p i high j).val).val := by
  intro p bank sel a M
  let img := rowImage (blocks := blocks) i pair high base stride width out initial
  let v := img t.val
  have here : img (t.val+1) = appendPacket i high base stride width initial p v := by
    dsimp only [img]
    rw [rowImage, (selected_fields i pair t h).1]
  have ca : a = v.1+3*j.val := by
    dsimp only [a,v,img]
    rw [rowImage_cursor]
    ring
  have keep : ∀ a < (img (t.val+1)).1, (img (packetTrials n d blocks)).2 a = (img (t.val+1)).2 a :=
    (retain (blocks := blocks) i pair high base stride width out initial (k := t.val+1) (l := packetTrials n d blocks) t.isLt).2
  have below : a+2 < (img (t.val+1)).1 := by
    rw [here,ca]
    change _ < v.1+3*2^n
    have := j.isLt
    omega
  change (img _).2 a = _ ∧ (img _).2 (a+1) = _ ∧ (img _).2 (a+2) = _
  rw [keep a (by omega),keep (a+1) (by omega),keep (a+2) below,here,ca]
  obtain ⟨x,y,_⟩ := image_at j.isLt v.1 bank sel (2^i.val) (ownerBit i p.1.2 high).toNat v.2
  exact ⟨x,y,image_vertex p i high j v.1 bank sel v.2⟩

private theorem prefix_mono (i : Fin (n+1)) (pair : Symbols d) {k l : ℕ} (h : k ≤ l) :
    selectedPrefix (blocks := blocks) i pair k ≤ selectedPrefix (blocks := blocks) i pair l :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Nat.zero_le _

/-- The counter's emitted prefix ranks enumerate every compact packet slot
exactly once. The inverse exists because the strict row cardinality is exact. -/
noncomputable def densePacketEquiv (i : Fin (n+1)) (pair : Symbols d) :
    {t : Fin (packetTrials n d blocks) // packetTrialValid t} ≃ Fin (2*blocks*(d.choose 2)^n) := by
  let rank (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) : Fin (2*blocks*(d.choose 2)^n) :=
    ⟨selectedPrefix (blocks := blocks) i pair t.val.val,selectedPrefix_capacity i pair t.val t.property⟩
  refine Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y e
    have strict (u v : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) (h : u.val < v.val) :
        (rank u).val < (rank v).val := by
      have step : selectedPrefix (blocks := blocks) i pair (u.val.val+1) =
          selectedPrefix (blocks := blocks) i pair u.val.val+1 := by
        unfold selectedPrefix
        rw [sum_range_succ, (selected_fields i pair u.val u.property).1]
        rfl
      have le := prefix_mono (blocks := blocks) i pair (k := u.val.val+1) (l := v.val.val) h
      change selectedPrefix (blocks := blocks) i pair u.val.val < _
      rwa [step] at le
    obtain h | h | h := lt_trichotomy x.val y.val
    · exact ((strict x y h).ne (congrArg Fin.val e)).elim
    · exact Subtype.ext h
    · exact ((strict y x h).ne (congrArg Fin.val e.symm)).elim
  · exact (Fintype.card_congr (packetRowEquiv i pair)).trans ((card_packets_row i pair).trans (Fintype.card_fin _).symm)

/-- The equivalence uses the numeric prefix seen by the executable loop. -/
theorem densePacketEquiv_val (i : Fin (n+1)) (pair : Symbols d)
    (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
    (densePacketEquiv i pair t).val = selectedPrefix (blocks := blocks) i pair t.val.val := rfl

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamPrivateKeysView

/-! # Directed group views owning the private bits of a selected packet row

The two views of an increasing pair have distinct first symbols. A private
demand end or a non-cut supply belongs to the view at its own vertex. A
same-symbol singleton belongs to the repeated-symbol view. These addresses
are defined before mapping symbols to teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.VertexIndex

variable {n d blocks b h K s : ℕ} {select : Packet n d blocks → Selector n K h}

/-- Directed endpoint view of a strict unordered symbol pair. -/
def symbolView (pair : Symbols d) (high : Bool) : Fin d × Fin d :=
  if high then (pair.val.2,pair.val.1) else pair.val

/-- The packet and side of a genuine private packet bit. A cut bit is carried
on the common stream and therefore has no private packet view. -/
def packetBitView (i : Fin (n+1)) : Assignment.BitIndex b s select → Option (Packet n d blocks × Bool)
  | .inl _ => none
  | .inr (.inl (p,e,_)) => some (p,cornerBits p (Assignment.endVertex e) i)
  | .inr (.inr ⟨p,e,_⟩) => if e.2 = i then none else some (p,cornerBits p e.1 i)

/-- Directed scan address of any private key, including diagonal singleton slots. -/
def privateView (i : Fin (n+1)) (k : Assignment.BitIndex b s select) : Option (Fin d × Fin d) :=
  match k with
  | .inl z => if z.1.val.1 i = z.1.val.2 i then some (z.1.val.1 i,z.1.val.2 i) else none
  | .inr _ => (packetBitView i k).map (fun ph => symbolView (ph.1.1.1 i) ph.2)

private theorem symbolView_first (pair : Symbols d) (high : Bool) :
    (symbolView pair high).1 = (if high then pair.val.2 else pair.val.1) := by cases high <;> rfl

private theorem symbolView_ne (pair : Symbols d) (high : Bool) :
    (symbolView pair high).1 ≠ (symbolView pair high).2 := by
  cases high <;> first | exact pair.property.ne | exact pair.property.ne'

/-- The numerical order of the two symbols determines both the strict pair and its side. -/
theorem symbolView_inj {a c : Symbols d} {x y : Bool} (eq : symbolView a x = symbolView c y) :
    a = c ∧ x = y := by
  have hf := congrArg Prod.fst eq
  have hs := congrArg Prod.snd eq
  have ha := a.property
  have hc := c.property
  cases x <;> cases y <;> simp only [symbolView,Bool.false_eq_true,ite_false,ite_true] at hf hs ⊢
  · exact ⟨Subtype.ext (Prod.ext hf hs),trivial⟩
  · rw [hf,hs] at ha; exact (hc.not_gt ha).elim
  · rw [hf,hs] at ha; exact (hc.not_gt ha).elim
  · exact ⟨Subtype.ext (Prod.ext hs hf),trivial⟩

/-- The first symbol of the unique directed view has exactly the team prescribed
by the physical assignment. Shared keys satisfy neither side of this equivalence. -/
theorem route_private_iff_view {T : Type*} (i : Fin (n+1)) (owner : Fin d → T)
    (k : Assignment.BitIndex b s select) (team : T) :
    Assignment.route i owner k = .inr team ↔ ∃ v, privateView i k = some v ∧ owner v.1 = team := by
  rcases k with z | (⟨p,e,j⟩|⟨p,e,j⟩)
  · by_cases hz : z.1.val.1 i = z.1.val.2 i <;> simp [Assignment.route,privateView,hz]
  · simp [Assignment.route,privateView,packetBitView,symbolView_first,vertexLabel]
  · by_cases cut : e.2 = i <;> simp [Assignment.route,privateView,packetBitView,cut,symbolView_first,vertexLabel]

/-- Exactly the diagonal singletons can occur in the view of a repeated symbol. -/
theorem privateView_diagonal (i : Fin (n+1)) (k : Assignment.BitIndex b s select) (a : Fin d) :
    privateView i k = some (a,a) ↔
      ∃ z : SingleSlot n d blocks (h*b), k = .inl z ∧ z.1.val.1 i = a ∧ z.1.val.2 i = a := by
  cases k with
  | inl z =>
    by_cases eq : z.1.val.1 i = z.1.val.2 i
    · simp [privateView,eq]
    · simp [privateView,eq]
      intro ha hb
      exact eq (ha.trans hb.symm)
  | inr other =>
    simp only [privateView,Sum.inr_ne_inl,false_and,exists_false,iff_false]
    cases he : packetBitView i (.inr other) with
    | none => simp
    | some ph =>
      simp only [Option.map_some,Option.some.injEq]
      intro e
      exact symbolView_ne (ph.1.1.1 i) ph.2 ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)

/-- A key of a strict view has that row's packet and the advertised endpoint side. -/
theorem privateView_strict (i : Fin (n+1)) (k : Assignment.BitIndex b s select) (pair : Symbols d) (high : Bool) :
    privateView i k = some (symbolView pair high) ↔
      ∃ p : Packet n d blocks, p.1.1 i = pair ∧ packetBitView i k = some (p,high) := by
  cases k with
  | inl z =>
    simp [privateView,packetBitView]
    intro equal he
    have left := congrArg Prod.fst he
    have right := congrArg Prod.snd he
    exact symbolView_ne pair high (left.symm.trans (equal.trans right))
  | inr other =>
    simp only [privateView]
    cases e : packetBitView i (.inr other) with
    | none => simp
    | some ph =>
      simp only [Option.map_some,Option.some.injEq]
      constructor
      · intro eq
        obtain ⟨hp,hh⟩ := symbolView_inj eq
        exact ⟨ph.1,hp,Prod.ext rfl hh⟩
      · rintro ⟨p,hrow,hp⟩
        rw [hp]
        exact congrArg (fun sym => symbolView sym high) hrow

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end
