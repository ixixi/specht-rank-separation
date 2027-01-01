module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0114
public import OAI.Computability.BorderVNP.PlaneProof.S0175
public import OAI.Computability.BorderVNP.PlaneProof.S0176
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0139
public import OAI.Computability.BorderVNP.PlaneProof.S0123
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0117

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingWireReads

/-! # Native reads of the header, two transmission legs and padding

The routing program reads words of initialized RAM at physical processor addresses.
The wire-layout equivalence identifies each such word with its Boolean component
in the common exterior assignment, including at the higher endpoint of a block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (L : WireLayout (R+1) r link) (u v : Fin (R+1)) (hne : u ≠ v) (pin : Fin d → Bool)
  (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
  (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)

private theorem exterior_region (b : Block (R+1)) (z : L.Slot b) :
    ext (b,L.coordinates b z) = L.regionValues (L.exteriorEquiv ext) b z := by
  have h := congrFun (L.exteriorEquiv.symm_apply_apply ext) (b,L.coordinates b z)
  change L.regionValues _ b ((L.coordinates b).symm (L.coordinates b z)) = _ at h
  simpa only [Equiv.symm_apply_apply] using h.symm

include physical

/-- Physical RAM read for any of the four regions of the actual unordered block. -/
theorem Wiring.read_message_region (hw : 0 < w) (z : L.Slot (blockOf u v hne)) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val
      (L.position (blockOf u v hne) z).val) =
      (L.regionValues (L.exteriorEquiv ext) (blockOf u v hne) z).toNat := by
  exact (G.read_exterior_val hw u v hne pin ext ibase hbase starbase m physical _).trans
    (congrArg Bool.toNat (exterior_region L ext (blockOf u v hne) z))

/-- The actual processor RAM prefix returns the broadcast component of its shared block. -/
theorem Wiring.read_message_header (hw : 0 < w) (i : Fin L.header) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val i.val) =
      ((L.exteriorEquiv ext).broadcast (blockOf u v hne) i).toNat :=
  G.read_message_region L u v hne pin ext ibase hbase starbase m physical hw (.inl i)

/-- The actual padding scan reads each bit of the unused suffix in its native order. -/
theorem Wiring.read_message_padding (hw : 0 < w) (i : Fin (L.slack (blockOf u v hne))) :
    let b := blockOf u v hne
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val
      (L.header + (legLoad L.three L.width b.val.1 b.val.2 +
        (legLoad L.three L.width b.val.2 b.val.1 + i.val)))) =
      ((L.exteriorEquiv ext).padding ⟨b,i⟩).toNat :=
  G.read_message_region L u v hne pin ext ibase hbase starbase m physical hw (.inr (.inr (.inr i)))

/-- With the genuine prefix and total tables installed, the processor at the specified
endpoint reads exactly its oriented hop. The same physical word is visible to its relay. -/
theorem Wiring.read_message_leg (hw : 0 < w) {endpoint relay : Fin (R+1)}
    (p : Hop L.three L.width endpoint relay)
    (shared : blockOf u v hne = blockOf endpoint relay (hop_ne_relay p))
    (pub : Arg → ℕ) (tab : AddressTables L.three L.width pub (readings m))
    (head : frameField pub (readings m) 5 = L.header) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val
      (legPosition pub (readings m) endpoint relay p.1 (p.2.val / ((R+1)-2)))) =
      ((L.exteriorEquiv ext).hop endpoint relay p).toNat := by
  rw [tab.legPosition_eq p, head]
  rcases lt_or_gt_of_ne (hop_ne_relay p) with huv | hvu
  · let b : Block (R+1) := ⟨(endpoint,relay),huv⟩
    have hslot : blockOf endpoint relay (hop_ne_relay p) = b := by simp [blockOf,b,huv]
    have hread := G.read_exterior_val hw u v hne pin ext ibase hbase starbase m physical
      (L.position b (.inr (.inl p)))
    rw [shared, hslot] at hread
    have he := congrArg Bool.toNat (exterior_region L ext b (.inr (.inl p)))
    change _ = ((L.exteriorEquiv ext).hop endpoint relay p).toNat at he
    simpa only [L.position_low, b, ite_eq_right (not_lt_of_gt huv), Nat.add_zero, Nat.zero_add, Nat.add_comm] using hread.trans he
  · let b : Block (R+1) := ⟨(relay,endpoint),hvu⟩
    have hslot : blockOf endpoint relay (hop_ne_relay p) = b := by simp [blockOf,b,not_lt_of_gt hvu]
    have hread := G.read_exterior_val hw u v hne pin ext ibase hbase starbase m physical
      (L.position b (.inr (.inr (.inl p))))
    rw [shared, hslot] at hread
    have he := congrArg Bool.toNat (exterior_region L ext b (.inr (.inr (.inl p))))
    change _ = ((L.exteriorEquiv ext).hop endpoint relay p).toNat at he
    simpa only [L.position_high, b, ite_eq_left hvu, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hread.trans he

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataStep

/-! # A native delivery-record write -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.Directory.ISA (pushWords putWords pushWords_runs)
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- The body performs the actual owner-directory lookup and seven stores. Only
the output region is changed. Its runtime is independent of the bit width of the row. -/
theorem step_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {d : Layout} {i : ℕ} (h : Prepared d i (readings s)) (fit : RowFits w d (readings m) i)
    (room : d.output+(i+1)*7 < 2^w) :
    let r := demandAt (readings m) (d.input+i*7)
    let mt := putWords m (d.output+i*7) ((record d (readings m) r).map (word w))
    ∃ es t, Runs pub macros step s m es t mt ∧ Prepared d (i+1) (readings t) ∧
      traceCost es ≤ step.slots := by
  intro r mt
  obtain ⟨es,a,calcRun,costA,ha⟩ := compute.runReadOnly pub macros m s (compute_safe _ _ _ h fit)
  have eq (j : Reg) (hj : j.val < 22) : a j = s j :=
    Fin.ext ((congrFun ha j).trans (compute.evalNat_protected _ _ _ (lo := 22) (by decide) j hj))
  have out : a 20 = word w (d.output+i*7) := by
    apply Fin.ext
    rw [eq 20 (by decide),word_val _ _ (by omega)]
    exact h.cursor
  have one : a 1 = 1 := by
    apply Fin.ext
    rw [eq 1 (by decide),Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w)]
    exact h.constants.2.1
  have regVals : columns.map a = (record d (readings m) r).map (word w) := by
    have hn : columns.map (readings a) = record d (readings m) r := ha ▸ compute_eval _ _ _ h
    rw [← hn,List.map_map]
    exact List.map_congr_left (fun i _ => (Fin.ofNat_val_eq_self (a i)).symm)
  let addr := d.output+i*7
  obtain ⟨fs,storeRun,costB⟩ := pushWords_runs pub macros columns a m addr out one
    (by change d.output+i*7+7 < 2^w; omega) (by decide)
  rw [regVals] at storeRun
  let b := Function.update a 20 (word w (addr+7))
  let t := Function.update b 10 (b 10 + b 1)
  have inc : Runs pub macros (.binary .add 10 10 1) b mt [tick w] t mt := Runs.localStep _ rfl rfl
  refine ⟨_,t,calcRun.seq (storeRun.seq inc),?_,?_⟩
  · have same (j : Reg) (hj : j.val < 10) : readings t j = readings s j := by
      simp only [readings,t,b,Function.update_of_ne (by intro e; subst j; omega : j ≠ 10),
        Function.update_of_ne (by intro e; subst j; omega : j ≠ 20), eq j (by omega)]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)] using h.constants
    · simpa only [same 4 (by decide),same 5 (by decide),same 6 (by decide)] using h.input
    · simpa only [same 7 (by decide),same 8 (by decide),same 9 (by decide)] using h.source
    · have iv : (s 10).val = i := h.index
      have hw : 1 < 2^w := by omega
      simp [readings,t,b,eq 10 (by decide),one,Fin.val_add,iv,
        Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]
    · change (Function.update b 10 (b 10+b 1) (20 : Reg)).val = _
      rw [Function.update_of_ne (by decide : (20 : Reg) ≠ 10)]
      change (word w (addr+7)).val = _
      rw [word_val _ _ (by dsimp [addr]; omega)]
      dsimp [addr]; omega
  · rw [cost_append,cost_append,costB]
    change traceCost es + (15+1) ≤ compute.slots+(15+1)
    omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSourceRegion

/-! # Every populated literal or pin source is in its initialized processor array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0174 (tail_field_bounds)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0165 (literal_address_lt)

private theorem live_offset (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (he : e < (d.liveRow lp t p f k).width) : (d.liveRow lp t p f k).offset + e < d.literal := by
  let a := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let s := slice a d.literal d.block k
  change e < s.2 at he
  obtain ⟨_,hi,_,_⟩ := (mem_slice_iff a d.literal d.block k (s.1+e)).mp
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left he _⟩
  change s.1+e < a+d.literal at hi
  change s.1-a+e < d.literal
  have h : a ≤ s.1 := le_max_left ..
  omega

/-- Compaction can remove empty slices, but every represented bit refers to a true
processor and to a fitted lane of its source field. -/
theorem Layout.populated_source_bounds (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width) :
    r.processor < d.processors ∧ r.offset+e < d.literal := by
  obtain ⟨i,_,rfl,_⟩ := (d.mem_directory_iff pp lp r).mp hr
  by_cases part : i < 2*d.entries <;> simp only [row,part,ite_true,ite_false] at he ⊢
  · exact ⟨Nat.mod_lt _ hp,(tail_field_bounds d pp _ _ _ he).2⟩
  · exact ⟨Nat.mod_lt _ hp,live_offset d lp _ _ _ _ _ he⟩

/-- Source-address protection requires just the ends of the processor input and
substitution arrays, uniformly in all populated data rows. -/
theorem Layout.source_below (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width)
    (L : Pins.Layout) (processors : d.processors = L.processors) (literal : d.literal = L.literal)
    (origin : ℕ) (input : L.processors*L.stride ≤ origin) (substitute : L.ibase+L.count ≤ origin) :
    r.sourceBase L + e < origin := by
  obtain ⟨pproc,off⟩ := d.populated_source_bounds pp lp hr hp he
  rw [processors] at pproc
  rw [literal] at off
  by_cases fld : r.field = 0
  · simpa [Row.sourceBase,fld,Nat.add_assoc] using (literal_address_lt L pproc off).trans_le input
  · have h : r.processor*L.literal+(r.offset+e) < L.count :=
      (Nat.add_lt_add_left off _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.literal pproc)
    simpa [Row.sourceBase,fld,Nat.add_assoc] using (Nat.add_lt_add_left h L.ibase).trans_le substitute

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeGuessImage

/-! # The substituted row and original live column on every pin-preparation return

The single fixed-length local choice on team zero and the empty choice on other teams
give an exact path bijection. Its memory image contains the clamped substituted row
at every physical slot and the unchanged original column at each real lead-team slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator

variable {w R r t d link inner n : ℕ} {Edge : Type}

/-- One actual native pin return per substituted row on the lead team, with its genuine
original column and every prescribed zero in the resulting physical RAM image. -/
theorem Wiring.guessImageEquiv (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    let L := G.pinLayout u ibase hbase starbase
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    Frame L (readings pub) (readings m) → (pub 0).val+24 < 2^w →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count → LoopFits w L → Separated L →
    ∃ E : (Fin L.guessWidth → Bool) ≃ Returns preparePins pub mac s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost (E b).val.1 ≤ pinSetup.slots+17*L.count+1 ∧
      (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count ∧
      (∀ i < L.count, (E b).val.2.2 (ibase+i) = TeamTapeInputEmit.word w (extendGuess b i).toNat) ∧
      (u = 0 → ∀ i : Fin d, (E b).val.2.2 (hbase+i.val) = TeamTapeInputEmit.word w (pin i).toNat) := by
  intro L physical frame hf hs hc room fits sep
  obtain ⟨E,effects⟩ := preparePins_exact L pub mac m s frame hf (Nat.succ_pos _) hs hc room fits
  refine ⟨E,?_⟩
  intro b
  obtain ⟨bits,cost,_,_,mem⟩ := effects b
  refine ⟨bits,cost,mem,?_,?_⟩
  · intro i hi
    apply (congrFun mem (ibase+i)).trans
    change preparedMemory L (extendGuess b) m L.count (L.ibase+i) = _
    rw [preparedMemory_substitute L _ _ sep le_rfl hi]
    by_cases active : L.active i
    · rw [ite_eq_left active]
    · have outside : ¬ i < L.guessWidth := by
        unfold Layout.guessWidth
        split_ifs with hz
        · exact fun h => active ⟨hz,h⟩
        · omega
      simp [active,extendGuess,outside,TeamTapeInputEmit.word]
  · intro lead i
    apply (congrFun mem (hbase+i.val)).trans
    have live : L.active i.val := ⟨congrArg Fin.val lead,i.isLt⟩
    have inside : i.val < L.count := i.isLt.trans_le room
    change preparedMemory L (extendGuess b) m L.count (L.hbase+i.val) = _
    rw [preparedMemory_liveCopy L _ _ sep le_rfl inside live]
    change m (livePinAddress (R+1) (G.program.length+t) link i.val) = _
    rw [G.read_liveBit u pin ext ibase hbase starbase m physical i.val inside]
    simp [liveBit,lead,i.isLt]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterRawSingletonFrame

/-! # Write confinement for singleton scatters on arbitrary routed words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM DiagonalResidueRAM
/-- Inverting a real singleton family scatter gives its exact write interval without
any precondition on the routed source. -/
theorem scatterSingle_raw_outside {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt} (bank alphabet len u v : ℕ)
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) (run : Runs pub mac scatterSingle r m es t mt) :
    ∀ x, x < singleBase bank alphabet len u v ∨ singleBase bank alphabet len u v+len ≤ x → mt x = m x := by
  obtain ⟨_,r',m',_,_,init,body⟩ := seq_split run
  obtain ⟨_,z,native,_,dst,stop,one,_⟩ := startSingle_run pub mac r m bank alphabet len u v ru rv rl
    alphabetAt bankAt frameFit keyFit destFit
  obtain ⟨_,rfl,rfl⟩ := native.unique_of_deterministic (by decide) init
  obtain ⟨ds,modes,_,_,image⟩ := (singleBody_iff len _ z m one dst stop destFit).mp body
  have size : ds.length = len := by simpa only [List.length_map,List.length_replicate] using congrArg List.length modes
  intro x hx
  rw [image]
  exact (result_frame ds z m _ one dst (size ▸ destFit.le)).2.2.1 x (size ▸ hx)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end
