module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0185
public import OAI.Computability.BorderVNP.PlaneProof.S0167

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryRowFields

/-! # Word range of the seven fields of every populated delivery row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The fitted ends of the source arrays and the occupied receiving intervals
bound every word actually emitted in the compact directory. -/
theorem Layout.populated_words_fit_of_slabs (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W : ℕ} (teamsFit : d.teams ≤ 2^W) (procFit : d.processors ≤ 2^W)
    (fieldFit : d.fields ≤ 2^W) (literalFit : d.literal < 2^W)
    (cellFit : ∀ key, (d.keyPlacement pp lp key).1 < 2^W)
    (endFit : ∀ key, (d.keyPlacement pp lp key).2 + d.keyWidth key ≤ 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W := by
  let r := (d.directory pp lp)[i.val]
  have mem : r ∈ d.directory pp lp := List.getElem_mem i.isLt
  obtain ⟨j,hj,row,pos⟩ := (d.mem_directory_iff pp lp r).mp mem
  have team := (d.populated_team pp lp bounds.processors fields tails mem).trans_le teamsFit
  have ⟨proc,last⟩ := d.populated_source_bounds pp lp mem bounds.processors
    (e := r.width-1) (by omega)
  have procWord := proc.trans_le procFit
  have field : r.field < d.fields := by
    rw [← row]
    by_cases p : j < 2*d.entries
    · simpa only [Layout.row,p,ite_true,Layout.privateRow] using fields
    · simp only [Layout.row,p,ite_false,Layout.liveRow]
      exact Nat.mod_lt _ fields
  have fieldWord := field.trans_le fieldFit
  let b : d.CandidateBit pp lp := ⟨⟨j,hj⟩,⟨0,by change 0 < (d.row pp lp j).width; rwa [row]⟩⟩
  let x := d.destinationKey pp lp bounds b
  obtain ⟨hc,hs⟩ := d.destinationKey_placement pp lp bounds b
  change (d.row pp lp j).cell = (d.keyPlacement pp lp x.1).1 at hc
  change (d.row pp lp j).slot + 0 = (d.keyPlacement pp lp x.1).2 + x.2.val at hs
  rw [row] at hc hs
  have cellWord := hc ▸ cellFit x.1
  have slotWord := (Nat.add_lt_add_left x.2.isLt (d.keyPlacement pp lp x.1).2).trans_le (endFit x.1)
  change ∀ a ∈ r.words, a < 2^W
  intro a ha
  simp only [Row.words,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h <;> omega

/-- The polynomial room used by the native candidate loop also bounds the compact
output words. Placement offsets are inspected only at true private and live entries. -/
private theorem polynomial_fit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W cells pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (legal : ∀ key, (d.keyPlacement pp lp key).1 < cells)
    (occupied : ∀ k, (d.keyPlacement pp lp k).2 ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W := by
  let B := ISA.placementBound d pb lb extent
  have scalar : B < 2^W := by
    apply lt_of_le_of_lt _ room
    change B ≤ 32*(B+1)^4
    nlinarith [Nat.zero_le (B^4), Nat.zero_le (B^3), Nat.zero_le (B^2)]
  have teamsPos : 0 < d.teams := Nat.zero_lt_of_lt
    (d.populated_team pp lp bounds.processors fields tails (List.getElem_mem i.isLt))
  have tp : d.teams ≤ d.teams*d.processors :=
    Nat.le_mul_of_pos_right d.teams bounds.processors
  have pt : d.processors ≤ d.teams*d.processors :=
    Nat.le_mul_of_pos_left d.processors teamsPos
  have both : d.teams*d.processors ≤ d.teams*d.processors*d.fields :=
    Nat.le_mul_of_pos_right _ fields
  have allFields : d.fields ≤ d.teams*d.processors*d.fields :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos teamsPos bounds.processors)
  have pieces : d.teams*d.processors*d.fields ≤ d.candidates :=
    (Nat.le_mul_of_pos_right _ (show 0 < d.literal/d.block+2 from Nat.zero_lt_succ _)).trans (Nat.le_add_left ..)
  have candidates : d.candidates ≤ B := by dsimp [B,ISA.placementBound]; omega
  have literal : d.literal ≤ B := by dsimp [B,ISA.placementBound]; omega
  apply d.populated_words_fit_of_slabs pp lp bounds fields tails
    (tp.trans (both.trans (pieces.trans (candidates.trans scalar.le))))
    (pt.trans (both.trans (pieces.trans (candidates.trans scalar.le))))
    (allFields.trans (pieces.trans (candidates.trans scalar.le))) (literal.trans_lt scalar)
    (fun k => (legal k).trans_le cellsFit) _ i
  intro k
  apply le_trans _ scalar.le
  have offset := occupied k
  cases k <;> dsimp only [Layout.keyWidth] <;> dsimp only [B,ISA.placementBound] <;> omega

/-- The polynomial room used by the native candidate loop also bounds the compact
output words. Placement offsets are inspected only at true private and live entries. -/
theorem Layout.populated_words_fit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W cells pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (legal : ∀ key, (d.keyPlacement pp lp key).1 < cells)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W :=
  polynomial_fit d pp lp bounds fields tails cellsFit legal (fun key => by
    cases key with
    | inl j => exact privateRoom j.val j.isLt
    | inr pair =>
      obtain ⟨t,s⟩ := pair
      have lim := Nat.mul_le_mul_right d.sites t.isLt
      rw [Nat.succ_mul] at lim
      have hsite := s.isLt
      exact liveRoom (t.val*d.sites+s.val) (by omega)) room i

/-- In the physical bank image, both the row owner and its occupied offset follow
from the placement certificate and the actual per-cell size of the supplied data. -/
theorem BankPlacement.populated_words_fit {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (size : ∀ c, DataSlabs.size cell width c ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W :=
  polynomial_fit d pp lp bounds fields tails cellsFit
    (fun k => by rw [place.entry k]; exact (cell (place.key k)).isLt)
    (fun k => by
      rw [place.entry k]
      exact (Nat.le_add_right ..).trans ((DataSlabs.base_end_le cell id width (place.key k)).trans (size _)))
    room i

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelNetworkRun

/-! # Lemma 8.2 on the actual public memory of a packed network

The deterministic program reads the compressed cable and delivery arrays and writes a label
word for each cell. Decoding those words gives the two capacity bounds needed for packet routing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.BurstRAM RoutingISA Crossing MeanChoice LabelIndex Finset

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Decode the product label stored at a cell's real output address. -/
def memoryLabel {w k : ℕ} (mt : Memory w) (lab : ℕ) (cells : Cell ≃ Fin k)
    (a d : ℕ) (hd : 0 < d) (c : Cell) : Label (a+1) d :=
  decodeProduct a d hd (Fin.ofNat (d^(a+1)-1+1) (mt (lab+(cells c).val)).val)

/-- Correctness of the complete fixed program on the actual network. Both traffic bounds
apply to the product labels decoded from its output words, and those words are precisely the
chosen numeric labels. -/
theorem native_packed_labels {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a d : ℕ) (hd : 0 < d) (reg : Bank w) (mem : Memory w) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(a+1))) :
    let m := readings mem
    let base := (pub 0).val
    let l := layout base m
    let lab := m (base+48)
    ∀ (ep : Endpoints l m) (cells : Cell ≃ Fin l.cells)
      (edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount) (dataOrd : A ↪ Fin l.deliveryCount),
      RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd) →
      Allocated l → l.labels = d^(a+1) → lab+l.cells ≤ l.heads → base+56 < l.heads →
      l.dataMean+l.labels ≤ 2^w → wordEnvelope l.labels (inputWidth l m) < 2^w →
      ∃ tr out mt, Runs pub macros directoryProgram reg mem tr out mt ∧
        traceCost tr ≤ directoryTicks l (d^(a+1)-1) m ∧
        (∀ c, (mt (lab+(cells c).val)).val = (meanPackedCodes N cell recv dataWidth
          ((List.finRange l.cells).map cells.symm) (d^(a+1)-1) c).val) ∧
        (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
          (fun b : LiveBit N cell => crossDst N cell b.1) u v) (memoryLabel mt lab cells a d hd) ≤ 4*W/(d^(a+1) : ℕ)^2) ∧
        (∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
          (memoryLabel mt lab cells a d hd) ≤ 4*W/(d^(a+1) : ℕ)) ∧ ∀ addr < lab, mt addr = mem addr := by
  intro m base l lab ep cells edgeOrd dataOrd place al hz sep frame addresses cap
  let z := d^(a+1)-1
  have positive := pow_pos hd (a+1)
  have alphabet : l.labels = z+1 := by dsimp [z]; omega
  obtain ⟨tr,out,mt,run,cost,_,labels,off⟩ := native_table_codes pub macros z reg mem ep al alphabet sep frame addresses cap
  change ∀ c : Fin l.cells, (mt (lab+c.val)).val = (tableCodes l m ep z c).val at labels
  have numbers : tableCodes l m ep z = meanPackedCodes N cell recv dataWidth ((List.finRange l.cells).map cells.symm) z ∘ cells.symm := tableCodes_eq_meanPackedCodes N cell recv dataWidth l m ep cells place z
  have trueLabel : memoryLabel mt lab cells a d hd = fun c => decodeProduct a d hd (tableCodes l m ep z (cells c)) := by
    funext c
    unfold memoryLabel
    apply congrArg (decodeProduct a d hd)
    apply Fin.ext
    change (mt (lab+(cells c).val)).val%(z+1) = (tableCodes l m ep z (cells c)).val
    rw [labels (cells c),Nat.mod_eq_of_lt (tableCodes l m ep z (cells c)).isLt]
  obtain ⟨cable,data⟩ := tableCodes_balanced N cell recv dataWidth l m ep cells place a d hd budget
  refine ⟨tr,out,mt,run,cost,?_,trueLabel ▸ cable,trueLabel ▸ data,off⟩
  intro c
  simpa only [numbers,Function.comp_apply,Equiv.symm_apply_apply] using labels (cells c)

/-- The native initialization, trial, and commit clock is strictly below the bound in Lemma
8.2 at the sparse cell and descriptor scales. The threshold is independent of the public
array contents, the team size, and every allocation within the displayed caps. -/
theorem eventually_native_label_ticks {α : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (B C : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, ∀ (r degree z : ℕ) (l : Layout) (m : ℕ → ℕ), 1 ≤ r →
      (l.cells : ℝ) ≤ C*r*(n : ℝ)^(9/10 : ℝ) → (degree : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(l.cells+1)*(degree+1) →
      l.labels = labelCount α a n → l.labels = z+1 → (directoryTicks l z m : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  filter_upwards [eventually_scanEnvelope hα a small (600*B) C] with n bound
  intro r degree z l m hr cells sparse counts hlabel hz
  have ticks := directoryTicks_le_envelope l m z B degree hz counts
  rw [hlabel] at ticks
  exact (Nat.cast_le.mpr ticks).trans_lt (bound r l.cells degree hr cells sparse)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end
