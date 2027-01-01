module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0408
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0414
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0361
public import OAI.Computability.BorderVNP.PlaneProof.S0344

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryTables

/-! # The terminal site table for the native history-operand lookup

A single batched read decodes the terminal raw owner pins. The same decoded bus
feeds a segmented box-prefix scan whose per-site widths come from the public box
schedule. One address-view frame provides the bit starts and remains available
in full to the other consumers of terminal geometry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.TerminalTable

open Crossing Packing CellAddressCircuit CellAddresses Inherited FrozenTape CellSparse CellSparse.Packet
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0386 (site)

variable {a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

include F in
omit [Fintype σ] in
private theorem cellRoom : C ≤ 2^k := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective F.cells F.cells.injective

private def decoded (v : ℕ) : ℕ := ∑ c : Fin C, if (F.cells c).val=v then c.val else 0

omit [Fintype σ] in
private theorem decoded_at (c : Fin C) : decoded F (F.cells c).val = c.val := by
  classical
  simp [decoded,Fin.val_inj,F.cells.injective.eq_iff]

omit [Fintype σ] in
private theorem decoded_small (cpos : 0<C) (v : ℕ) : decoded F v < C := by
  by_cases valid : ∃ c, (F.cells c).val=v
  · obtain ⟨c,rfl⟩ := valid
    exact (decoded_at F c) ▸ c.isLt
  · have miss (c : Fin C) : (F.cells c).val≠v := fun h => valid ⟨c,h⟩
    simpa [decoded,miss] using cpos

/-- Finite cell of every raw padded site key. Missing cell codes decode to zero. -/
def cell (cpos : 0<C) (x : σ → Bool) (i : Fin a) : Fin C :=
  ⟨decoded F (value (x ∘ F.owner i)),decoded_small F cpos _⟩

/-- Decode all site rows by querying the public cell-code directory once. -/
noncomputable def owners : Frame σ (Fin a × Fin k) :=
  queries (layout (Fin C) (Fin a)) (fun c => fixed (F.cells c))
    (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j))

private theorem owner_value (cpos : 0<C) (x : σ → Bool) (i : Fin a) :
    value (fun j => (owners F).eval x (i,j)) = (cell F cpos x i).val := by
  have fits (v : ℕ) : decoded F v < 2^k := (decoded_small F cpos v).trans_le (cellRoom F)
  simpa only [owners,cell,decoded,wordValue,fixed,StatementCircuit.Expr.eval,value_encode,Fin.val_castLE,Function.comp_def]
    using queries_value (layout (Fin C) (Fin a)) (fun c => fixed (σ := σ) (F.cells c))
      (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j)) x
      (by intro v; simpa only [decoded,fixed_value,Fin.val_castLE] using fits v) i

private theorem owners_size : (owners F).size ≤ lookupCost C a k k := by
  have h := queries_size (layout (Fin C) (Fin a)) (fun c => fixed (σ := σ) (F.cells c))
    (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j)) 1 le_rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [owners,lookupCost,Fintype.card_fin,Nat.mul_one] using h

private noncomputable def counts (boxes : Fin a → List (Source.Box Orig)) :
    Frame (Fin a × Fin k) (BankBoxOrdinal.Input a k w) :=
  (Frame.initial id).step fun ij => ij.2.elim (fun j => .input (ij.1,j))
    (fixed (Fin.ofNat (2^w) (boxes ij.1).length))

private theorem counts_size (boxes : Fin a → List (Source.Box Orig)) :
    (counts (k := k) (w := w) boxes).size ≤ a*(k+w) := by
  unfold counts
  apply (Frame.step_size_le _ _ 1 (fun ⟨i,j⟩ => by cases j <;> exact le_rfl)).trans
  simp [BankBoxOrdinal.Input]

private noncomputable def boxBank (boxes : Fin a → List (Source.Box Orig)) :
    Frame σ ((Fin a × Fin k) ⊕ (Fin a × Fin w)) :=
  (((BankBoxOrdinal.frame a k w).subst (counts boxes)).withInput).subst (owners F)

/-- Shared output bank for physical addresses, decoded owner keys and box ordinals. -/
abbrev Outputs (a m n C k w : ℕ) :=
  (CellAddressViews.View a m n C × Fin w) ⊕ ((Fin a × Fin k) ⊕ (Fin a × Fin w))

/-- Evaluate the actual address-view frame and the box-prefix frame from the same
terminal input. The address, port, and region views survive for downstream users. -/
noncomputable def bank (boxes : Fin a → List (Source.Box Orig)) :
    Frame σ (Outputs a m n C k w) := parallelFrame (CellAddressViews.frame F) (boxBank F boxes)

/-- Physical pin selection used as the table field of the history's native access. -/
def pin (i : Fin a) : Column k w → Outputs a m n C k w
  | .inl j => .inr (.inl (i,j))
  | .inr (false,j) => .inl (.inr (.inl i),j)
  | .inr (true,j) => .inr (.inr (i,j))

/-- Install the table-pin selection on the joint raw-plus-terminal frame used by
the native lookup. The immutable history, binding, scalar, and validity pins
are retained from the same upstream computation. -/
def access {R B U V E : Type} {h t : ℕ} (historical : Pins R B h → σ) (binding : Pins U V t → σ)
    (field : E × Fin w → σ) (valid zero : σ) :
    Access R B U V E (σ ⊕ Outputs a m n C k w) a h t k w where
  history z := .inl (historical z)
  binding z := .inl (binding z)
  table i z := .inr (pin i z)
  field z := .inl (field z)
  valid := .inl valid
  zero := .inl zero

variable (boxes : Fin a → List (Source.Box Orig))

/-- Reading the owner column identifies the actual real cell on every padded site ID. -/
theorem bank_cell (cpos : 0<C) (x : σ → Bool) (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inl j))) = (cell F cpos x i).val := by
  simpa only [bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inl]
    using owner_value F cpos x i

/-- Actual bit-start operand of any table row, including the zero-width padded rows. -/
noncomputable def bitStart (x : σ → Bool) (i : Fin a) :=
  value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl i),j))

/-- The bit-start pin reads the terminal physical address scan at its stable site ID. -/
theorem bank_bits (x : σ → Bool) (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inr (false,j)))) = bitStart F x i := by
  simp only [bank,pin,parallelFrame_eval_inl,bitStart]

/-- The merged box prefix of the actual static one-copy tables at the decoded cell keys. -/
def boxStart (cpos : 0<C) (x : σ → Bool) (i : Fin a) :=
  BankBoxOrdinal.base (fun j => (cell F cpos x j).val) (fun j => (boxes j).length) i

private theorem counts_values (cpos : 0<C) (x : σ → Bool)
    (room : ∀ c, (BankBoxOrdinal.table (fun j => (cell F cpos x j).val) boxes c).length < 2^w) :
    let z := (counts (w := w) boxes).eval ((owners F).eval x)
    (∀ i, BankBoxOrdinal.ownerWord z i = (cell F cpos x i).val) ∧
      ∀ i, BankBoxOrdinal.countWord (w := w) z i = (boxes i).length := by
  intro z
  constructor
  · intro i
    simpa only [z,counts,BankBoxOrdinal.ownerWord,Frame.step_eval,Sum.elim_inl,StatementCircuit.Expr.eval,
      Frame.initial_eval,id_eq] using owner_value F cpos x i
  · intro i
    have small := Finset.single_le_sum (s := Finset.univ)
      (f := fun u : Fin a => if (cell F cpos x u).val=(cell F cpos x i).val then (boxes u).length else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have fits := room (cell F cpos x i).val
    rw [BankBoxOrdinal.table_length] at fits
    have len : (boxes i).length < 2^w := (by simpa only [ite_true] using small : (boxes i).length ≤ _).trans_lt fits
    simp only [z,counts,BankBoxOrdinal.countWord,Frame.step_eval,Sum.elim_inr,fixed,StatementCircuit.Expr.eval,
      value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt len]

/-- The physical box-prefix scan gives every padded site its true merged base,
using the raw owner inputs and the once-serialized box counts. -/
theorem bank_boxes (cpos : 0<C) (x : σ → Bool)
    (room : ∀ c, (BankBoxOrdinal.table (fun j => (cell F cpos x j).val) boxes c).length < 2^w)
    (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inr (true,j)))) = boxStart F boxes cpos x i := by
  let z := (counts (w := w) boxes).eval ((owners F).eval x)
  obtain ⟨ho,hc⟩ := counts_values F boxes cpos x room
  have sums (c : ℕ) : (∑ u, if BankBoxOrdinal.ownerWord z u = c then BankBoxOrdinal.countWord z u else 0) < 2^w := by
    simpa only [z,ho,hc,BankBoxOrdinal.table_length] using room c
  have pre := BankBoxOrdinal.frame_value z sums i
  simpa only [bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inr,
    z,funext ho,funext hc,boxStart] using pre

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (actual : N.Site → Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (state : N.Site → Site) {x : σ → Bool}

omit [Fintype P] [Fintype σ] in
/-- On live sites, the raw physical representation identifies the decoded owner. -/
theorem cell_live (cpos : 0<C)
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (v : N.Site) : cell F cpos x (siteID v) = actual v := by
  apply Fin.ext
  change decoded F (value (x ∘ F.owner (siteID v))) = _
  rw [physical.owner,decoded_at]

/-- The final typed private-bank address at a live site, expressed using the
natural cell names of the history initializer. -/
theorem bitStart_live
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N actual c+siteSize N actual c (fun v => (state v).size)+suppliedSize N actual c < 2^w)
    (v : N.Site) : bitStart F x (siteID v) =
      siteBase N (fun z => (actual z).val) (actual v).val siteID (fun z => (state z).size) ⟨v,rfl⟩ := by
  exact (CellAddressViews.site_value N actual _ siteID edgeID portID F physical fit v).trans
    (site N actual (actual v) siteID state ⟨v,rfl⟩).symm

omit [Fintype P] [Fintype σ] in
/-- For any resolved site table (in particular the original-box roster), the
computed merged prefix equals the one used by the genuine network's final cell. -/
theorem boxStart_live (cpos : 0<C) (x : σ → Bool) (fs : Orig → List CellSparse.Factor)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (v : N.Site) :
    boxStart F boxes cpos x (siteID v) = FinalCell.firstBox siteID (fun j => (cell F cpos x j).val) state v := by
  have len (i : Fin a) := congrArg List.length (resolved i)
  simp only [List.length_map] at len
  simp only [boxStart,FinalCell.firstBox,funext len]

/-- The three columns of the real terminal site table on a represented physical
branch. Box room is measured in the true occupied network-site roster. -/
theorem bank_live (cpos : 0<C) (fs : Orig → List CellSparse.Factor)
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (fit : ∀ c, guessedSize N actual c+siteSize N actual c (fun v => (state v).size)+suppliedSize N actual c < 2^w)
    (boxFit : ∀ c, (BankBoxOrdinal.table (fun i => (cell F cpos x i).val)
      (FinalCell.slots siteID (fun v => (state v).boxes)) c).length < 2^w) (v : N.Site) :
    let read := (bank F boxes).eval x
    value (fun j => read (pin (siteID v) (.inl j))) = (actual v).val ∧
    value (fun j => read (pin (siteID v) (.inr (false,j)))) =
      siteBase N (fun z => (actual z).val) (actual v).val siteID (fun z => (state z).size) ⟨v,rfl⟩ ∧
    value (fun j => read (pin (siteID v) (.inr (true,j)))) =
      FinalCell.firstBox siteID (fun j => (cell F cpos x j).val) state v := by
  intro read
  refine ⟨(bank_cell F boxes cpos x _).trans (congrArg Fin.val (cell_live F N actual siteID edgeID portID state cpos physical v)),
    (bank_bits F boxes x _).trans (bitStart_live F N actual siteID edgeID portID state physical fit v),?_⟩
  let z := (counts (w := w) boxes).eval ((owners F).eval x)
  have len (i : Fin a) : (boxes i).length = (FinalCell.slots siteID (fun v => (state v).boxes) i).length := by
    simpa only [List.length_map] using congrArg List.length (resolved i)
  have room (c : ℕ) : (BankBoxOrdinal.table (fun i => (cell F cpos x i).val) boxes c).length < 2^w := by
    simpa only [BankBoxOrdinal.table_length,len] using boxFit c
  obtain ⟨ho,hc⟩ := counts_values F boxes cpos x room
  have scan := FinalCell.firstBox_frame siteID (fun i => (cell F cpos x i).val) state z ho
    (fun i => (hc i).trans (len i)) boxFit v
  simpa only [read,bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inr,z] using scan

/-- Gate count of the full physical table and its retained address views is
linear in the sewn site, edge, port, and cell rows times a cubic width factor. -/
theorem bank_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (bank F boxes).size ≤ 5500*R*(W+1)^3 := by
  have view := LayerRows.cellView_cubic F rows widths
  have addRows : C+a+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have sourceRows : a+1 ≤ R := by omega
  have wb := (Nat.clog_mono_right 2 (by omega : a ≤ R)).trans widths.2.2.2
  have wl := (Nat.clog_mono_right 2 (by omega : C+a ≤ R)).trans widths.2.2.2
  have own := (owners_size F).trans (lookupCost_cubic C a k k W wl widths.2.1 widths.2.1)
  have ownCap := own.trans (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 1000 addRows))
  have per : BankBoxOrdinal.laneCost (Nat.clog 2 a) k w ≤ 500*(W+1)^3 := by
    unfold BankBoxOrdinal.laneCost
    calc
      _ ≤ ((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+40*W+63)+W^2*(24*(W+W)+1) := by
        obtain ⟨_,hk,hw,_⟩ := widths; gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have boxCap := (BankBoxOrdinal.frame_size a k w).trans
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 sourceRows) per) 2)
  have kw : k+w ≤ 2*(W+1)^3 := by
    obtain ⟨_,hk,hw,_⟩ := widths
    nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have cb := (counts_size (k := k) (w := w) boxes).trans (Nat.mul_le_mul (by omega : a≤R) kw)
  have unit : 1 ≤ R*((W+1)^3) := Nat.mul_le_mul (by omega : 1 ≤ R) (Nat.one_le_pow 3 (W+1) (by omega))
  simp only [bank,parallelFrame_size,boxBank,Frame.subst_size,Frame.withInput_size]
  rw [show 2*R*(500*(W+1)^3) = 1000*(R*((W+1)^3)) by ring] at boxCap
  rw [show R*(2*(W+1)^3) = 2*(R*((W+1)^3)) by ring] at cb
  simp only [Nat.mul_assoc] at view ownCap ⊢
  omega

end CellPacketGeometry.History.Native.TerminalTable

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleHeaderBankCost

/-! # Cubic gate bound for the physical original-report header banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA CellAddressCircuit CellPacketGeometry CellPacketGeometry.LiveWords
open Inherited Inherited.FrozenTape ParseBatchSort PackedHistogram VPVNP.VerifierNetwork

variable {s m n C d k w J W R : ℕ} {σ : Type*} [Fintype σ]

/-- The public description scan includes the actual power-of-two padding,
both Batcher passes and the per-key prefix additions. -/
private theorem descriptionPrefix_cubic (desc : ℕ) (rows : J+1≤R)
    (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (descriptionPrefix J k w desc).size ≤ 1001*R*(W+1)^3 := by
  obtain ⟨hk,hw,hl⟩ := widths
  let b := Nat.clog 2 J
  have hb : b ≤ W := (Nat.clog_mono_right 2 (show J≤R by omega)).trans hl
  have padded : 2^b ≤ 2*R := (pow_clog_le J).trans (Nat.mul_le_mul_left 2 rows)
  let per := (k+w)+(((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+40*w+63) + b^2*(24*(w+b)+1))
  have bound : per ≤ 500*(W+1)^3 := by
    calc
      _ ≤ (W+W)+(((W+W)+1+W) + W^2*(24*((W+W)+1+W)+1) +
        W*(60*W+40*W+63) + W^2*(24*(W+W)+1)) := by dsimp only [per]; gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have src := descriptionPrefix_size J k w desc
  have h : (descriptionPrefix J k w desc).size ≤ 2^b*per+1 := src.trans_eq (by dsimp only [b,per]; ring)
  have charge := Nat.mul_le_mul padded bound
  have pos : 0 < R*(W+1)^3 := Nat.mul_pos (by omega) (by positivity)
  calc
    _ ≤ 2^b*per+1 := h
    _ ≤ 2*R*(500*(W+1)^3)+1 := Nat.add_le_add_right charge 1
    _ ≤ _ := by simp only [Nat.mul_assoc,Nat.mul_left_comm R 500]; omega

private theorem viewOffsets_cubic (F : Fields s m n C d k w σ)
    (rows : 1+CellAddressCircuit.count s m n C≤R) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (CellAddressViews.frame F).size + (SuppliedOffsets.frame F).size ≤ 8500*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have views := LayerRows.cellView_cubic F rows ⟨hd,hk,hw,hl⟩
  have labelRows : s+(m+m+n)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have ptrRows : C+(m+m+n)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have logAt (v : ℕ) (fit : v ≤ R) := (Nat.clog_mono_right 2 fit).trans hl
  have label : (labels F).size ≤ 1000*R*(W+1)^3 := by
    apply (labels_size F).trans
    apply (lookupCost_cubic s (m+m+n) d k W (logAt _ (by omega)) hd hk).trans
    gcongr
  have ptr : histogramBudget C (m+m+n) k w ≤ 1000*R*(W+1)^3 := by
    apply (lookupCost_cubic C (m+m+n) k w W (logAt _ (by omega)) hk hw).trans
    gcongr
  have bit : w*(100*(w+1)) ≤ 100*(W+1)^3 := by
    calc
      _ ≤ W*(100*(W+1)) := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have word := Nat.mul_le_mul (show (m+m+n)+C ≤ R by omega) bit
  have off := SuppliedOffsets.frame_size F
  change (SuppliedOffsets.frame F).size ≤ (CellAddressViews.frame F).size + (labels F).size +
    histogramBudget C (m+m+n) k w + ((m+m+n)+C)*w*(100*(w+1)) at off
  rw [Nat.mul_assoc ((m+m+n)+C)] at off
  rw [show R*(100*(W+1)^3)=100*R*(W+1)^3 by ring] at word
  simp only [Nat.mul_assoc] at views label ptr word ⊢
  omega

variable (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w σ)

/-- The installed header banks include the cell views, marker source,
original relative and absolute pointers, actual per-row fields, and both
stable-sort output banks. The supplied validity frame is shared once. -/
theorem headerBanks_cubic (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rows : 1+CellAddressCircuit.count s m n banks.cells+J+n ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    let b := Nat.clog 2 (banks.cells+6*J+banks.cells)
    (headerBanks banks F b old desc gap shape valid).size ≤ valid.size+1000000*R*(W+1)^3 := by
  intro b
  obtain ⟨hd,hk,hw,hl⟩ := widths
  let C := banks.cells
  let U := R*(W+1)^3
  have raw : 1+CellAddressCircuit.count s m n C ≤ R := by change 1+CellAddressCircuit.count s m n C+J+n≤R at rows; omega
  have rc : C+J+1≤R := by change 1+CellAddressCircuit.count s m n C+J+n≤R at rows; unfold CellAddressCircuit.count at rows; omega
  have hr : 0<R := by omega
  have hu : 0<U := Nat.mul_pos hr (by positivity)
  have sc (a : ℕ) : a*R*(W+1)^3 = a*U := Nat.mul_assoc ..
  have cfg := bankConfig_size (w:=w) banks gap valid
  have pre := descriptionPrefix_cubic desc (show J+1≤R by omega) ⟨hk,hw,hl⟩
  have views := viewOffsets_cubic F raw ⟨hd,hk,hw,hl⟩
  have inputWords : C*w ≤ U := by
    have word : w ≤ (W+1)^3 := by nlinarith only [hw,Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
    exact Nat.mul_le_mul (by omega) word
  have terms (j c : ℕ) (jr : j≤R) (cr : c≤R) :
      (j*(k+6*w)+(c*w+1))*(100*(w+1)) ≤ 1000*U := by
    calc
      _ ≤ (R*(W+6*W)+(R*W+R))*(100*(W+1)) := by gcongr; omega
      _ = R*((W+6*W+W+1)*(100*(W+1))) := by ring
      _ ≤ R*(1000*(W+1)^3) := by apply Nat.mul_le_mul_left; nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
      _ = _ := by unfold U; ring
  have ops := geometryOperands_size F old desc (bankConfig banks gap valid)
  have inner := terms J C (by omega) (by omega)
  have short : (J*(k+2*w)+(C*w+1))*(100*(w+1)) ≤ 1000*U := by apply le_trans _ inner; gcongr; omega
  have headers := headerFrame_size F.cells shape (geometryOperands F old desc (bankConfig banks gap valid))
  have hist : histogramBudget C J k w ≤ 1000*U := by
    apply (lookupCost_cubic C J k w W ((Nat.clog_mono_right 2 (by omega : C+J≤R)).trans hl) hk hw).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 rc)).trans_eq (sc _)
  have tail := terms J 0 (by omega) (by omega)
  have heads : (geometryHeaders F old desc (bankConfig banks gap valid) shape).size ≤ valid.size+14000*U := by
    change (headerFrame F.cells shape _).size ≤ _
    rw [sc] at pre views
    change _ ≤ valid.size+C*w+1 at cfg
    dsimp only [C] at hist short
    simp only [Nat.zero_mul,Nat.zero_add] at tail
    omega
  have marker : C+6*J+C+1 ≤ 8*R := by omega
  have pad : 2^b ≤ 16*R := (pow_clog_le _).trans ((Nat.mul_le_mul_left 2 marker).trans_eq (by ring))
  have hb : b ≤ W+3 := by
    apply Nat.clog_le_of_le_pow
    have rp := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) hl)
    exact (by simpa only [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm 8] using
      (show C+6*J+C ≤ 8*2^W from (by omega : C+6*J+C≤8*R).trans (Nat.mul_le_mul_left 8 rp)))
  let h := geometryHeaders F old desc (bankConfig banks gap valid) shape
  have rawSource := source_size C b h
  have stage := sort_cubic (k:=k) (w:=w) hb (by omega) (by omega)
  have cube : (W+3+1)^3 ≤ 64*(W+1)^3 := (Nat.pow_le_pow_left (by omega : W+3+1≤4*(W+1)) 3).trans_eq (by ring)
  have net := (Nat.mul_le_mul pad (Nat.mul_le_mul_left 500 cube)).trans_eq
    (by unfold U; ring : 16*R*(500*(64*(W+1)^3)) = 512000*U)
  have small : k+w≤2*(W+1)^3 := by nlinarith only [hk,hw,Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have wiring := (Nat.mul_le_mul pad small).trans_eq (by unfold U; ring : 16*R*(2*(W+1)^3)=32*U)
  rw [sc]
  change (geometry (source C b h)).size ≤ valid.size+1000000*U
  rw [geometry_size]
  change h.size ≤ valid.size+14000*U at heads
  omega

/-- Emitting the two complete banks charges all their physical word bits,
including the rows beyond the final real header marker. -/
theorem headerBanks_bits (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rows : 1+CellAddressCircuit.count s m n banks.cells+J+n ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    let b := Nat.clog 2 (banks.cells+6*J+banks.cells)
    (headerBanks banks F b old desc gap shape valid).size + (2^b+2^b)*w ≤
      valid.size + 1000032*R*(W+1)^3 := by
  intro b
  have gates := headerBanks_cubic banks F old desc gap shape valid rows widths
  have marker : banks.cells+6*J+banks.cells+1 ≤ 8*R := by unfold CellAddressCircuit.count at rows; omega
  have pad : 2^b ≤ 16*R := (pow_clog_le _).trans ((Nat.mul_le_mul_left 2 marker).trans_eq (by ring))
  have word : w ≤ (W+1)^3 := by nlinarith only [widths.2.2.1,Nat.zero_le (W^2),Nat.zero_le (W^3),Nat.zero_le W]
  have bits := Nat.mul_le_mul (show 2^b+2^b≤32*R by omega) word
  change (headerBanks banks F b old desc gap shape valid).size ≤ _ at gates
  simp only [Nat.mul_assoc] at gates bits ⊢
  omega

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTileCost

/-! # The physical tile-fragment frame fits the sparse public circuit budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open CellAddressCircuit Inherited.FrozenTape
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0414 (view_cubic)

variable {σ τ γ : Type} [Fintype σ] [Fintype τ] [Fintype γ]
variable {s m p m' p' C C' d d' k k' w slots R W : ℕ}
variable (F : Fields s m p C d k w σ) (B : Fields s m' p' C' d' k' w τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d≤w) (zero : γ)
    (rows : Fin slots → Option (Item p m' p'))

/-- Both true endpoint scans and every reserved probe fit a single linear
row factor times a cubic in the public binary word bound. -/
theorem physicalFrame_cubic (oldCount : 1+count s m p s ≤ R) (newCount : 1+count s m' p' s ≤ R)
    (slotCount : slots≤R) (width : w≤W) (newWidth : d'≤W) (depth : Nat.clog 2 R ≤ W) :
    (physicalFrame F B oldPin newPin hd zero rows).size ≤ 6500*R*(W+1)^3 := by
  have before := view_cubic F oldCount ⟨hd.trans width,width,depth⟩
  have after := view_cubic B newCount ⟨newWidth,width,depth⟩
  have per : (2+4*w)*(16*w+22) ≤ 100*(W+1)^3 := by
    calc _ ≤ (2+4*W)*(16*W+22) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le W,Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have tail : slots*(2+4*w)*(16*w+22) ≤ 100*R*(W+1)^3 :=
    ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul slotCount per)).trans_eq (by ring)
  calc _ ≤ _ := physicalFrame_size F B oldPin newPin hd zero rows
       _ ≤ 3200*R*(W+1)^3 + 3200*R*(W+1)^3 + 100*R*(W+1)^3 :=
         Nat.add_le_add (Nat.add_le_add before after) tail
       _ = _ := by ring

/-- The six genuine probes per team and tile already fit in the true final
endpoint-directory capacity. -/
theorem physical_slot_capacity {teams tiles old n : ℕ}
    (newCount : 1+count s (old+4*teams*tiles) n s ≤ R) : 6*teams*tiles ≤ R := by
  unfold count at newCount
  rw [Nat.mul_assoc 4] at newCount
  rw [Nat.mul_assoc 6]
  omega

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnWireCost

/-! # Retained-wire fragment cost on the sparse pre-sewing and final rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open CellAddressCircuit Inherited Inherited.FrozenTape Diagonal.ExternalSew.FieldExport
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0414 (view_cubic)
open scoped Classical

variable {s m n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)

/-- The two site-local scans and one fixed gate row per candidate endpoint
consume a linear number of rectangles times a cubic in the public word width. -/
theorem frame_cubic {R W : ℕ} (before : 1+count s m n s ≤ R) (after : 1+count s M N s ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (frame F B old present retained).size ≤ 6800*R*(W+1)^3 := by
  have a := view_cubic F before ⟨width,width,depth⟩
  have b := view_cubic B after ⟨width,width,depth⟩
  have rows : 2*m ≤ R := by unfold count at before; omega
  have per : (2+4*w)*(60*w+20) ≤ 400*(W+1)^3 := by
    calc _ ≤ (2+4*W)*(60*W+20) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le W,Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have total := frame_size F B old present retained
  have tail : (2*m)*(2+4*w)*(60*w+20) ≤ 400*R*(W+1)^3 :=
    ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul rows per)).trans_eq (by ring)
  calc _ ≤ _ := total
       _ ≤ (3200*R*(W+1)^3)+(3200*R*(W+1)^3)+(400*R*(W+1)^3) :=
         Nat.add_le_add (Nat.add_le_add a b) tail
       _ = _ := by ring

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end
