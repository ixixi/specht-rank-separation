module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0382
public import OAI.Computability.BorderVNP.PlaneProof.S0365
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0356
public import OAI.Computability.BorderVNP.PlaneProof.S0225
public import OAI.Computability.BorderVNP.PlaneProof.S0374

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside

/-! # Survival of the literal frame and metadata outside both scatter banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Scatter Physical Physical.Owned TeamRows RoutingISA VPVNP.BurstRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- A metadata address outside the complete singleton allocation and every packet bank. -/
def Data.Outside (a : ℕ) : Prop :=
  (a < A.singleBase ∨ A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ a) ∧
    ∀ p : Packet n d blocks, a < A.packetAddr p ∨ A.packetAddr p+bankWidth n b h K s ≤ a

/-- The actual stores of a strict or diagonal row preserve any original metadata word
outside both reservations. This covers the group owners, width and packet tables. -/
theorem Data.row_outside (g f : Fin d) (sel cross : ℕ) (m : Memory w) (a : ℕ) (away : A.Outside a) :
    A.rowMem g f sel cross m a = m a := by
  have single (u v : Fin d) (sc cc : ℕ) (input : Memory w) :
      ((A.single u v sc cc).before input (singlePairTrials n d)).2 a = input a :=
    (A.single u v sc cc).final_outside _ _ _ away.1
  have strict (pair : Symbols d) (high : Bool) : A.strictMem pair high sel cross m a = m a := by
    let D := A.packet pair high sel cross
    have packet := D.before_invariant m (fun z => z a = m a) rfl (fun p _ state hold =>
      (D.visit_outside p state a (away.2 p)).trans hold) (packetTrials n d blocks) le_rfl
    exact (single _ _ _ _ _).trans ((single _ _ _ _ _).trans packet)
  unfold Data.rowMem
  split
  · apply strict
  split
  · apply strict
  · apply single

/-- In the chronological team fold, each preserved metadata word equals its input value,
including on every skipped row and before the first owned row. -/
theorem Data.fold_outside {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)
    (owner : Fin l.d → ℕ) (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (sel cross : Fin l.d → Fin l.d → ℕ) (a : ℕ) (away : A.Outside a) (keep : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step start q.val
      owner p.1 = l.teamID → (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a) (k : ℕ) (hk : k ≤ l.d*l.d) :
    (fold l owner step start k).mem a = start.mem a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have old := ih (by omega)
    rw [fold_succ _ _ _ _ k hk]
    by_cases active : owner (pairAt l.d ⟨k,hk⟩).1 = l.teamID
    · rw [ite_eq_left active]; exact (keep ⟨k,hk⟩ active).trans ((A.row_outside _ _ _ _ _ _ away).trans old)
    · simpa only [ite_eq_right active] using old

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedSelectorRows

/-! # Actual selector and declared words read after an owned scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Physical.Owned Tally Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ} {D : PacketRowData n d blocks b h K s} {A : SideData n d blocks b h}
variable {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

/-- The selector bank seen by the per-role declaration verifier is the selector
tuple that the actual packet scatter consumed. All later singleton and vertex
writes have been accounted for. -/
theorem stored_after_strictSide (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt)
    (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings mt) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  have positive : 1 < 2^w := by have := ready.singleFit.frameFit; omega
  have hs := scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons p hp
  have before : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out := ready.packetsBeforeSingletons.trans
    ((Nat.le_add_right _ _).trans ready.singletonsBeforeDirectory)
  intro j
  let params := layout D A.power A.header
  have near := (LocalRow.packetWord_between (l := params) (b := b) (s := s) p j).2
  rw [LocalRow.head_eq] at near
  change D.base+packetIndex p*bankWidth n b h K s+j.val <
    D.base+(d*d)^(n+1)*2*blocks*bankWidth n b h K s at near
  rw [← ready.stride] at near
  have ha : OwnedVertex.bankAt D.base D.stride p+j.val < A.out := near.trans_le before
  have retained := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base
    D.stride (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2 _ ha
  exact ((congrFun result.image _).trans retained).trans (hs j)

/-- The actual header and every entry of the decoded declaration table are
resident in the physical input words retained by row scatters. -/
structure CheckImage {w : ℕ} (l : OwnedRowSetup.Layout) (src : Set ℕ) (n actual claimed : ℕ)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ) (m : Memory w) : Prop where
  actualAt : readings m l.header = actual
  claimedAt : readings m (l.header+1) = claimed
  table : CubeLengths.StoredRows (readings m) claimed rows
  headerWords : l.header ∈ src ∧ l.header+1 ∈ src
  rowWords : ∀ (u v : Fin l.d) (j : Fin (n+1)),
    claimed + (CubeLengths.entryOrder l.d (n+1) ((u,v),j)).val ∈ src

/-- The authentic header and physical declared row survive every stage that
keeps the designated source addresses. -/
theorem CheckImage.transfer {w n actual claimed : ℕ} {l : OwnedRowSetup.Layout} {src : Set ℕ}
    {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {m mt : Memory w}
    (im : CheckImage l src n actual claimed rows m) (keep : ∀ a ∈ src, mt a = m a) :
    CheckImage l src n actual claimed rows mt := by
  refine ⟨(congrArg Fin.val (keep _ im.headerWords.1)).trans im.actualAt,
    (congrArg Fin.val (keep _ im.headerWords.2)).trans im.claimedAt,?_,im.headerWords,im.rowWords⟩
  intro u v j
  exact (congrArg Fin.val (keep _ (im.rowWords u v j))).trans (im.table u v j)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowChecked

/-! # Exact native verification of the physical declaration at every owned row

The declaration comes from the parsed common header. The packet selector
fields come from the preceding strict-side assembly. The native role reads
both, resets its subtotal on every incidence, checks each coordinate, and
preserves all shared inputs and outer cursors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally CubeLengths OwnedRowSetup

variable {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Actual per-strict-role allowance, including the coordinate-row zero fill and comparison. -/
def strictTicks {d : ℕ} (n b h K s blocks : ℕ) (i : Fin (n+1)) (pair : Symbols d) : ℕ :=
  (setup n b h K s).slots+(4*(n+1)+1+
    (DeclaredRow.strictCost i pair blocks b K h+(3+(5+((n+1)*(rowBody.slots+1)+1)))))

/-- Actual per-diagonal-role allowance, including its single scalar orientation. -/
def diagonalTicks {d : ℕ} (n b h K s blocks : ℕ) (i : Fin (n+1)) (a : Fin d) : ℕ :=
  (setup n b h K s).slots+(4*(n+1)+1+
    ((4+SingleTally.rowCost i a a (blocks*(h*b)))+(5+((n+1)*(rowBody.slots+1)+1))))

private theorem claimProtected {l : OwnedRowSetup.Layout} {b h K s frame actual claimed : ℕ}
    (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d) (j : Fin (n+1)) :
    Protected n h actual (head l n b h K s) (atPair claimed l.d n lo.val hi.val+j.val) := by
  have lim := row_before_bank space lo hi
  have bank := bank_le_head l n b h K s
  have hi := j.isLt
  exact ⟨(claimOutside space lo _ j).1,.inl (by omega)⟩

/-- A complete strict role accepts precisely its correct coordinate vector, for
the actual packet selector tuple and the decoded public table. No row totals are
assumed in the mutable scratch. -/
theorem strictChecked_run (r : Bank w) (m : Memory w) (l : OwnedRowSetup.Layout) (i : Fin (n+1)) (pair : Symbols l.d)
    (b h K s actual claimed : ℕ) (select : Packet n l.d l.blocks → Selector n K h)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (table : StoredRows (readings m) claimed rows)
    (space : Space l w n b h K s (readings pub 0) actual claimed) (bc : l.bc = h*b)
    (labelFit : l.d^(n+1) ≤ 2^w) (packetFit : packetTrials n l.d l.blocks*(h*s) < 2^w)
    (capFit : declarationCap n l.d l.blocks b h s < 2^w)
    (stored : ∀ p : {p : Packet n l.d l.blocks // p.1.1 i = pair},
      SelectorRead.Stored (readings m) (l.bank+packetIndex p.val*bankWidth n b h K s) (select p.val))
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = pair.val.1.val) (right : readings r 15 = pair.val.2.val) :
    let row := Sym2.mk pair.val.1 pair.val.2
    let values := subtotals itemRow (crossCount b s select) i row
    TestRun pub mac (strictChecked n b h K s) r m (strictTicks n b h K s l.blocks i pair)
      (∀ j, values j = rows row j)
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  intro row values
  let hd := head l n b h K s
  let claim := atPair claimed l.d n pair.val.1.val pair.val.2.val
  have lim := row_before_bank space pair.val.1 pair.val.2
  have bank := bank_le_head l n b h K s
  have ca := space.beforeClaim
  have cb := space.beforeBank
  have endRoom := space.endRoom
  apply role_run pub mac r m l i pair.val.1 pair.val.2 b h K s actual claimed _ _ _ values
    loaded A D space h0 h1 axis left right (strictChecked_keeps n b h K s)
  intro t mt clearState same
  have cfg := clearState.cfg
  rw [bc] at cfg
  have h8 : readings t 8 = hd := clearState.descriptor
  have packet : Owned.packetReady (blocks := l.blocks) i pair (bankWidth n b h K s) l.bank 0 (.ofWords t mt) :=
    clearState.packet pair.property
  have room : PacketTally.Rooms w n l.d l.blocks K h actual (hd+8) (readings t 8) l.bank (bankWidth n b h K s) :=
    by rw [h8]; exact packetRooms space
  have header : PacketTally.Header (readings mt) (readings t 8) n K h actual (hd+8) s := by rw [h8]; exact clearState.header
  have words (j : Fin (n+1)) : readings mt (claim+j.val) = rows row j :=
    (same _ (claimProtected space _ _ j)).trans (atPair_stored table _ _ pair.property.le j)
  have store (p : {p : Packet n l.d l.blocks // p.1.1 i = pair}) :
      SelectorRead.Stored (readings mt) (l.bank+packetIndex p.val*bankWidth n b h K s) (select p.val) := by
    intro j
    have inter := packetWord_between (b := b) (s := s) p.val j
    exact (same _ ⟨.inr (by omega),.inl inter.2⟩).trans (stored p j)
  apply (strictTail_run pub mac t mt i pair b s actual (hd+8) l.bank (bankWidth n b h K s) claim
    (readings r 7) select (rows row) packet cfg header room space.frameFit.endpoints labelFit space.dimension
    packetFit store (fun j => (subtotal_le_cap select i j row).trans_lt capFit) clearState.zeros
    clearState.declared clearState.saved words (claimOutside space _ _) (by dsimp only [claim]; omega)).mono le_rfl Iff.rfl
  rintro z ⟨v,rr,out⟩
  refine ⟨v,rr,fun x hx => out x ⟨hx.1,?_⟩⟩
  rcases hx.2 with a|a
  · exact .inl (by dsimp only [hd]; omega)
  · exact .inr a

/-- The diagonal role checks one scalar orientation against its actual public
row, with exactly the same per-incidence scratch reset and restored cursors. -/
theorem diagonalChecked_run (r : Bank w) (m : Memory w) (l : OwnedRowSetup.Layout) (i : Fin (n+1)) (a : Fin l.d)
    (b h K s actual claimed : ℕ) (select : Packet n l.d l.blocks → Selector n K h)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (table : StoredRows (readings m) claimed rows)
    (space : Space l w n b h K s (readings pub 0) actual claimed) (bc : l.bc = h*b)
    (labelFit : l.d^(n+1) ≤ 2^w) (capFit : declarationCap n l.d l.blocks b h s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = a.val) (right : readings r 15 = a.val) :
    let row := Sym2.mk a a
    let values := subtotals itemRow (crossCount b s select) i row
    TestRun pub mac (diagonalChecked n b h K s) r m (diagonalTicks n b h K s l.blocks i a)
      (∀ j, values j = rows row j)
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  intro row values
  let claim := atPair claimed l.d n a.val a.val
  have lim := row_before_bank space a a
  have bank := bank_le_head l n b h K s
  have ca := space.beforeClaim
  have cb := space.beforeBank
  have endRoom := space.endRoom
  apply role_run pub mac r m l i a a b h K s actual claimed _ _ _ values loaded A D space h0 h1 axis
    left right (diagonalChecked_keeps n b h K s)
  intro t mt clearState same
  have cfg := clearState.cfg
  rw [bc] at cfg
  have words (j : Fin (n+1)) : readings mt (claim+j.val) = rows row j :=
    (same _ (claimProtected space _ _ j)).trans (atPair_stored table _ _ le_rfl j)
  apply (diagonalTail_run pub mac t mt i a b s actual claim (readings r 7) select (rows row) cfg
    space.frameFit.endpoints labelFit space.dimension (by omega)
    (fun j => (subtotal_le_cap select i j row).trans_lt capFit) clearState.zeros clearState.declared
    clearState.saved words (fun j => (claimOutside space _ _ j).1) (by dsimp only [claim]; omega)).mono le_rfl Iff.rfl
  rintro z ⟨v,rr,out⟩
  exact ⟨v,rr,fun x hx => out x hx.1⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingBanksSide

/-! # Actual strict-side return words below the vertex-directory append cursor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages
open VPVNP.BurstRAM Tally
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0356 (singleAddr_range)

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- Primary and secondary addresses supplied to the actual strict-side return. -/
def Data.side (power header out : ℕ) : SideData n d blocks b h :=
  ⟨power,header,A.singleBase,out,A.value⟩

private theorem packet_end_le (p : Packet n d blocks) : A.packetAddr p + bankWidth n b h K s ≤
    A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s := by
  let pair := p.1.1 A.axis
  let t := (packetRowEquiv A.axis pair).symm ⟨p,rfl⟩
  have he : (packetRowEquiv A.axis pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have idx := trialPacketIndex_lt A.axis pair t.val
  rw [trialPacketIndex_eq A.axis pair t,he] at idx
  have cap := Nat.mul_le_mul_right (bankWidth n b h K s) idx
  rw [Nat.succ_mul] at cap
  change A.packetBase+packetIndex p*bankWidth n b h K s+bankWidth n b h K s ≤ _
  omega

/-- A disjoint whole-bank allocation gives the separation used by all folded row proofs. -/
theorem Data.separate_of_allocated (cap : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase) :
    A.Separate := fun p => Or.inl ((packet_end_le A p).trans cap)

/-- All physical input words lie below the genuine append cursor. -/
theorem Data.bankWord_lt {out : ℕ}
    (pack : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase)
    (singles : A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ out) (a : ℕ) (word : A.BankWord a) : a < out := by
  rcases word with ⟨q,rfl⟩ | ⟨p,j,rfl⟩
  · exact (singleAddr_range A q).2.trans_le singles
  · exact (Nat.add_lt_add_left j.isLt _).trans_le ((packet_end_le A p).trans
      (pack.trans ((Nat.le_add_right _ _).trans singles)))

/-- The memory of an actual native strict-side return agrees on every reserved bank
word with its genuine packet and two consecutive singleton scatter updates. -/
theorem Data.strictSide_words {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}
    (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power header out) pub src r m)
    (result : SideResult (A.packet pair high sel cross) (A.side power header out) src r m t mt) :
    ∀ a, A.BankWord a → mt a = A.strictMem pair high sel cross m a := by
  intro a ha
  have below := A.bankWord_lt ready.packetsBeforeSingletons ready.singletonsBeforeDirectory a ha
  have keep := (OwnedVertex.rowImage_frame (blocks := blocks) A.axis pair high A.packetBase
    (bankWidth n b h K s) (selectorWidth n K h) out (readings (A.strictMem pair high sel cross m))
    (packetTrials n d blocks)).2 a below
  exact Fin.ext ((congrFun result.image a).trans keep)

/-- The real positive strict-row trace gives the reserved words, including when a
single team will execute the opposing side later in the ordered scan. -/
theorem Data.strictSide_run_words (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power header out) pub src r m) :
    let D := A.packet pair high sel cross
    let S := A.side power header out
    Owned.TraceRun pub mac (strictSide n b h K s) r m (Owned.rowChoices packetTrialValid D.choices) (sideCost D S)
      (fun t mt => SideResult D S src r m t mt ∧ ∀ a, A.BankWord a → mt a = A.strictMem pair high sel cross m a) := by
  intro D S
  apply (strictSide_run D S pub mac src r m ready).mono le_rfl
  intro t mt result
  exact ⟨result,A.strictSide_words pair high sel cross power header out ready result⟩

/-- The diagonal program's returned memory is exactly the one-family scatter image,
with the original selector cursor and the true updated crossing cursor. -/
theorem Data.diagonalSide_run_words (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (src : Set ℕ) (r : Bank w) (m : Memory w) (g : Fin d) (sel cross power header : ℕ)
    (entry : Entry A.axis g g r) (rs : r 36 = DiagonalResidueRAM.word w sel)
    (rc : r 37 = DiagonalResidueRAM.word w cross)
    (loaded : (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout).Loaded n (readings pub) (readings m))
    (fit : (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout).Fits w n (readings pub 0))
    (prepared : (A.single g g sel cross).PreparedRow src m)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (base : readings m ((pub 0).val+88) = A.singleBase)
    (room : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase) :
    let D := A.single g g sel cross
    Owned.TraceRun pub mac (diagonalSide n) r m (Owned.rowChoices D.selected D.localBits) (singleStageCost D)
      (fun t mt => Keeps r t ∧ t 36 = DiagonalResidueRAM.word w sel ∧
        t 37 = DiagonalResidueRAM.word w (D.before m (singlePairTrials n d)).1 ∧ mt = A.rowMem g g sel cross m) := by
  intro D
  let layout : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,header,A.packetBase⟩
  have run := singleStage_run pub mac layout D src r m entry rs rc loaded fit prepared frameZ frameBank
    zAt base room.frameFit room.keys room.allocation
  simpa only [Data.rowMem,dite_eq_right (lt_irrefl g),diagonalSide,singleStageCost,layout,D,Data.single] using run

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedReturn

/-! # Reconstructing the native group traversal and vertex publication

The row induction starts at the vertex pointer read from field 78 and visits
the actual branches in order. Each returning branch sees the vertex cursor for
its own prefix. The final store publishes the number of those vertex triples
in field 46.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM TeamRowPrepare

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The exact four portions of a returning group program, including their
chronological events and the physical memory immediately before publication. -/
structure OwnedReturnTrace (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (n b h K s : ℕ) (r : Bank w) (original : Memory w)
    (es : List (TeamRAM.Event w)) (t : Bank w) (mt : Memory w) where
  /-- Register bank after loading the directory pointer from frame field 78. -/
  initial : Bank w
  /-- Bank at ordinal zero after calculating the square row bound. -/
  scanStart : Bank w
  /-- Bank after the final ordered pair and the terminating loop guard. -/
  afterScan : Bank w
  /-- Complete memory image at entry to the count publication routine. -/
  pre : Memory w
  /-- Actual events of the initial pointer load. -/
  startEvents : List (TeamRAM.Event w)
  /-- Actual events of the row ordinal and bound initialization. -/
  setupEvents : List (TeamRAM.Event w)
  /-- One inner role history for each row ordinal, empty for an unowned row. -/
  rows : List (List (TeamRAM.Event w))
  /-- Complete row-loop trace, including preparation, dispatch, and cursor increments. -/
  rowEvents : List (TeamRAM.Event w)
  /-- Actual events computing and storing the final count in frame field 46. -/
  finishEvents : List (TeamRAM.Event w)
  start : Runs pub mac startVertices r original startEvents initial original
  setup : Runs pub mac TeamRowPrepare.setup initial original setupEvents scanStart original
  history : ReturnedRows pub mac l (strictRole n b h K s) (diagonalRole n b h K s)
    0 scanStart original rows rowEvents afterScan pre
  finish : Runs pub mac finishVertices afterScan pre finishEvents t mt
  chronology : es = startEvents ++ ((setupEvents ++ rowEvents) ++ finishEvents)

variable {l : Layout} {n blocks b h K s : ℕ} {r : Bank w} {original : Memory w}
variable {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}

/-- Replay all four pieces of the recovered history. -/
theorem OwnedReturnTrace.runs (H : OwnedReturnTrace pub mac l n b h K s r original es t mt) :
    Runs pub mac (ownedGroups n b h K s) r original es t mt := by
  rw [H.chronology]
  exact H.start.seq ((H.setup.seq H.history.runs).seq H.finish)

/-- The private tape is the chronological concatenation of just the inner
role words. All events, including the final public count store, have positive sign. -/
theorem OwnedReturnTrace.traceOK (H : OwnedReturnTrace pub mac l n b h K s r original es t mt) :
    DiagonalResidueRAM.TraceOK es (H.rows.flatMap (List.flatMap TeamRAM.Event.choices)) es.length := by
  refine ⟨rfl,?_,H.runs.positive (ownedGroups_positive ..)⟩
  have zero {c : Code} {a ma fs z mz} (run : Runs pub mac c a ma fs z mz) (u : c.unsigned = true) :
      fs.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (run.unsigned_events u e he).1
  apply (congrArg (List.flatMap TeamRAM.Event.choices) H.chronology).trans
  simp only [List.flatMap_append,zero H.start (by decide),zero H.setup (by decide),zero H.finish (by decide),
    List.nil_append,List.append_nil,H.history.choices]

/-- Invert every actual return of the finite owned-group program. The
induction hypothesis may describe the entire private memory image and the
immutable deck. At each owned row the callback receives the true directory
cursor and a run of the concrete branch selected by the two symbols. -/
theorem ownedGroups_return_induction (n blocks b h K s : ℕ) (l : Layout) (owner : ℕ → ℕ)
    (I : ℕ → Memory w → Prop) (base : ℕ) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (initial : I 0 original)
    (inventory : ∀ q mu, I q mu → l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ mu, I q mu → I (q+1) mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q mu →
      readings u 7 = base+3*vertexPrefix l owner n blocks q →
      ReadyRow l (readings mu) q (.ofWords u mu) → ∀ ys v mv,
      Runs pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu ys v mv →
      I (q+1) mv ∧ readings v 7 = readings u 7+(if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
        readings v 22 = q ∧ readings v 23 = l.d*l.d)
    (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    let N := l.d*l.d
    let count := vertexPrefix l owner n blocks N
    ∃ H : OwnedReturnTrace pub mac l n b h K s r original es t mt,
      readings H.scanStart 7 = base ∧ I N H.pre ∧ readings t 7 = base+3*count ∧
        mt = publishVertexCount H.pre l.frame count ∧ readings mt (l.frame+46) = count := by
  let J (q : ℕ) (v : Word w) (m : Memory w) := I q m ∧ v.val = base+3*vertexPrefix l owner n blocks q
  have room : l.frame+78 < 2^w := by have := fit.frameFit; omega
  have step {q : ℕ} {a : Bank w} {ma ys v mv} (hq : q < l.d*l.d) (hj : J q (a 7) ma)
      (rd : ReadyRow l (readings ma) q (.ofWords a ma))
      (actual : Visit pub mac l (strictRole n b h K s) (diagonalRole n b h K s) q a ma ys v mv) :
      Next l J q v mv := by
    have gd : q/l.d < l.d := (pairAt l.d ⟨q,hq⟩).1.isLt
    have word := (inventory q ma hj.1).2.2 _ gd
    cases actual with
    | skip miss =>
      have other : owner (q/l.d) ≠ l.teamID := word ▸ miss
      refine ⟨⟨skip q hq other ma hj.1,?_⟩,rd.cursor,rd.bound⟩
      simpa only [vertexPrefix,Finset.sum_range_succ,other,false_and,ite_false,Nat.add_zero] using hj.2
    | offDiagonal owned different role =>
      have own : owner (q/l.d) = l.teamID := word ▸ owned
      have hc := visit q hq own a ma hj.1 hj.2 rd _ _ _ (by simpa only [ite_eq_right different] using role)
      refine ⟨⟨hc.1,?_⟩,hc.2.2⟩
      change readings _ 7 = _
      have cursor : readings a 7 = _ := hj.2
      simp [hc.2.1,cursor,vertexPrefix,Finset.sum_range_succ,own,different,Nat.mul_add,Nat.add_assoc]
    | onDiagonal owned equal role =>
      have own : owner (q/l.d) = l.teamID := word ▸ owned
      have hc := visit q hq own a ma hj.1 hj.2 rd _ _ _ (by simpa only [ite_eq_left equal] using role)
      refine ⟨⟨hc.1,?_⟩,hc.2.2⟩
      change readings _ 7 = _
      have cursor : readings a 7 = _ := hj.2
      simp only [hc.2.1,cursor,vertexPrefix,Finset.sum_range_succ,equal,ne_self_iff_false,and_false,ite_false,
        ite_true,Nat.add_zero]
  obtain ⟨startEvents,init,mi,tail,rfl,start,rest⟩ := seq_split run
  obtain ⟨_,_,beginning,sameMem⟩ := startVertices_return frame room (inventory 0 original initial).2.1 start
  subst mi
  obtain ⟨scanEvents,afterScan,pre,finishEvents,rfl,scanRun,finishRun⟩ := seq_split rest
  have atZero : J 0 (init 7) original := ⟨initial,by simpa [vertexPrefix,readings] using beginning⟩
  obtain ⟨setupEvents,a,rows,rowEvents,rfl,setupRun,history,hj,_,_⟩ := scan_decode_indexed J fit frame
    (fun h => (inventory _ _ h.1).1) step atZero scanRun
  have countAt : readings afterScan 7 = _ := hj.2
  obtain ⟨_,_,same,published⟩ := finishVertices_return frame room (inventory _ pre hj.1).2.1 countAt finishRun
  have fits : vertexPrefix l owner n blocks (l.d*l.d) < 2^w := by
    have : readings afterScan 7 < 2^w := (afterScan 7).isLt
    omega
  refine ⟨⟨init,a,afterScan,pre,startEvents,setupEvents,rows,rowEvents,finishEvents,
    start,setupRun,history,finishRun,rfl⟩,(congrArg Fin.val (setupRun.keepsReg setup_keeps)).trans beginning,
    hj.1,same.trans countAt,published,?_⟩
  rw [published,publishVertexCount_here _ _ _ fits]

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
