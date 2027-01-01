module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0390
public import OAI.Computability.BorderVNP.PlaneProof.S0365
public import OAI.Computability.BorderVNP.PlaneProof.S0210
public import OAI.Computability.BorderVNP.PlaneProof.S0233
public import OAI.Computability.BorderVNP.PlaneProof.S0232

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedRole

/-! # Executing and verifying one actual strict endpoint role -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages Physical Physical.Owned Tally Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ}

/-- Data recovered after the real scatter, vertex directory append and coordinate checks.
The intermediate memory witnesses the packet-bank writes used by the verifier. -/
structure StrictReturn (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (src : Set ℕ) (actual : ℕ) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  /-- Both reserved ordinal registers retain their incoming values. -/
  cursors : readings t 22 = readings r 22 ∧ readings t 23 = readings r 23
  /-- The physical append cursor records the complete half-cube directory. -/
  vertex : readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n)
  /-- Every read-only source for this or a later endpoint retains its actual word. -/
  source : ∀ a ∈ src, mt a = m a
  /-- Intermediate bank, terminal checker state and all protected memory words. -/
  stages : ∃ u mu, SideResult D A src r m u mu ∧
    LocalRow.Return h actual (LocalRow.head (layout D A.power A.header) n b h K s)
      (readings u) (readings mu)
      (subtotals itemRow (crossCount b s D.select) D.axis (Sym2.mk D.pair.val.1 D.pair.val.2))
      (.ofWords t mt)

/-- The actual strict endpoint stage consumes its genuine local choice stream and
passes the real row test for an authentic declaration. The selectors used in the
test come from the packet bank written by this very execution. -/
theorem strictRole_run {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {src : Set ℕ}
    (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h) (r : Bank w) (m : Memory w)
    (ready : SideReady D A pub src r m) (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (capFit : declarationCap n d blocks b h s < 2^w)
    (auth : passesLengths b s D.select (D.axis,rows))
    (directorySep : ∀ a ∈ src, a < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ a)
    (checkSep : ∀ a ∈ src, LocalRow.Protected n h actual
      (LocalRow.head (layout D A.power A.header) n b h K s) a) :
    TraceRun pub mac (strictRole n b h K s) r m (rowChoices packetTrialValid D.choices)
      (sideCost D A + LocalRow.strictTicks n b h K s blocks D.axis D.pair)
      (StrictReturn D A src actual r m) := by
  let L := layout D A.power A.header
  have tail (u : Bank w) (mu : Memory w) (side : SideResult D A src r m u mu) :
      TraceRun pub mac (LocalRow.strictChecked n b h K s) u mu [] (LocalRow.strictTicks n b h K s blocks D.axis D.pair)
        (StrictReturn D A src actual r m) := by
    have keep (a : ℕ) (ha : a ∈ src) : mu a = m a := by
      rcases directorySep a ha with below | above
      · exact side.source a ha below
      · exact side.above a ha above
    have im := input.transfer keep
    have loaded := ready.protect.loaded ready.loaded keep
    have old (j : Reg) (hj : Control j) (hne : j ≠ 7) : readings u j = readings r j :=
      congrArg Fin.val (side.keep j hj hne)
    have stored (p : {p : Packet n d blocks // p.1.1 D.axis = D.pair}) :
        SelectorRead.Stored (readings mu) (L.bank + packetIndex p.val*bankWidth n b h K s) (D.select p.val) := by
      simpa only [L,layout,OwnedVertex.bankAt,ready.stride] using
        stored_after_strictSide ready side p.val p.property
    have checked := LocalRow.strictChecked_run pub mac u mu L D.axis D.pair b h K s actual claimed
      D.select rows loaded im.actualAt im.claimedAt im.table space rfl labelsFit packetFit capFit stored
      ((old 0 (by decide) (by decide)).trans ready.entry.zero)
      ((old 1 (by decide) (by decide)).trans ready.entry.one)
      ((old 4 (by decide) (by decide)).trans ready.entry.axis)
      ((old 14 (by decide) (by decide)).trans ready.entry.left)
      ((old 15 (by decide) (by decide)).trans ready.entry.right)
    have valid := checked.complete (fun j => (auth.1 (Sym2.mk D.pair.val.1 D.pair.val.2) j).symm)
    apply (traceRun_unsigned valid (LocalRow.strictChecked_unsigned n b h K s)).mono le_rfl
    intro t mt verified
    refine ⟨⟨verified.cursor.trans (old 22 (by decide) (by decide)),
      verified.bound.trans (old 23 (by decide) (by decide))⟩,verified.vertex.trans side.output,?_,u,mu,side,verified⟩
    intro a ha
    exact (Fin.ext (verified.outside a (checkSep a ha))).trans (keep a ha)
  simpa only [strictRole,List.append_nil] using (strictSide_run D A pub mac src r m ready).seq tail

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedDiagonalRole

/-! # The complete native diagonal role on an authentic declaration

A repeated-symbol row draws its singleton bits from this team's private
tape. Its subsequent unsigned verifier reconstructs every coordinate of the
declared row. The protected inputs, scattered banks and all outer cursors
survive the two stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Crossing Physical Physical.Owned Scatter Padding.Banks Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0390 (packet_end_le)

variable {w n d blocks b h K s : ℕ} (A : Data n d blocks b h K s)

/-- The actual packets are below the tally descriptor and every real singleton
word is above it when the singleton bank starts after the descriptor and digits. -/
theorem checker_bank_protected (power header actual claimed frame : ℕ)
    (space : LocalRow.Space (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout)
      w n b h K s frame actual claimed)
    (afterScratch : LocalRow.head (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout)
      n b h K s+8+h ≤ A.singleBase) (x : ℕ) (hx : A.BankWord x) :
    LocalRow.Protected n h actual (LocalRow.head
      (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout) n b h K s) x := by
  let l : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,header,A.packetBase⟩
  have lower : actual+(n+1) ≤ A.packetBase :=
    space.beforeClaim.trans ((Nat.le_add_right _ _).trans space.beforeBank)
  have bank : A.packetBase ≤ LocalRow.head l n b h K s := LocalRow.bank_le_head l n b h K s
  rcases hx with ⟨q,rfl⟩|⟨p,j,rfl⟩
  · have start : A.singleBase ≤ A.singleAddr q := by unfold Data.singleAddr; omega
    exact ⟨.inr (lower.trans (bank.trans ((Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans (afterScratch.trans start))))),.inr (afterScratch.trans start)⟩
  · have start : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    have stop : A.packetAddr p+j.val < LocalRow.head l n b h K s := by
      rw [LocalRow.head_eq]
      exact (Nat.add_lt_add_left j.isLt _).trans_le (packet_end_le A p)
    exact ⟨.inr (lower.trans (start.trans (Nat.le_add_right ..))),.inl stop⟩

/-- The two native diagonal stages consume the exact local singleton tape,
write the authentic row into H[0], restore the caller's vertex and iteration
cursors, and agree with the true scatter on every physical bank address. -/
theorem diagonalRole_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (g : Fin d) (sel cross power header actual claimed : ℕ)
    (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) :
    let l : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,header,A.packetBase⟩
    let D := A.single g g sel cross
    let desc := LocalRow.head l n b h K s
    let row := Sym2.mk g g
    let vals := subtotals itemRow (crossCount b s A.select) A.axis row
    let scattered := A.rowMem g g sel cross m
    Entry A.axis g g r → r 36 = DiagonalResidueRAM.word w sel → r 37 = DiagonalResidueRAM.word w cross →
    l.Loaded n (readings pub) (readings m) → OwnedStages.Protected l n (pub 0).val src →
    (pub 0).val+56 ∈ src → (pub 0).val+88 ∈ src →
    readings m ((pub 0).val+56) = d^(n+1) → readings m ((pub 0).val+88) = A.singleBase →
    SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase →
    (∀ (t : Fin (singlePairTrials n d)), D.selected t → ∀ j < blocks*(h*b),
      D.address t+j ∉ src ∧ D.address t+j < 2^w) →
    CheckImage l src n actual claimed rows m → passesLengths b s A.select (A.axis,rows) →
    LocalRow.Space l w n b h K s (readings pub 0) actual claimed →
    d^(n+1) ≤ 2^w → declarationCap n d blocks b h s < 2^w →
    desc+8+h ≤ A.singleBase → (∀ x ∈ src, LocalRow.Protected n h actual desc x) →
    TraceRun pub mac (diagonalRole n b h K s) r m (rowChoices D.selected D.localBits)
      (singleStageCost D + LocalRow.diagonalTicks n b h K s blocks A.axis g)
      (fun t mt => LocalRow.Return h actual desc (readings r) (readings scattered) vals (.ofWords t mt) ∧
        (∀ j : Fin (n+1), readings mt (actual+j.val) = rows row j) ∧
        (∀ x, A.BankWord x → mt x = scattered x) ∧ ∀ x ∈ src, mt x = m x) := by
  intro l D desc row vals scattered entry rs rc loaded protect fz fb zAt bankAt room dest image pass space labelFit capFit
    bankAfter sourceSafe
  have empty : D.crossingWords = [] := by simp only [D,Data.single,SingleRowData.crossingWords,ite_true]
  have prepared := D.preparedRow_of_streams src m (empty ▸ Resident.nil src m D.crossing) dest
  have eqMem : scattered = (D.before m (singlePairTrials n d)).2 := by
    simp only [scattered,Data.rowMem,dite_eq_right (lt_irrefl g),D]
  have keepSrc : ∀ x ∈ src, scattered x = m x := eqMem ▸ D.before_source m prepared _
  have im := image.transfer keepSrc
  have frame := protect.loaded loaded keepSrc
  have truth (j : Fin (n+1)) : vals j = rows row j := (pass.1 row j).symm
  have first := A.diagonalSide_run_words pub mac src r m g sel cross power header entry rs rc loaded space.frameFit
    prepared fz fb zAt bankAt room
  have next (u : Bank w) (mu : Memory w) (held : Keeps r u) (muEq : mu = scattered) :
      TraceRun pub mac (LocalRow.diagonalChecked n b h K s) u mu [] (LocalRow.diagonalTicks n b h K s blocks A.axis g)
        (fun t mt => LocalRow.Return h actual desc (readings r) (readings scattered) vals (.ofWords t mt) ∧
          (∀ j : Fin (n+1), readings mt (actual+j.val) = rows row j) ∧
          (∀ x, A.BankWord x → mt x = scattered x) ∧ ∀ x ∈ src, mt x = m x) := by
    subst mu
    have en := entry.keep held
    have ck := LocalRow.diagonalChecked_run pub mac u scattered l A.axis g b h K s actual claimed A.select rows
      frame im.actualAt im.claimedAt im.table space rfl labelFit capFit en.zero en.one en.axis en.left en.right
    apply (traceRun_unsigned (ck.complete truth) (LocalRow.diagonalChecked_unsigned n b h K s)).mono le_rfl
    intro t mt ret
    refine ⟨⟨ret.vertex.trans (congrArg Fin.val (held 7 (by decide))),
      ret.cursor.trans (congrArg Fin.val (held 22 (by decide))),
      ret.bound.trans (congrArg Fin.val (held 23 (by decide))),ret.row,ret.outside⟩,
      fun j => (ret.row j).trans (truth j),fun x hx => Fin.ext (ret.outside x ?_),fun x hx => ?_⟩
    · exact checker_bank_protected A power header actual claimed _ space bankAfter x hx
    · exact (Fin.ext (ret.outside x (sourceSafe x hx))).trans (keepSrc x hx)
  simpa only [diagonalRole,List.append_nil] using first.seq (fun u mu ret => next u mu ret.1 ret.2.2.2)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRowAllocation

/-! # Address bounds shared by all owned views of the native team loop

The primary and secondary headers precede the packet array. The power
table and ordered shared buffers may also follow the whole vertex directory.
Every store to a packet or singleton is separated from those actual sources.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally
open Padding.Banks
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0390 (packet_end_le)

variable {w n d blocks b h K s : ℕ} (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout)

/-- The primary/secondary headers, alphabet powers, and actual ordered endpoint views. -/
def source (power n : ℕ) : Set ℕ :=
  (Set.Ico (l.header+13+l.d*l.d*(n+1)) (l.header+13+2*(l.d*l.d*(n+1))+(n+1)) ∪
    Set.Ico l.ownerBase (l.ownerBase+l.d)) ∪ (
  Set.Ico l.frame (l.frame+112) ∪ Set.Ico l.header (l.header+13) ∪
    Set.Ico power (power+n+1) ∪ Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)))

/-- Common header and address arithmetic used for either directed role of a symbol pair. -/
def rowLayout (power : ℕ) : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,l.header,A.packetBase⟩

/-- Allocation of the true physical data and all immutable inputs. Each
condition refers to one complete contiguous range, independent of any row. -/
structure Allocation (power vertexBase stop w : ℕ) : Prop where
  /-- Numeric conditions for reading the frame and iterating the local packet counters. -/
  packets : PacketRoom (rowLayout A l power) w n b h K s l.frame
  /-- The product-label key and whole singleton reservation fit in one word. -/
  singles : SingleRoom w n d (blocks*(h*b)) l.frame A.singleBase
  /-- The singleton array follows every packet rectangle. -/
  orderPackets : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase
  /-- Vertex records follow every ordered singleton. -/
  orderSingles : A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ vertexBase
  /-- The directory sentinel is an actual machine word. -/
  endFit : stop < 2^w
  /-- The whole primary frame precedes the packet reservation. -/
  frame : l.frame+112 ≤ A.packetBase
  /-- All secondary header words precede the packet reservation. -/
  header : l.header+13 ≤ A.packetBase
  /-- Both dense declaration tables and all public totals precede the packet bank. -/
  declaration : l.header+13+2*(l.d*l.d*(n+1))+(n+1) ≤ A.packetBase
  /-- The greedy group owner array lies outside all scatter and directory writes. -/
  owners : l.ownerBase+l.d ≤ A.packetBase ∨ stop ≤ l.ownerBase
  /-- The powers lie outside the complete scatter and directory interval. -/
  powers : power+n+1 ≤ A.packetBase ∨ stop ≤ power
  /-- All ordered endpoint views lie outside the complete scatter and directory interval. -/
  views : l.viewBase+l.stride*(l.d*l.d) ≤ A.packetBase ∨ stop ≤ l.viewBase

variable {A l} {power vertexBase stop : ℕ}

/-- The setup code reads the actual header words and powers from this source. -/
theorem frame_protected : Protected (rowLayout A l power) n l.frame (source l power n) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro j hj
    have upper : j < 112 := by simp at hj; omega
    exact Or.inr (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left upper _⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (by decide : 7 < 13) _⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (by decide : 8 < 13) _⟩)))
  · intro j hj
    exact Or.inr (Or.inl (Or.inr ⟨Nat.le_add_right ..,by change power+j < power+n+1; omega⟩))

/-- Every primary frame word is in the preserved source. -/
theorem primary {j : ℕ} (hj : j < 112) : l.frame+j ∈ source l power n :=
  Or.inr (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))

/-- Each source address lies entirely before the packet array or beyond
the global vertex-directory sentinel, independently of the current side. -/
theorem Allocation.outside (a : Allocation A l power vertexBase stop w) {j : ℕ}
    (hj : j ∈ source l power n) : j < A.packetBase ∨ stop ≤ j := by
  rcases hj with (decl | owner) | (((frame | header) | powers) | views)
  · exact Or.inl (decl.2.trans_le a.declaration)
  · exact a.owners.elim (fun low => Or.inl (owner.2.trans_le low)) (fun hi => Or.inr (hi.trans owner.1))
  · exact Or.inl (frame.2.trans_le a.frame)
  · exact Or.inl (header.2.trans_le a.header)
  · exact a.powers.elim (fun low => Or.inl (powers.2.trans_le low)) (fun hi => Or.inr (hi.trans powers.1))
  · exact a.views.elim (fun low => Or.inl (views.2.trans_le low)) (fun hi => Or.inr (hi.trans views.1))

/-- Every physical packet write in every selected row is in its actual
allocated rectangle, outside all immutable sources. -/
theorem Allocation.packetDest (a : Allocation A l power vertexBase stop w) (space : vertexBase ≤ stop)
    (p : Packet n d blocks) {j : ℕ} (hj : j < bankWidth n b h K s) :
    A.packetAddr p+j ∉ source l power n ∧ A.packetAddr p+j < 2^w := by
  have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
  have hi := (Nat.add_lt_add_left hj (A.packetAddr p)).trans_le ((packet_end_le A p).trans a.orderPackets)
  have lim := (Nat.le_add_right _ _).trans (a.orderSingles.trans space)
  exact ⟨fun inside => (a.outside inside).elim (by omega) (by omega),(hi.trans_le lim).trans a.endFit⟩

/-- Every ordered label pair has a represented destination interval disjoint
from the immutable inputs, including pairs outside the selected direction. -/
theorem Allocation.singleDest (a : Allocation A l power vertexBase stop w) (space : vertexBase ≤ stop)
    (u v : Label (n+1) d) {j : ℕ} (hj : j < blocks*(h*b)) :
    let addr := singleBase A.singleBase (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
    addr ∉ source l power n ∧ addr < 2^w := by
  intro addr
  let k := (finFunctionFinEquiv u).val*d^(n+1)+(finFunctionFinEquiv v).val
  have hk : k < d^(n+1)*d^(n+1) := by
    have hi := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
    change (finFunctionFinEquiv v).val+d^(n+1)*(finFunctionFinEquiv u).val < _ at hi
    simpa only [k,Nat.mul_comm,Nat.add_comm] using hi
  have step := Nat.mul_le_mul_right (blocks*(h*b)) hk
  rw [Nat.succ_mul] at step
  change A.singleBase+k*(blocks*(h*b))+j ∉ _ ∧ A.singleBase+k*(blocks*(h*b))+j < _
  have room := a.orderSingles.trans space
  have lower := (Nat.le_add_right ..).trans a.orderPackets
  exact ⟨fun inside => (a.outside inside).elim (by omega) (by omega),by have := a.endFit; omega⟩

/-- Shared input words remain resident when the source is enlarged to include
the header and power-table fields of the current team. -/
theorem resident_views {m : Memory w} {ptr : ℕ} {xs : List Bool}
    (read : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m ptr xs) :
    Resident (source l power n) m ptr xs :=
  ⟨read.bits,fun j hj => ⟨Or.inr (Or.inr (read.addresses j hj).1),(read.addresses j hj).2⟩⟩

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingBanksPast

/-! # Direct chronological bank invariant on the actual returned native memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical HostAddress TeamRows RoutingISA VPVNP.BurstRAM

variable {n blocks b h K s w : ℕ} {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)

/-- Every owned local view strictly before the native cursor is resident in this memory. -/
def Data.Past (owner : Fin l.d → ℕ) (q : ℕ) (m : Memory w) : Prop :=
  ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID →
    (finProdFinEquiv (x.row A.axis)).val < q → A.Holds m x

/-- Empty prefix, for any input memory. -/
theorem Data.past_zero (owner : Fin l.d → ℕ) (m : Memory w) : A.Past (l := l) owner 0 m :=
  fun _ _ h0 => (Nat.not_lt_zero _ h0).elim

/-- The actual returned memory of an owned row extends the invariant. Only the
bank-word readback of the just-executed role is used. Its scratch contents are arbitrary. -/
theorem Data.Past.step {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ}
    {m mt : Memory w} (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val m)
    (sel cross : ℕ) (sep : A.Separate) (hw : 0 < w)
    (words : ∀ a, A.BankWord a → mt a = A.rowMem (pairAt l.d q).1 (pairAt l.d q).2 sel cross m a) :
    A.Past (l := l) owner (q.val+1) mt := by
  intro x owned passed
  apply A.holds_of_words words
  by_cases eq : (finProdFinEquiv (x.row A.axis)).val = q.val
  · have atRow : pairAt l.d q = x.row A.axis := by
      change finProdFinEquiv.symm q = _
      rw [← Fin.ext eq,Equiv.symm_apply_apply]
    rw [atRow]
    exact A.row_hits sep hw sel cross m x
  · exact A.row_keeps sep hw _ _ sel cross m x (old x owned (by omega))

/-- A foreign row cannot be the designated row of any owned view; its actual skip
therefore advances the cursor without a memory change. -/
theorem Data.Past.skip {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {m : Memory w}
    (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val m) (foreign : owner (pairAt l.d q).1 ≠ l.teamID) :
    A.Past (l := l) owner (q.val+1) m := by
  intro x owned passed
  apply old x owned
  by_contra! h
  have eq : finProdFinEquiv (x.row A.axis) = q := Fin.ext (by omega)
  have atRow : pairAt l.d q = x.row A.axis := by change finProdFinEquiv.symm q = _; rw [← eq,Equiv.symm_apply_apply]
  exact foreign (atRow ▸ owned)

/-- At the final cursor, the actual memories carrying this invariant have all physical
endpoint words in the padding verifier's address convention. -/
theorem Data.endBanks_of_past {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (mem : Team → Memory w) (hw : 0 < w)
    (past : ∀ t, (A.atTeam pack singles t).Past (l := {l with teamID := number t})
      (number ∘ group) (l.d*l.d) (mem t)) :
    EndBanks A.axis group pack singles (fun t => readings (mem t)) (fun q => A.value q.1.val q.2) A.demand K s := by
  apply A.endBanks_of_views hw
  intro t x hit
  exact past t x (congrArg number hit) (finProdFinEquiv (x.row A.axis)).isLt

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamDeclarationChecks

/-! # Declaration entries forced by actual returning owned-role visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.LocalRow RoutingISA.CellDispatch Cube.Physical Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM

/-- Addresses of the table, subtotal workspace, and selector bank on the team that checks the row. -/
structure CheckAddresses where
  /-- Base of the powers of the alphabet size. -/
  powers : ℕ
  /-- Secondary header. -/
  header : ℕ
  /-- Physical selector and packet bank. -/
  bank : ℕ
  /-- Temporary row of recomputed subtotals. -/
  actual : ℕ
  /-- Dense table of advertised coordinate counts. -/
  claimed : ℕ

/-- The frame operands read by the strict and diagonal role programs. -/
def CheckAddresses.layout (v : CheckAddresses) (d blocks b h : ℕ) : OwnedRowSetup.Layout :=
  ⟨d,blocks,h*b,v.powers,v.header,v.bank⟩

/-- Concrete metadata and word values at the checker entry, after the scatter. The table
contains the received declaration. The subtotal area may initially contain arbitrary words. -/
structure CheckWords {n d w : ℕ} (blocks b h K s : ℕ) (v : CheckAddresses) (pub : Arg → Word w)
    (decl : LengthDeclaration n d) (x y : Fin d) (r : Bank w) (m : Memory w) : Prop where
  /-- Frame operands and addressable powers. -/
  loaded : (v.layout d blocks b h).Loaded n (readings pub) (readings m)
  /-- Actual-row pointer. -/
  actual : readings m v.header = v.actual
  /-- Claimed-row pointer. -/
  claimed : readings m (v.header+1) = v.claimed
  /-- All claimed table words came from the declaration. -/
  table : CubeLengths.StoredRows (readings m) v.claimed decl.2
  /-- The concrete scratch and table intervals fit and have the required order. -/
  space : Space (v.layout d blocks b h) w n b h K s (readings pub 0) v.actual v.claimed
  /-- Registers carry the decoded coordinate and the actual two grouping symbols. -/
  entry : OwnedStages.Entry decl.1 x y r

/-- The second program of a genuine strict-side return validates the declared counts of its
row against the actual selector fields surviving the scatter. -/
theorem strictRole_counts {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (select : Packet n d blocks → Selector n K h) (pair : Symbols d)
    {r m es t mt} (run : Runs pub mac (strictRole n b h K s) r m es t mt)
    (inputs : ∀ {gs u mu}, Runs pub mac (OwnedStages.strictSide n b h K s) r m gs u mu →
      ∃ v : CheckAddresses, CheckWords blocks b h K s v pub decl pair.val.1 pair.val.2 u mu ∧
        ∀ p : {p : Packet n d blocks // p.1.1 decl.1 = pair}, SelectorRead.Stored (readings mu)
          (v.bank+packetIndex p.val*bankWidth n b h K s) (select p.val))
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ j, decl.2 (Sym2.mk pair.val.1 pair.val.2) j = subtotals itemRow (crossCount b s select) decl.1
      (Sym2.mk pair.val.1 pair.val.2) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := seq_split run
  obtain ⟨v,z,stored⟩ := inputs scatter
  have ok := ((strictChecked_run pub mac u mu (v.layout d blocks b h) decl.1 pair b h K s
    v.actual v.claimed select decl.2 z.loaded z.actual z.claimed z.table z.space rfl labels packets cap
    stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checked).1
  exact fun j => (ok j).symm

/-- The repeated-symbol role validates its one complete singleton orientation. -/
theorem diagonalRole_counts {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (select : Packet n d blocks → Selector n K h) (x : Fin d)
    {r m es t mt} (run : Runs pub mac (diagonalRole n b h K s) r m es t mt)
    (inputs : ∀ {gs u mu}, Runs pub mac (OwnedStages.diagonalSide n) r m gs u mu →
      ∃ v : CheckAddresses, CheckWords blocks b h K s v pub decl x x u mu)
    (labels : d^(n+1) ≤ 2^w) (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ j, decl.2 (Sym2.mk x x) j = subtotals itemRow (crossCount b s select) decl.1 (Sym2.mk x x) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := seq_split run
  obtain ⟨v,z⟩ := inputs scatter
  have ok := ((diagonalChecked_run pub mac u mu (v.layout d blocks b h) decl.1 x b h K s
    v.actual v.claimed select decl.2 z.loaded z.actual z.claimed z.table z.space rfl labels cap
    z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checked).1
  exact fun j => (ok j).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
