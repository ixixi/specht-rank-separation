module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0397
public import OAI.Computability.BorderVNP.PlaneProof.S0425

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamVertexDirectoryFrame

/-! # Retention of earlier native vertex triples at strict and diagonal visits

The packet and singleton stores lie below the directory's starting address.
The subsequent checker touches only its local subtotal and descriptor regions.
At a strict visit the vertex append begins at the current cursor, so every
previous record remains available without including it in the routed source set.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Physical.Owned Scatter Padding.Banks Tally VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ}

/-- The concrete packet scatter and the two oriented singleton scatters all leave
addresses past the singleton allocation alone. -/
theorem scattered_after_singletons (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (m : Memory w) (x : ℕ) (stride : bankWidth n b h K s ≤ D.stride)
    (pack : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank)
    (singles : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ x) : scattered D A m x = m x := by
  let st := D.before m (packetTrials n d blocks)
  let lo := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank st.sel st.cross A.value
  let next := lo.before st.mem (singlePairTrials n d)
  let hi := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank st.sel next.1 A.value
  change (hi.before next.2 _).2 x = _
  rw [hi.final_outside _ _ x (.inr singles)]
  change (lo.before st.mem _).2 x = _
  rw [lo.final_outside _ _ x (.inr singles)]
  apply D.before_invariant m (fun u => u x = m x) rfl _ _ le_rfl
  intro p _ z old
  apply (D.visit_outside p z x (.inr ?_)).trans old
  have endBound := Nat.mul_le_mul_right D.stride (LocalRow.index_lt p)
  rw [Nat.succ_mul] at endBound
  have upper := pack.trans ((Nat.le_add_right ..).trans singles)
  change D.base + packetIndex p*D.stride + bankWidth n b h K s ≤ x
  omega

/-- A word of an already emitted triple survives both the actual strict-side
scatter/append and the subsequent native declaration check. -/
theorem StrictReturn.directory_word {D : PacketRowData n d blocks b h K s} {A : SideData n d blocks b h}
    {pub : Arg → Word w} {src : Set ℕ} {actual : ℕ} {r t : Bank w} {m mt : Memory w}
    (ready : SideReady D A pub src r m) (ret : StrictReturn D A src actual r m t mt) (x : ℕ)
    (singles : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ x) (old : x < A.out)
    (subtotal : actual+(n+1) ≤ x) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ x) :
    mt x = m x := by
  obtain ⟨u,mu,side,check⟩ := ret.stages
  have eqCheck := check.outside x ⟨.inr subtotal,.inr scratch⟩
  have eqAppend := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride
    (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2 x old
  have eqScatter := scattered_after_singletons D A m x ready.stride.ge ready.packetsBeforeSingletons singles
  exact Fin.ext (eqCheck.trans (((congrFun side.image x).trans eqAppend).trans (congrArg Fin.val eqScatter)))

/-- On the allocated team frame every past triple is protected. The bound follows
from the native allocation and checker layout even for addresses outside the input source set. -/
theorem PhysicalSetup.strict_directory_word {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m mt : Memory w}
    {r t : Bank w} {src : Set ℕ} (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (pair : Symbols l.d) (high : Bool) (sel cross out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power l.header out) pub src r m)
    (ret : StrictReturn (A.packet pair high sel cross) (A.side power l.header out) src actual r m t mt)
    {x : ℕ} (past : base ≤ x) (below : x < out) : mt x = m x := by
  have highBank := P.allocation.orderSingles.trans past
  have scratch := P.afterScratch.trans ((Nat.le_add_right ..).trans highBank)
  have subtotal : actual+(n+1) ≤ A.packetBase :=
    P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
  have packet : A.packetBase ≤ LocalRow.head (TeamRowSources.rowLayout A l power) n b h K s :=
    LocalRow.bank_le_head (TeamRowSources.rowLayout A l power) n b h K s
  exact ret.directory_word ready x highBank below
    (subtotal.trans (packet.trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans scratch)))) scratch

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalRoles

/-! # Genuine native role histories for every physical row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- The two possible verified native role histories on a directed symbol row. -/
inductive PhysicalStages (A : Data n l.d blocks b h K s) (power actual : ℕ)
    (pub : Arg → Word w) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) :
    Fin l.d × Fin l.d → Prop
  | strict (p : Symbols l.d) (high : Bool) (out : ℕ)
      (ready : SideReady (A.packet p high (l.view (key (oriented p high))) (l.crossing (key (oriented p high))))
        (A.side power l.header out) pub (source l power n) r m)
      (result : StrictReturn (A.packet p high (l.view (key (oriented p high))) (l.crossing (key (oriented p high))))
        (A.side power l.header out) (source l power n) actual r m t mt) : PhysicalStages A power actual pub r m t mt
        (oriented p high)
  | diagonal (g : Fin l.d)
      (verified : LocalRow.Return h actual (LocalRow.head (rowLayout A l power) n b h K s)
        (readings r) (readings (A.rowMem g g (l.view (key (g,g))) (l.crossing (key (g,g))) m))
        (subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g)) (.ofWords t mt)) :
        PhysicalStages A power actual pub r m t mt (g,g)

/-- The native return carries the real bank writes, source preservation, all
three loop cursors, and the concrete scatter/checker stages. -/
structure PhysicalReturn (A : Data n l.d blocks b h K s) (power actual : ℕ)
    (pub : Arg → Word w) (v : Fin l.d × Fin l.d) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  vertex : readings t 7 = readings r 7 + (if v.1 = v.2 then 0 else 3*strictVertices n l.d blocks)
  cursor : readings t 22 = key v
  bound : readings t 23 = l.d*l.d
  sourceWords : ∀ x ∈ source l power n, mt x = m x
  bankWords : ∀ x, A.BankWord x → mt x = A.rowMem v.1 v.2 (l.view (key v)) (l.crossing (key v)) m x
  stages : PhysicalStages A power actual pub r m t mt v

variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m : Memory w}

private theorem strict_ne (p : Symbols l.d) (high : Bool) : (oriented p high).1 ≠ (oriented p high).2 := by
  cases high
  · exact p.property.ne
  · exact p.property.ne'

private theorem strictTape (A : Data n l.d blocks b h K s) (p : Symbols l.d) (high : Bool) :
    let v := oriented p high
    let q := key v
    A.privateTapeAt l q = rowChoices packetTrialValid (A.packet p high (l.view q) (l.crossing q)).choices := by
  intro v q
  have hq : q < l.d*l.d := (finProdFinEquiv v).isLt
  have pair : pairAt l.d ⟨q,hq⟩ = v := finProdFinEquiv.symm_apply_apply v
  rw [Data.privateTapeAt,dite_eq_left hq,pair,Data.privateRowBits]
  cases high
  · exact dite_eq_left p.property
  · simp only [v,oriented,ite_true,Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,
      dite_eq_right (not_lt_of_ge p.property.le),dite_eq_left p.property]

private theorem strictBank (A : Data n l.d blocks b h K s) (p : Symbols l.d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) :
    A.rowMem (oriented p high).1 (oriented p high).2 sel cross m = A.strictMem p high sel cross m := by
  cases high
  · exact dite_eq_left p.property
  · simp only [Data.rowMem,oriented,ite_true,Prod.fst_swap,Prod.snd_swap,
      dite_eq_right (not_lt_of_ge p.property.le),dite_eq_left p.property]

/-- Execute an authentic strict row starting from the actual prepared registers and resident delivered streams. -/
theorem PhysicalSetup.strictRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID)
    (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (output : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key (oriented p high)))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m)) :
    let v := oriented p high
    let q := key v
    TraceRun pub mac (strictRole n b h K s) r m (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q)
      (PhysicalReturn A power actual pub v r m) := by
  intro v q
  let out := base+3*vertexPrefix l (wordOwner owner) n blocks q
  have before : base ≤ out := Nat.le_add_right ..
  have room := P.strictRoom p high owned
  have ready := strict_ready P.seed P.allocation p high r out output before room same prep
    (P.selectorWords p high owned) (P.crossingWords p high owned)
  have dir (x : ℕ) (hx : x ∈ source l power n) : x < out ∨ out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ x := by
    rcases P.allocation.outside hx with low | hi
    · have packet : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
      have single : A.singleBase ≤ base := (Nat.le_add_right ..).trans P.allocation.orderSingles
      exact Or.inl (low.trans_le (packet.trans (single.trans before)))
    · exact Or.inr (room.trans hi)
  have run := strictRole_run (mac := mac) (A.packet p high (l.view q) (l.crossing q)) (A.side power l.header out) r m ready
    actual claimed rows (P.image.transfer same) P.checker P.labelsFit P.packetFit P.capFit P.authentic dir P.checkSafe
  rw [strictTape A p high,physicalCostAt_strict l A rfl p high (l.view q) (l.crossing q) power l.header out]
  apply run.mono le_rfl
  intro t mt ht
  have vertex : readings t 7 = out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) := ht.vertex
  obtain ⟨u,mu,side,verified⟩ := ht.stages
  refine ⟨?_,ht.cursors.1.trans prep.cursor,ht.cursors.2.trans prep.bound,ht.source,?_,.strict p high out ready ht⟩
  · rw [ite_eq_right (strict_ne p high),output,vertex]
    simp only [strictVertices,out,q,v,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  · intro x hx
    rw [strictBank A p high]
    exact (Fin.ext (verified.outside x (checker_bank_protected A power l.header actual claimed _
      P.checker P.afterScratch x hx))).trans (A.strictSide_words p high _ _ power l.header out ready side x hx)

/-- Execute the one-family diagonal callback, using the empty common crossing stream and the local private bits. -/
theorem PhysicalSetup.diagonalRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (g : Fin l.d) (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m)) :
    let q := key (g,g)
    TraceRun pub mac (diagonalRole n b h K s) r m (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q)
      (PhysicalReturn A power actual pub (g,g) r m) := by
  intro q
  have room : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have run := diagonalRole_dispatch_framed mac P.seed P.allocation g r room same prep P.image P.authentic
    P.checker P.labelsFit P.capFit P.afterScratch P.checkSafe
  rw [physicalCostAt_diagonal l A rfl g (l.view q) (l.crossing q)]
  apply run.mono le_rfl
  rintro t mt ⟨⟨vertex,cursor,bound,_,bank,src⟩,checked⟩
  exact ⟨by simpa only [ite_true,Nat.add_zero] using vertex,cursor,bound,src,bank,.diagonal g checked⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalReadback

/-! # Owned input banks after publishing the vertex directory

The team traversal establishes each incident input in the memory returned
by its row program. The final store to frame field 46 is below both scatter
banks, so the published memory retains the established inputs and all other
public source words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Padding.Banks TeamRowSources RoutingISA VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ}
variable {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {m pre mt : Memory w}

/-- A physical row return extends the bank invariant at its actual ordinal.
The allocation separates the two banks and the frame bound supplies a nonzero
machine word width. -/
theorem PhysicalSetup.past_step (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val pre)
    (words : ∀ a, A.BankWord a →
      mt a = A.rowMem (pairAt l.d q).1 (pairAt l.d q).2 (l.view q.val) (l.crossing q.val) pre a) :
    A.Past (l := l) owner (q.val+1) mt := by
  have positive : 0 < w := by
    by_contra! zero
    have hz := Nat.eq_zero_of_le_zero zero
    have bound := P.fits.frameFit
    rw [hz] at bound
    simp at bound
  exact old.step q (l.view q.val) (l.crossing q.val)
    (A.separate_of_allocated P.allocation.orderPackets) positive words

private theorem afterFrame (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (a : ℕ) (word : A.BankWord a) : l.frame+112 ≤ a := by
  rcases word with ⟨z,rfl⟩ | ⟨p,j,rfl⟩
  · have lo : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
    exact (P.allocation.frame.trans lo).trans
      (show A.singleBase ≤ A.singleAddr z from (Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    exact (P.allocation.frame.trans lo).trans (Nat.le_add_right ..)

/-- Publishing the count preserves every reserved packet or singleton word. -/
theorem PhysicalSetup.publish_bankWord (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (count a : ℕ) (word : A.BankWord a) :
    publishVertexCount pre l.frame count a = pre a := by
  apply publishVertexCount_other
  have lower := afterFrame P a word
  omega

/-- The actual count store preserves the established bank words at every prefix. -/
theorem PhysicalSetup.publish_past (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    {q : ℕ} (count : ℕ) (past : A.Past (l := l) owner q pre) :
    A.Past (l := l) owner q (publishVertexCount pre l.frame count) :=
  fun x owned passed => A.holds_of_words (P.publish_bankWord count) x (past x owned passed)

/-- After the last row and the count store, every physically owned endpoint
word or packet vertex can be read in the published memory. -/
theorem PhysicalSetup.publish_holds (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (count : ℕ) (past : A.Past (l := l) owner (l.d*l.d) pre)
    (x : View n l.d blocks (h*b)) (owned : owner (x.row A.axis).1 = l.teamID) :
    A.Holds (publishVertexCount pre l.frame count) x :=
  P.publish_past count past x owned (finProdFinEquiv (x.row A.axis)).isLt

/-- Read back all owned physical inputs and the complete vertex count from
the actual returned memory. The other immutable words agree with entry memory. -/
theorem PhysicalSetup.publish_readback (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (past : A.Past (l := l) owner (l.d*l.d) pre) (same : ∀ a ∈ source l power n, pre a = m a)
    (published : mt = publishVertexCount pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))) :
    (∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID → A.Holds mt x) ∧
    readings mt (l.frame+46) = vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ∧
    (∀ a ∈ source l power n, a ≠ l.frame+46 → mt a = m a) := by
  subst mt
  have countFit : vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) < 2^w := by
    have cap := P.capacity
    have room := P.allocation.endFit
    omega
  exact ⟨P.publish_holds _ past,publishVertexCount_here pre l.frame _ countFit,
    fun a inside other => (publishVertexCount_other pre l.frame _ a other).trans (same a inside)⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
