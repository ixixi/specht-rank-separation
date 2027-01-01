module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0412
public import OAI.Computability.BorderVNP.PlaneProof.S0437
public import OAI.Computability.BorderVNP.PlaneProof.S0425

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeGroupLow

/-! # Survival of the original packed geometry in each native owner callback

The genuine packet and singleton scatter starts above the geometry. The
vertex append follows both banks, and the local checker touches its subtotal
and descriptor arrays. Consequently any returning row preserves every word
below the subtotal base even for private choices different from a supplied witness.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.OwnedStages
open scoped Classical

private theorem scattered_low {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s) (S : SideData n d blocks b h)
    (m : Memory w) (x : ℕ) (packet : x < D.base) (single : x < S.bank) : scattered D S m x = m x := by
  let st := D.before m (packetTrials n d blocks)
  let lo := D.singletonRow D.pair.val.1 D.pair.val.2 S.bank st.sel st.cross S.value
  let next := lo.before st.mem (singlePairTrials n d)
  let hi := D.singletonRow D.pair.val.2 D.pair.val.1 S.bank st.sel next.1 S.value
  change (hi.before next.2 _).2 x = _
  rw [hi.final_outside _ _ x (.inl single)]
  change (lo.before st.mem _).2 x = _
  rw [lo.final_outside _ _ x (.inl single)]
  exact D.before_invariant m (fun u => u x=m x) rfl (fun p _ z old =>
    (D.visit_outside p z x (.inl (packet.trans_le (Nat.le_add_right ..)))).trans old) _ le_rfl

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original m mt : Memory w} {r t : Bank w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
private theorem low_banks : actual ≤ A.packetBase ∧ A.packetBase ≤ A.singleBase ∧ A.singleBase ≤ base := by
  exact ⟨(Nat.le_add_right ..).trans (P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)),
    (Nat.le_add_right ..).trans P.allocation.orderPackets,(Nat.le_add_right ..).trans P.allocation.orderSingles⟩

include P in
private theorem strict_low (p : Symbols l.d) (high : Bool) (own : owner (oriented p high).1=l.teamID)
    (same : ∀ a ∈ source l power n, m a=original a)
    (cursor : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key (oriented p high)))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m))
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) : ∀ x < actual, mt x=m x := by
  let q := key (oriented p high)
  let out := base+3*vertexPrefix l (wordOwner owner) n blocks q
  let D := A.packet p high (l.view q) (l.crossing q)
  let S := A.side power l.header out
  obtain ⟨subtotal,packet,single⟩ := low_banks P
  have before : base ≤ out := Nat.le_add_right ..
  have room := P.strictRoom p high own
  have ready := strict_ready P.seed P.allocation p high r out cursor before room same prep (P.selectorWords p high own) (P.crossingWords p high own)
  have sep (a : ℕ) (ha : a ∈ source l power n) : a < out ∨ out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ a :=
    (P.allocation.outside ha).elim (fun lo => .inl (lo.trans_le (packet.trans (single.trans before)))) (fun hi => .inr (room.trans hi))
  obtain ⟨dem,sup,_,_,ret,_⟩ := strict_return_sound D S ready actual claimed rows (P.image.transfer same) P.checker
    P.labelsFit P.packetFit P.capFit sep P.checkSafe run
  let E := D.withWords dem sup
  obtain ⟨u,mu,side,check⟩ := ret.stages
  intro x lower
  have lo := lower.trans_le subtotal
  have head : A.packetBase ≤ LocalRow.head (layout E S.power S.header) n b h K s := LocalRow.bank_le_head (layout E S.power S.header) n b h K s
  have vertex := (OwnedVertex.rowImage_frame (blocks := blocks) E.axis E.pair E.high E.base E.stride (selectorWidth n K h)
    S.out (readings (scattered E S m)) (packetTrials n l.d blocks)).2 x (lo.trans_le (packet.trans (single.trans before)))
  exact Fin.ext ((check.outside x ⟨.inl lower,.inl (lo.trans_le head)⟩).trans
    ((congrFun side.image x).trans (vertex.trans (congrArg Fin.val (scattered_low E S m x lo (lo.trans_le packet))))))

include P in
private theorem diagonal_low (g : Fin l.d) (same : ∀ a ∈ source l power n, m a=original a)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    {es} (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) : ∀ x < actual, mt x=m x := by
  let L := rowLayout A l power
  let q := key (g,g)
  let D := A.single g g (l.view q) (l.crossing q)
  have ready := diagonal_ready P.seed P.allocation g r ((Nat.le_add_right ..).trans P.capacity) same prep
  have protect : OwnedStages.Protected L n (pub 0).val (source l power n) := by
    change OwnedStages.Protected _ _ (readings pub 0) _
    rw [P.seed.frame]
    exact frame_protected
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  let E := D.withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices))
  obtain ⟨_,_,held,_,_,image⟩ := singleStage_recover pub mac L D (source l power n) r m ready.entry
    ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2 ready.labels
    ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  change mu = (E.before m (singlePairTrials n l.d)).2 at image
  have keep x (hx : x ∈ source l power n) : mu x=m x :=
    (congrFun image x).trans (E.before_source m (D.prepared_withTape _ m ready.prepared) _ x hx)
  have input := (P.image.transfer same).transfer keep
  have en := ready.entry.keep held
  have checked := (LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protect.loaded ready.loaded keep) input.actualAt input.claimedAt input.table P.checker rfl P.labelsFit P.capFit
    en.zero en.one en.axis en.left en.right).sound checker
  obtain ⟨subtotal,packet,_⟩ := low_banks P
  have head : A.packetBase ≤ LocalRow.head L n b h K s := LocalRow.bank_le_head L n b h K s
  intro x lower
  exact (Fin.ext (checked.2.outside x ⟨.inl lower,.inl (lower.trans_le (subtotal.trans head))⟩)).trans
    ((congrFun image x).trans (E.final_outside _ _ x (.inl (lower.trans_le (subtotal.trans packet)))))

include P in
/-- The complete strict or diagonal callback preserves the packed geometry below
the local subtotal, on every actual return with the publicly assigned owner. -/
theorem role_low (v : Fin l.d × Fin l.d) (own : owner v.1=l.teamID)
    (same : ∀ a ∈ source l power n, m a=original a)
    (cursor : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key v) (.ofWords r m))
    {es} (run : Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) r m es t mt) :
    ∀ x < actual, mt x=m x := by
  rcases v with ⟨u,z⟩
  change Runs pub mac (if u=z then _ else _) _ _ _ _ _ at run
  rcases lt_trichotomy u z with less|rfl|greater
  · rw [ite_eq_right less.ne] at run
    exact strict_low P ⟨(u,z),less⟩ false own same cursor prep run
  · rw [ite_eq_left rfl] at run
    exact diagonal_low P u same prep run
  · rw [ite_eq_right greater.ne'] at run
    exact strict_low P ⟨(z,u),greater⟩ true own same cursor prep run

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleStrictInverse

/-! # Chronological directory and memory effects of every returning strict role -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.OwnedStages
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original m mt : Memory w} {r t : Bank w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

/-- The actual per-row postcondition needed to invert the complete program's
native loop. Its ordinal, limit, and triple cursor are all true register words. -/
structure StepReturn (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ) (power base stop : ℕ)
    (v : Fin l.d × Fin l.d) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  next : Past (l := l) A owner base (key v+1) mt
  sourceWords : ∀ a ∈ source l power n, mt a=m a
  above : ∀ a, stop ≤ a → mt a=m a
  vertex : readings t 7=readings r 7+(if v.1=v.2 then 0 else 3*strictVertices n l.d blocks)
  cursor : readings t 22=key v
  bound : readings t 23=l.d*l.d

include P in
/-- Any successful strict role reads the public selector of the input packet
and appends precisely its owned vertices. The field deck and all previous
triple records survive arbitrary successful private choices. -/
theorem strict_step_sound (p : Symbols l.d) (high : Bool) (own : owner (oriented p high).1=l.teamID)
    (same : ∀ a ∈ source l power n, m a=original a)
    (old : Past (l := l) A owner base (key (oriented p high)) m)
    (cursor : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key (oriented p high)))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m))
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    StepReturn A owner power base stop (oriented p high) r m t mt := by
  let q := finProdFinEquiv (oriented p high)
  let out := base+3*vertexPrefix l (wordOwner owner) n blocks q.val
  let D := A.packet p high (l.view q.val) (l.crossing q.val)
  let S := A.side power l.header out
  have before : base ≤ out := Nat.le_add_right ..
  have room := P.strictRoom p high own
  have ready := strict_ready P.seed P.allocation p high r out cursor before room same prep (P.selectorWords p high own) (P.crossingWords p high own)
  have singleEnd := P.allocation.orderSingles
  have singles : A.singleBase ≤ base := (Nat.le_add_right ..).trans singleEnd
  have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
  have subtotal : actual+(n+1) ≤ base := P.checker.beforeClaim.trans
    ((Nat.le_add_right ..).trans (P.checker.beforeBank.trans (packets.trans singles)))
  have scratch := P.afterScratch.trans singles
  have separated (a : ℕ) (ha : a ∈ source l power n) : a < out ∨ out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ a := by
    exact (P.allocation.outside ha).elim (fun lo => .inl (lo.trans_le (packets.trans (singles.trans before))))
      (fun hi => .inr (room.trans hi))
  obtain ⟨x,z,_,entered,ret,_⟩ := strict_return_sound D S ready actual claimed rows (P.image.transfer same)
    P.checker P.labelsFit P.packetFit P.capFit separated P.checkSafe run
  let E := D.withWords x z
  have atRole : pairAt l.d q=oriented p high := finProdFinEquiv.symm_apply_apply _
  have records := strict_stored E S entered ret (subtotal.trans before) (scratch.trans before)
  have more : Past (l := l) A owner base (q.val+1) mt := by
    apply old.strict q p high atRole (atRole ▸ own)
    · intro a lo hi
      exact ret.directory_word entered a (singleEnd.trans lo) hi (subtotal.trans lo) (scratch.trans lo)
    · intro j
      have hit := records ⟨j.val,by simpa only [List.length_map,E,PacketRowData.withWords,D,Data.packet] using j.isLt⟩
      simp only [List.getElem_map] at hit ⊢
      exact hit
  have diff : (oriented p high).1≠(oriented p high).2 := by cases high <;> first | exact p.property.ne | exact p.property.ne'
  refine ⟨more,ret.source,?_,?_,ret.cursors.1.trans prep.cursor,ret.cursors.2.trans prep.bound⟩
  · intro a top
    have baseLe : base≤a := (before.trans ((Nat.le_add_right ..).trans room)).trans top
    obtain ⟨u,mu,side,check⟩ := ret.stages
    have upper := OwnedVertex.rowImage_above (blocks := blocks) A.axis p high A.packetBase
      (bankWidth n b h K s) (selectorWidth n K h) out (readings (scattered E S m)) (packetTrials n l.d blocks)
    dsimp only at upper
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at upper
    have scatter := scattered_after_singletons E S m a entered.stride.ge entered.packetsBeforeSingletons (singleEnd.trans baseLe)
    exact Fin.ext ((check.outside a ⟨.inr (subtotal.trans baseLe),.inr (scratch.trans baseLe)⟩).trans
      ((congrFun side.image a).trans ((upper a (room.trans top)).trans (congrArg Fin.val scatter))))
  · rw [ite_eq_right diff,cursor,ret.vertex]
    change out+(2*blocks*(l.d.choose 2)^n)*(3*2^n)=out+3*strictVertices n l.d blocks
    unfold strictVertices
    ring

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockLocalRoles

/-! # The native clock of arbitrary local row returns

A different team may reject its own row. The local bound follows from
the actual scatter trace and this row's checked words alone.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter TeamRows TeamRowClock
open Padding.Banks TeamRowSources RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM DiagonalResidueRAM

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem returning_test_cost {c : Code} {regs m es t mt} {ticks : ℕ} {ok : Prop} {P : NatState → Prop}
    (checked : TestRun pub mac c regs m ticks ok P) (det : c.deterministic=true)
    (run : Runs pub mac c regs m es t mt) : traceCost es ≤ ticks := by
  obtain ⟨fs,u,mu,other,bound,_⟩ := checked.complete (checked.sound run).1
  rw [(run.unique_of_deterministic det other).1]
  exact bound

/-- Arbitrary returned strict role, including both differently owned
endpoint views. No assumption is made on any unvisited declaration row. -/
theorem strictRole_return_cost (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    {r m es t mt} {src : Set ℕ} (ready : SideReady D A pub src r m) (actual claimed : ℕ)
    (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (OwnedStages.layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (OwnedStages.layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w)
    (separate : ∀ x ∈ src, x<A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x)
    (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    traceCost es ≤ physicalRoleTicks blocks b h K s D.axis
      (TeamRowSources.oriented D.pair D.high).1 (TeamRowSources.oriented D.pair D.high).2 := by
  obtain ⟨gs,u,mu,hs,rfl,side,check⟩ := CellDispatch.seq_split run
  obtain ⟨_,_,_,_,_,sideCap,_⟩ := strictSide_recover D A pub mac src r m ready side
  obtain ⟨v,z,stored⟩ := strict_check_words D A actual claimed rows ready input space separate side
  have test := LocalRow.strictChecked_run pub mac u mu (v.layout d blocks b h) D.axis D.pair b h K s
    v.actual v.claimed D.select rows z.loaded z.actual z.claimed z.table z.space rfl labels packets cap
    stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right
  have cost := returning_test_cost test (LocalRow.strictChecked_deterministic ..) check
  rw [strictRole_ticks D A]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add sideCap cost)

/-- Returning repeated-symbol role, using only the actual singleton bank
and the checker's own computed subtotals. -/
theorem diagonalRole_return_cost {l : TeamRowPrepare.Layout} (A : Padding.Banks.Data n l.d blocks b h K s)
    (power actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ) (g : Fin l.d) {r m es t mt}
    (ready : DiagonalReady A l power g pub r m)
    (protection : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labels : l.d^(n+1) ≤ 2^w) (cap : declarationCap n l.d blocks b h s < 2^w)
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    traceCost es ≤ physicalRoleTicks blocks b h K s A.axis g g := by
  let key := TeamRowSources.key (g,g)
  let D := A.single g g (l.view key) (l.crossing key)
  let L := rowLayout A l power
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  have hist := singleStage_recover pub mac L D (source l power n) r m
    ready.entry ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  let recovered := D.withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices))
  have after : mu=(recovered.before m (singlePairTrials n l.d)).2 := hist.2.2.2.2.2
  have prepared := D.prepared_withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices)) m ready.prepared
  have same x (hx : x ∈ source l power n) : mu x=m x :=
    (congrFun after x).trans (recovered.before_source m prepared _ x hx)
  have im := input.transfer same
  have en := ready.entry.keep hist.2.2.1
  have test := LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protection.loaded ready.loaded same) im.actualAt im.claimedAt im.table space rfl labels cap
    en.zero en.one en.axis en.left en.right
  have cost := returning_test_cost test (LocalRow.diagonalChecked_deterministic ..) checker
  have eq := TeamRows.physicalCostAt_diagonal l A rfl g (l.view key) (l.crossing key)
  rw [TeamRows.physicalCostAt_key l blocks b h K s A.axis rfl (g,g)] at eq
  rw [eq]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hist.2.1 cost)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
