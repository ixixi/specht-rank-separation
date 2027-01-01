module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0382
public import OAI.Computability.BorderVNP.PlaneProof.S0419
public import OAI.Computability.BorderVNP.PlaneProof.S0397
public import OAI.Computability.BorderVNP.PlaneProof.S0365
public import OAI.Computability.BorderVNP.PlaneProof.S0356

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalSetup

/-! # Physical input of the complete owned-group traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- The decoded inputs, address bounds and delivered buffers at the entrance of
the evaluator. The resident buffers are needed only for strict views owned by the team. -/
structure PhysicalSetup (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ)
    (power base stop actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  seed : Seed A l power pub m
  allocation : Allocation A l power base stop w
  fits : l.Fits w
  fields : l.Fields (readings m)
  directory : readings m (l.frame+78) = base
  owners : ∀ g : Fin l.d, readings m (l.ownerBase+g.val) = owner g
  capacity : base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ≤ stop
  image : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m
  authentic : passesLengths b s A.select (A.axis,rows)
  checker : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed
  labelsFit : l.d^(n+1) ≤ 2^w
  packetFit : packetTrials n l.d blocks*(h*s) < 2^w
  capFit : declarationCap n l.d blocks b h s < 2^w
  afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase
  checkSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual (LocalRow.head (rowLayout A l power) n b h K s) x
  selectorWords : ∀ p : Symbols l.d, ∀ high : Bool, owner (oriented p high).1 = l.teamID →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m
      (l.view (key (oriented p high))) (commonSelectors A.select A.axis p)
  crossingWords : ∀ p : Symbols l.d, ∀ high : Bool, owner (oriented p high).1 = l.teamID →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m
      (l.view (key (oriented p high))+(commonSelectors A.select A.axis p).length)
      (commonCrossings b A.axis p A.select A.supply (fun z => A.value z.1.val z.2))

variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {m mu : Memory w}

private theorem secondary {j : ℕ} (hj : j < 13) : l.header+j ∈ source l power n :=
  Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))

/-- Each preparation reads the same physical inventory even after earlier scatter and checker stores. -/
theorem source_inventory (fields : l.Fields (readings m)) (directory : readings m (l.frame+78) = base)
    (owners : ∀ g : Fin l.d, readings m (l.ownerBase+g.val) = owner g)
    (same : ∀ a ∈ source l power n, mu a = m a) :
    l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g := by
  have fr (j : ℕ) (hj : j < 112) : readings mu (l.frame+j) = readings m (l.frame+j) :=
    congrArg Fin.val (same _ (primary hj))
  have hd (j : ℕ) (hj : j < 13) : readings mu (l.header+j) = readings m (l.header+j) :=
    congrArg Fin.val (same _ (secondary hj))
  refine ⟨⟨(fr _ (by decide)).trans fields.team,(fr _ (by decide)).trans fields.symbols,
    (fr _ (by decide)).trans fields.declaration,(fr _ (by decide)).trans fields.owners,
    (fr _ (by decide)).trans fields.views,(fr _ (by decide)).trans fields.spacing,
    (hd _ (by decide)).trans fields.axis,(hd _ (by decide)).trans fields.selectors⟩,
    (fr _ (by decide)).trans directory,?_⟩
  intro g hg
  have mem : l.ownerBase+g ∈ source l power n := Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hg _⟩)
  rw [wordOwner,dite_eq_left hg]
  exact (show readings mu (l.ownerBase+g) = readings m (l.ownerBase+g) from congrArg Fin.val (same _ mem)).trans
    (owners ⟨g,hg⟩)

/-- Inventory for the evaluator after the shared payload has been decoded. -/
theorem PhysicalSetup.inventory (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (same : ∀ a ∈ source l power n, mu a = m a) :
    l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g :=
  source_inventory P.fields P.directory P.owners same

/-- No prefix of the chronological traversal requires more vertex records than its completed run. -/
theorem vertexPrefix_mono (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (n blocks : ℕ) :
    Monotone (vertexPrefix l owner n blocks) := by
  apply monotone_nat_of_le_succ
  intro q
  simp only [vertexPrefix,Finset.sum_range_succ]
  exact Nat.le_add_right ..

/-- The directory has room for the entire current strict view, including its last triple. -/
theorem strict_prefix_room (capacity : base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ≤ stop)
    (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID) :
    let q := key (oriented p high)
    base+3*vertexPrefix l (wordOwner owner) n blocks q+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ stop := by
  intro q
  have hq : q < l.d*l.d := (finProdFinEquiv (oriented p high)).isLt
  have digits := key_digits (oriented p high)
  have ine : (oriented p high).1.val ≠ (oriented p high).2.val := by
    cases high <;> simp only [oriented,Bool.false_eq_true,ite_false,ite_true,Prod.fst_swap,Prod.snd_swap]
    · exact fun h => p.property.ne (Fin.ext h)
    · exact fun h => p.property.ne' (Fin.ext h)
  have ok : wordOwner owner (q/l.d) = l.teamID := by
    rw [digits.1]
    simpa only [wordOwner,dite_eq_left (oriented p high).1.isLt] using owned
  have distinct : q/l.d ≠ q%l.d := by rw [digits.1,digits.2]; exact ine
  have bound := Nat.add_le_add_left (Nat.mul_le_mul_left 3
    (vertexPrefix_mono l (wordOwner owner) n blocks hq)) base
  have leq := bound.trans capacity
  rw [show vertexPrefix l (wordOwner owner) n blocks (q+1) =
    vertexPrefix l (wordOwner owner) n blocks q+strictVertices n l.d blocks by
      simp [vertexPrefix,Finset.sum_range_succ,ok,distinct]] at leq
  simpa only [strictVertices,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.mul_comm,Nat.mul_left_comm] using leq

/-- Directory room at a strict row of an authentic physical assignment. -/
theorem PhysicalSetup.strictRoom (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID) :
    let q := key (oriented p high)
    base+3*vertexPrefix l (wordOwner owner) n blocks q+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ stop :=
  strict_prefix_room P.capacity p high owned

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedRoleCosts

/-! # Charging the row programs at their actual dispatch keys

The quotient and remainder of the native counter select an ordered endpoint
view. Its physical role allowance is exactly the sum used by the scatter,
vertex emission and declaration check on that side. The same keys occur in
the linear team clock and in its sum over ordered symbol pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Scatter Padding.Banks TeamRowSources TeamRowClock

variable {n d blocks b h K s : ℕ}

/-- Physical role allowance for the native outer row cursor, with zero outside
the allocated table of ordered pairs. -/
def physicalCostAt (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1)) (q : ℕ) :=
  roleAt (physicalRoleTicks blocks b h K s axis : Fin l.d → Fin l.d → ℕ) q

/-- A valid outer cursor retrieves the two symbols of its finite product index. -/
theorem physicalCostAt_pair (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1))
    (q : Fin (l.d*l.d)) :
    physicalCostAt l blocks b h K s axis q.val =
      physicalRoleTicks blocks b h K s axis (pairAt l.d q).1 (pairAt l.d q).2 := by
  simp only [physicalCostAt,roleAt,dite_eq_left q.isLt,Fin.eta,pairAt]

/-- The key of an oriented pair addresses its exact charged role. -/
theorem physicalCostAt_key (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1))
    (alphabet : l.d = d) (p : Fin d × Fin d) :
    physicalCostAt l blocks b h K s axis (key p) = physicalRoleTicks blocks b h K s axis p.1 p.2 := by
  subst d
  exact roleAt_pair _ p.1 p.2

private theorem strict_check (i : Fin (n+1)) (pair : Symbols d) :
    strictCheckTicks i pair blocks b h K s = LocalRow.strictTicks n b h K s blocks i pair := by
  simp only [strictCheckTicks,LocalRow.strictTicks,show LocalRow.finish.slots = 5 from rfl,Nat.add_assoc]

private theorem diagonal_check (i : Fin (n+1)) (g : Fin d) :
    diagonalCheckTicks i g blocks b h K s = LocalRow.diagonalTicks n b h K s blocks i g := by
  simp only [diagonalCheckTicks,LocalRow.diagonalTicks,show LocalRow.finish.slots = 5 from rfl,Nat.add_assoc]

/-- Both possible endpoint orders of a strict row charge the physical packet,
the two singleton orientations, the directory pass and the strict checker. -/
theorem strictRole_ticks (D : PacketRowData n d blocks b h K s) (S : SideData n d blocks b h) :
    physicalRoleTicks blocks b h K s D.axis (oriented D.pair D.high).1 (oriented D.pair D.high).2 =
      sideCost D S + LocalRow.strictTicks n b h K s blocks D.axis D.pair := by
  let first := D.singletonRow D.pair.val.1 D.pair.val.2 S.bank 0 0 S.value
  let second := D.singletonRow D.pair.val.2 D.pair.val.1 S.bank 0 0 S.value
  have cost := strict_stage_cost (K := K) (s := s) D.axis D.pair first second
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  dsimp only at cost
  rw [strict_check] at cost
  cases high : D.high
  · exact cost.1
  · exact cost.2

/-- On the actual directed key, the physical cost equals the allowance of
`strictRole_run` for the real packet and singleton bank data. -/
theorem physicalCostAt_strict (l : TeamRowPrepare.Layout) (A : Data n d blocks b h K s)
    (alphabet : l.d = d) (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ) :
    physicalCostAt l blocks b h K s A.axis (key (oriented pair high)) =
      sideCost (A.packet pair high sel cross) (A.side power header out) +
        LocalRow.strictTicks n b h K s blocks A.axis pair := by
  rw [physicalCostAt_key l blocks b h K s A.axis alphabet]
  exact strictRole_ticks (A.packet pair high sel cross) (A.side power header out)

/-- A repeated-symbol dispatch key pays exactly one singleton pass and the
actual diagonal declaration checker. -/
theorem physicalCostAt_diagonal (l : TeamRowPrepare.Layout) (A : Data n d blocks b h K s)
    (alphabet : l.d = d) (g : Fin d) (sel cross : ℕ) :
    physicalCostAt l blocks b h K s A.axis (key (g,g)) =
      singleStageCost (A.single g g sel cross) + LocalRow.diagonalTicks n b h K s blocks A.axis g := by
  rw [physicalCostAt_key l blocks b h K s A.axis alphabet,← diagonal_check]
  exact diagonal_stage_cost _ _ _ rfl rfl rfl

/-- The linear native scan charges each role exactly when the physical owner
table assigns its first symbol to the team. Setup and the final guard occur once. -/
theorem ticks_physicalCostAt (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (blocks b h K s : ℕ) (axis : Fin (n+1)) :
    ticks l owner (physicalCostAt l blocks b h K s axis) =
      TeamRowPrepare.setup.slots + teamClock (fun u : Fin l.d => owner u.val) l.teamID
        (TeamRowPrepare.prepare.slots+5) (physicalRoleTicks blocks b h K s axis) + 1 := by
  rw [ticks,linear_teamClock]
  simp only [physicalCostAt,roleAt_pair]

/-- Changing from the dispatch alphabet to the schedule's equal alphabet gives
the exact clock used by `checkedTeamTicks_le_sq` and its eventual exterior bound. -/
theorem ticks_at_scheduled_alphabet (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (blocks b h K s : ℕ) (axis : Fin (n+1)) (alphabet : l.d = d) :
    ticks l owner (physicalCostAt l blocks b h K s axis) =
      ticks l owner (roleAt (physicalRoleTicks blocks b h K s axis : Fin d → Fin d → ℕ)) := by
  subst d
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRawStrictReturn

/-! # Reading a canonical declaration row from its real strict-side execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch RoutingISA.OwnedStages RoutingISA.OwnedVertex
open Physical Physical.Owned Tally Scatter VPVNP.BurstRAM DiagonalResidueRAM

/-- Every real strict-side return observes its own selector words in the incoming prefix.
Both singleton passes and the vertex writer leave precisely those selector fields available
to the subsequent checker, regardless of the incoming crossing words. -/
theorem rawStrict_return {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (v : CheckAddresses) (decl : LengthDeclaration n d) (pair : Symbols d) (high : Bool)
    (single sel out : ℕ) (src : Set ℕ) (raw : List Bool) {r : Bank w} {m : Memory w} {es t mt}
    (entry : Entry decl.1 pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (selAt : r 36 = word w sel) (outAt : readings r 7 = out)
    (loaded : (v.layout d blocks b h).Loaded n (readings pub) (readings m))
    (image : CheckImage (v.layout d blocks b h) src n v.actual v.claimed decl.2 m)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (singleAt : readings m ((pub 0).val+88) = single)
    (space : RawSideSpace blocks b h K s v single out decl.1 pair pub src)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h) (bits : Resident src m sel raw)
    (run : Runs pub mac (strictSide n b h K s) r m es t mt) :
    CheckWords blocks b h K s v pub decl pair.val.1 pair.val.2 t mt ∧
      (∀ x ∈ src, mt x = m x) ∧ (∀ j, Control j → j ≠ 7 → t j = r j) ∧
      t 36 = word w (sel+raw.length) ∧ readings t 7 = out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧
      ∃ S : Packet n d blocks → Selector n K h, raw = commonSelectors S decl.1 pair ∧
        ∀ p : {p : Packet n d blocks // p.1.1 decl.1 = pair}, SelectorRead.Stored (readings mt)
          (v.bank+packetIndex p.val*bankWidth n b h K s) (S p.val) := by
  obtain ⟨_,y,my,_,_,scatter,vertices⟩ := seq_split run
  obtain ⟨_,u,mu,_,_,pack,doubled⟩ := seq_split scatter
  let L := v.layout d blocks b h
  obtain ⟨control1,sel1,source1,S,observed,stored⟩ := rawPacketStage_return pub mac L src decl.1 pair high
    sel raw r m entry group selAt loaded space.packet space.packetSource len bits pack
  -- Only geometry and the recovered selectors are used by the singleton/vertex suffix.
  let D : PacketRowData n d blocks b h K s := ⟨decl.1,pair,high,v.bank,bankWidth n b h K s,sel,0,S,
    fun _ _ _ => false,fun _ _ _ => false⟩
  let A : SideData n d blocks b h := ⟨v.powers,v.header,single,out,fun _ _ => false⟩
  have room : RawTailRoom D A pub src := ⟨rfl,space.packet,space.singleton,space.frame,space.fields,
    space.singleSource,space.beforeSingle,space.beforeVertex,space.directory,space.source⟩
  have z := (congrArg Fin.val (source1 _ space.fields.1)).trans zAt
  have bank := (congrArg Fin.val (source1 _ space.fields.2)).trans singleAt
  obtain ⟨control2,sel2,cursor,source2,final⟩ := rawTail_return D A src (entry.keep control1)
    ((congrArg Fin.val (control1 _ (by decide))).trans group) ((congrArg Fin.val (control1 _ (by decide))).trans outAt)
    (space.frame.loaded loaded source1) z bank room stored doubled vertices
  have keep (j : Reg) (hj : Control j) (h7 : j ≠ 7) := (control2 j hj h7).trans (control1 j hj)
  have old (x : ℕ) (hx : x ∈ src) := (source2 x hx).trans (source1 x hx)
  have im := image.transfer old
  have k (j : Reg) (hj : Control j) (h7 : j ≠ 7) := congrArg Fin.val (keep j hj h7)
  refine ⟨⟨space.frame.loaded loaded old,im.actualAt,im.claimedAt,im.table,space.checker,?_⟩,old,keep,
    sel2.trans sel1,cursor,S,observed,fun p => final p.val p.property⟩
  exact ⟨(k _ (by decide) (by decide)).trans entry.zero,(k _ (by decide) (by decide)).trans entry.one,
    (k _ (by decide) (by decide)).trans entry.axis,(k _ (by decide) (by decide)).trans entry.left,
    (k _ (by decide) (by decide)).trans entry.right⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
