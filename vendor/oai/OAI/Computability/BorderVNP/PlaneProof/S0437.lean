module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0412
public import OAI.Computability.BorderVNP.PlaneProof.S0432
public import OAI.Computability.BorderVNP.PlaneProof.S0328
public import OAI.Computability.BorderVNP.PlaneProof.S0117

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleStages

/-! # Directory progress at the genuine allocated row endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.OwnedStages

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {original m mt : Memory w} {r t : Bank w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
include P

/-- Each concrete callback of the allocated scanner extends the full chronological
triple column. Separation from previous triples follows from the actual bank,
checker and cursor allocation and does not require them in the immutable inputs. -/
theorem stage (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (old : Past (l := l) A owner base (key v) m)
    (done : PhysicalStages A power actual pub r m t mt v) : Past (l := l) A owner base (key v+1) mt := by
  cases done with
  | strict p high out ready result =>
    let q := finProdFinEquiv (oriented p high)
    have atPair : pairAt l.d q = oriented p high := finProdFinEquiv.symm_apply_apply _
    have actualCursor : out = base+3*vertexPrefix l (wordOwner owner) n blocks q.val :=
      ready.output.symm.trans cursor
    let D := A.packet p high (l.view q.val) (l.crossing q.val)
    let S := A.side power l.header out
    have subtotal : actual+(n+1) ≤ A.packetBase := P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
    have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
    have singles : A.singleBase ≤ base := (Nat.le_add_right ..).trans P.allocation.orderSingles
    have room : base ≤ out := actualCursor ▸ Nat.le_add_right ..
    apply old.strict q p high atPair (atPair ▸ owned)
    · intro x lo hi
      exact P.strict_directory_word p high _ _ out ready result lo (hi.trans_eq actualCursor.symm)
    · rw [← actualCursor]
      exact strict_stored D S ready result (subtotal.trans (packets.trans (singles.trans room)))
        (P.afterScratch.trans (singles.trans room))
  | diagonal g verified =>
    let q := finProdFinEquiv (g,g)
    have atPair : pairAt l.d q = (g,g) := finProdFinEquiv.symm_apply_apply _
    apply old.diagonal q (by rw [atPair])
    intro x lo _
    exact diagonalRole_directory g (l.view q.val) (l.crossing q.val) P.allocation P.checker P.afterScratch verified lo

/-- Every actual strict or diagonal callback keeps all words beyond the reserved
vertex column. A fixed deck placed there survives both scatters and the two
temporary arrays of the local declaration verifier. -/
theorem stage_above (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (done : PhysicalStages A power actual pub r m t mt v) (a : ℕ) (upper : stop ≤ a) : mt a=m a := by
  have finalRoom : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have singleRoom := P.allocation.orderSingles.trans (finalRoom.trans upper)
  have singles : A.singleBase ≤ a := (Nat.le_add_right ..).trans singleRoom
  have subtotal : actual+(n+1) ≤ A.packetBase := P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
  have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
  cases done with
  | strict p high out ready ret =>
    let q := key (oriented p high)
    let D := A.packet p high (l.view q) (l.crossing q)
    let S := A.side power l.header out
    have outEq : out=base+3*vertexPrefix l (wordOwner owner) n blocks q := ready.output.symm.trans cursor
    have ends : out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ a := by
      rw [outEq]
      exact (P.strictRoom p high owned).trans upper
    obtain ⟨u,mu,side,check⟩ := ret.stages
    have above := OwnedVertex.rowImage_above (blocks := blocks) A.axis p high A.packetBase
      (bankWidth n b h K s) (selectorWidth n K h) out (readings (scattered D S m)) (Physical.Owned.packetTrials n l.d blocks)
    dsimp only at above
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at above
    have unchanged := scattered_after_singletons D S m a ready.stride.ge ready.packetsBeforeSingletons singleRoom
    exact Fin.ext ((check.outside a ⟨.inr (subtotal.trans (packets.trans singles)),.inr (P.afterScratch.trans singles)⟩).trans
      ((congrFun side.image a).trans ((above a ends).trans (congrArg Fin.val unchanged))))
  | diagonal g verified =>
    exact diagonalRole_directory g _ _ P.allocation P.checker P.afterScratch verified (finalRoom.trans upper)

/-- The machine-word count slot precedes the whole vertex directory in this
actual physical setup. -/
theorem frame_before : l.frame+46 < base := by
  have h₁ := P.allocation.frame
  have h₂ := P.allocation.orderPackets
  have h₃ := P.allocation.orderSingles
  omega

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalRun

/-! # Native execution of every owned row and publication of the verified banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m : Memory w}

/-- Choose the physical role by the two actual symbols returned by the native preparation. -/
theorem PhysicalSetup.roleRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (output : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key v) (.ofWords r m)) :
    TraceRun pub mac (if v.1 = v.2 then diagonalRole n b h K s else strictRole n b h K s) r m
      (A.privateTapeAt l (key v)) (physicalCostAt l blocks b h K s A.axis (key v))
      (PhysicalReturn A power actual pub v r m) := by
  rcases v with ⟨a,e⟩
  change TraceRun pub mac (if a = e then _ else _) _ _ _ _ _
  rcases lt_trichotomy a e with lo | eq | hi
  · rw [ite_eq_right lo.ne]
    exact P.strictRun mac ⟨(a,e),lo⟩ false owned r same output prep
  · subst e
    rw [ite_eq_left rfl]
    exact P.diagonalRun mac a r same prep
  · rw [ite_eq_right hi.ne']
    exact P.strictRun mac ⟨(e,a),hi⟩ true owned r same output prep

/-- Native completion carries the real vertex count, every local packet and singleton read,
and the preserved source words. The pre-publication memory is the genuine return of the row scan. -/
structure PhysicalCompletion (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ)
    (power base : ℕ) (original : Memory w) (J : ℕ → Memory w → Prop) (t : Bank w) (mt : Memory w) : Prop where
  vertex : readings t 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)
  views : ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID → A.Holds mt x
  count : readings mt (l.frame+46) = vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mt a = original a
  publication : ∃ pre : Memory w, J (l.d*l.d) pre ∧ mt = publishVertexCount pre l.frame
    (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))

/-- Execute the complete native program. An additional property of the returned memory
can be propagated by inspecting its genuine scatter and checker histories on each owned row. -/
theorem PhysicalSetup.physical_run_induction (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (J : ℕ → Memory w → Prop) (start : J 0 original)
    (skip : ∀ v : Fin l.d × Fin l.d, owner v.1 ≠ l.teamID → ∀ mu, J (key v) mu → J (key v+1) mu)
    (step : ∀ v : Fin l.d × Fin l.d, owner v.1 = l.teamID → ∀ u mu t mt,
      J (key v) mu → readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v) →
      PhysicalStages A power actual pub u mu t mt v → J (key v+1) mt) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (PhysicalCompletion A owner power base original J) := by
  let I (q : ℕ) (mu : Memory w) := (∀ a ∈ source l power n, mu a = original a) ∧ A.Past (l := l) owner q mu ∧ J q mu
  have first : I 0 original := ⟨fun _ _ => rfl,A.past_zero owner original,start⟩
  have inventory (q : ℕ) (mu : Memory w) (hi : I q mu) := P.inventory hi.1
  have pairKey (q : Fin (l.d*l.d)) : key (pairAt l.d q) = q.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have ownerEq (q : Fin (l.d*l.d)) : wordOwner owner (q.val/l.d) = owner (pairAt l.d q).1 := by
    have digit := (key_digits (pairAt l.d q)).1
    rw [pairKey q] at digit
    rw [digit,wordOwner,dite_eq_left (pairAt l.d q).1.isLt]
  have miss (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) ≠ l.teamID)
      (mu : Memory w) (hi : I q mu) : I (q+1) mu := by
    let f : Fin (l.d*l.d) := ⟨q,hq⟩
    have foreign : owner (pairAt l.d f).1 ≠ l.teamID := (ownerEq f) ▸ ho
    have old : J (key (pairAt l.d f)) mu := (pairKey f).symm ▸ hi.2.2
    have vk : key (pairAt l.d f) = q := pairKey f
    exact ⟨hi.1,Data.Past.skip f hi.2.1 foreign,by simpa only [vk] using skip _ foreign mu old⟩
  have visit (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) = l.teamID)
      (u : Bank w) (mu : Memory w) (hi : I q mu)
      (output : readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) :
      TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu
        (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q) (fun t mt =>
          I (q+1) mt ∧ readings t 7 = readings u 7+(if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
          readings t 22 = q ∧ readings t 23 = l.d*l.d) := by
    let f : Fin (l.d*l.d) := ⟨q,hq⟩
    let v := pairAt l.d f
    have vk : key v = q := pairKey f
    have owned : owner v.1 = l.teamID := (ownerEq f) ▸ ho
    have digits := key_digits v
    rw [vk] at digits
    have eq : (q/l.d = q%l.d) ↔ (v.1 = v.2) := by rw [digits.1,digits.2]; exact ⟨Fin.ext,congrArg Fin.val⟩
    have branch {α : Type} (x y : α) : (if q/l.d = q%l.d then x else y) = (if v.1 = v.2 then x else y) := by
      by_cases hd : q/l.d = q%l.d
      · simp only [ite_eq_left hd,ite_eq_left (eq.mp hd)]
      · simp only [ite_eq_right hd,ite_eq_right (fun hv => hd (eq.mpr hv))]
    have output' : readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v) := vk.symm ▸ output
    have run := P.roleRun mac v owned u hi.1 output' (vk.symm ▸ prep)
    rw [branch,branch]
    rw [vk] at run
    apply run.mono le_rfl
    intro t mt ret
    have next : A.Past (l := l) owner (q+1) mt := P.past_step f hi.2.1 (by simpa only [vk] using ret.bankWords)
    exact ⟨⟨fun x hx => (ret.sourceWords x hx).trans (hi.1 x hx),next,
      by simpa only [vk] using step v owned u mu t mt (vk.symm ▸ hi.2.2) output' ret.stages⟩,
      ret.vertex,ret.cursor.trans vk,ret.bound⟩
  have run := ownedGroups_run pub mac n blocks b h K s l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)
    (A.privateTapeAt l) I base r original P.fits P.seed.frame first inventory miss visit
  apply run.mono le_rfl
  rintro t mt ⟨vertex,pre,hi,published⟩
  obtain ⟨views,count,src⟩ := P.publish_readback hi.2.1 hi.1 published
  exact ⟨vertex,views,count,src,pre,hi.2.2,published⟩

/-- All owned row inputs are correct in the final returned memory of the assembled native evaluator. -/
theorem ownedGroups_physical_run (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (PhysicalCompletion A owner power base original (fun _ _ => True)) :=
  P.physical_run_induction mac r (fun _ _ => True) trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedDiagonalSound

/-! # Reading the actual private choices of an arbitrary returned diagonal role

Only the singleton scatter can draw private bits. Its actual chronological event
word determines the scattered bank even if it differs from the supplied witness.
The unsigned checker reads the declaration and preserves the recovered bank,
previous vertex records and the source words of later roles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages Physical Physical.Owned Scatter Padding.Banks
open TeamRowSources VPVNP.BurstRAM DiagonalResidueRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- The complete return has precisely its recovered private singleton word. Its checker
proves the claimed row, retains the true bank and leaves every previous vertex address alone.
The argument uses only the decoded declaration and native readiness conditions. -/
theorem diagonal_role_recover (g : Fin l.d)
    (ready : DiagonalReady A l power g pub r m)
    (protection : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : l.d^(n+1) ≤ 2^w) (capFit : declarationCap n l.d blocks b h s < 2^w)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (afterSingles : A.singleBase+l.d^(n+1)*l.d^(n+1)*(blocks*(h*b)) ≤ base)
    (checkSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual
      (LocalRow.head (rowLayout A l power) n b h K s) x)
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      readings t 7 = readings r 7 ∧ readings t 22 = readings r 22 ∧ readings t 23 = readings r 23 ∧
      (∀ j, subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g) j = rows (Sym2.mk g g) j) ∧
      (∀ x, A.BankWord x → mt x = (E.before m (singlePairTrials n l.d)).2 x) ∧
      (∀ x ∈ source l power n, mt x = m x) ∧ ∀ x ≥ base, mt x = m x := by
  intro q D E
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  have unsigned := checker.unsigned_events (LocalRow.diagonalChecked_unsigned n b h K s)
  have quiet : TraceOK hs [] hs.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (unsigned e he).1,fun e he => (unsigned e he).2⟩
  have tape : (gs++hs).flatMap TeamRAM.Event.choices = gs.flatMap TeamRAM.Event.choices := by
    simp only [List.flatMap_append,quiet.2.1,List.append_nil]
  let L := rowLayout A l power
  let rowBits := gs.flatMap TeamRAM.Event.choices
  let recovered := D.withTape (ChoiceTape.extend rowBits)
  have identified : E = recovered := congrArg (fun bits => D.withTape (ChoiceTape.extend bits)) tape
  obtain ⟨trace,_,held,_,_,image⟩ := singleStage_recover pub mac L D (source l power n) r m
    ready.entry ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  change mu = (recovered.before m (singlePairTrials n l.d)).2 at image
  have prep : recovered.PreparedRow (source l power n) m := D.prepared_withTape _ m ready.prepared
  have keep x (hx : x ∈ source l power n) : mu x = m x :=
    (congrFun image x).trans (recovered.before_source m prep _ x hx)
  have im := input.transfer keep
  have en := ready.entry.keep held
  have checked := (LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protection.loaded ready.loaded keep) im.actualAt im.claimedAt im.table space rfl labelsFit capFit
    en.zero en.one en.axis en.left en.right).sound checker
  obtain ⟨truth,ret⟩ := checked
  rw [identified]
  refine ⟨?_,ret.vertex.trans (congrArg Fin.val (held 7 (by decide))),
    ret.cursor.trans (congrArg Fin.val (held 22 (by decide))),
    ret.bound.trans (congrArg Fin.val (held 23 (by decide))),truth,?_,?_,?_⟩
  · have joined := trace.append quiet
    rw [List.append_nil] at joined
    refine ⟨rfl,joined.2.1.trans ?_,joined.2.2⟩
    congr! 1
  · intro x word
    exact (Fin.ext (ret.outside x (checker_bank_protected A power l.header actual claimed (readings pub 0)
      space afterScratch x word))).trans (congrFun image x)
  · intro x hx
    exact (Fin.ext (ret.outside x (checkSafe x hx))).trans (keep x hx)
  · intro x hx
    have above := afterSingles.trans hx
    have single : A.singleBase ≤ x := (Nat.le_add_right ..).trans above
    have low : actual+(n+1) ≤ L.bank :=
      space.beforeClaim.trans ((Nat.le_add_right ..).trans space.beforeBank)
    have head := LocalRow.bank_le_head L n b h K s
    have hi : LocalRow.head L n b h K s+8+h ≤ x := afterScratch.trans single
    have check := ret.outside x ⟨.inr (by omega),.inr hi⟩
    exact (Fin.ext check).trans ((congrFun image x).trans (recovered.final_outside m _ x (.inr above)))

/-- The physical setup and actual outer prepare supply all the operands for inverting
an arbitrary normal return, including the true grouping coordinate and public owner cursor. -/
theorem PhysicalSetup.diagonal_role_sound (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (g : Fin l.d) (same : ∀ x ∈ source l power n, m x = original x)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d ∧
      (∀ j, subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g) j = rows (Sym2.mk g g) j) ∧
      (∀ x, A.BankWord x → mt x = (E.before m (singlePairTrials n l.d)).2 x) ∧
      (∀ x ∈ source l power n, mt x = m x) ∧ ∀ x ≥ base, mt x = m x := by
  have before : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have ready := diagonal_ready P.seed P.allocation g r before same prep
  have protect : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n) := by
    change OwnedStages.Protected _ _ (readings pub 0) _
    rw [P.seed.frame]
    exact frame_protected
  obtain ⟨trace,vert,cur,bound,rest⟩ := diagonal_role_recover g ready protect (P.image.transfer same) P.checker
    P.labelsFit P.capFit P.afterScratch P.allocation.orderSingles P.checkSafe run
  exact ⟨trace,vert,cur.trans prep.cursor,bound.trans prep.bound,rest⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
