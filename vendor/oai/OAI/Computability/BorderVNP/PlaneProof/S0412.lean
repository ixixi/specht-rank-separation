module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0405
public import OAI.Computability.BorderVNP.PlaneProof.S0318
public import OAI.Computability.BorderVNP.PlaneProof.S0390
public import OAI.Computability.BorderVNP.PlaneProof.S0382
public import OAI.Computability.BorderVNP.PlaneProof.S0374
public import OAI.Computability.BorderVNP.PlaneProof.S0329
public import OAI.Computability.BorderVNP.PlaneProof.S0297

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleFold

/-! # Complete chronological owned-vertex triple column

The prefix ends at precisely the physical cursor used by the native owned-group
program. A strict role appends its dense selected records, a diagonal role
preserves the existing column, and a foreign row performs no writes. Publication
of the resulting count preserves every completed record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open DiagonalTallyPacketEmit (Visit)
open scoped Classical

variable {w n d blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- Emitted vertices from the first `q` positions of the native square-table loop. -/
noncomputable def visited (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → ℕ) (team q : ℕ) :=
  ((List.finRange (d*d)).take q).flatMap (CubeVisits.teamRow axis blocks owner team)

private theorem prefix_step (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → ℕ) (team : ℕ) (q : Fin (d*d)) :
    visited axis blocks owner team (q.val+1) = visited axis blocks owner team q.val ++ CubeVisits.teamRow axis blocks owner team q := by
  unfold visited
  rw [List.take_succ_eq_append_getElem (by simpa only [List.length_finRange] using q.isLt)]
  simp only [List.flatMap_append,List.getElem_finRange,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

private theorem length_row (axis : Fin (n+1)) (blocks : ℕ) (i j : Fin d) :
    (CubeVisits.orderedRow axis blocks i j).length = if i=j then 0 else strictVertices n d blocks := by
  rcases lt_trichotomy i j with lo | rfl | hi
  · simp only [CubeVisits.orderedRow,dite_eq_left lo,ite_eq_right lo.ne,CubeVisits.row,List.length_ofFn]; rfl
  · simp only [CubeVisits.orderedRow,dite_eq_right (lt_irrefl i),List.length_nil,ite_true]
  · simp only [CubeVisits.orderedRow,dite_eq_right hi.not_gt,dite_eq_left hi,ite_eq_right hi.ne',CubeVisits.row,List.length_ofFn]; rfl

/-- The physical counter's prefix size is the actual number of entries in the
semantically ordered team directory, including both roles of a co-located pair. -/
theorem prefix_length (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin l.d → ℕ) (q : ℕ) (bound : q ≤ l.d*l.d) :
    (visited axis blocks owner l.teamID q).length = vertexPrefix l (wordOwner owner) n blocks q := by
  induction q with
  | zero => simp [visited,vertexPrefix]
  | succ q ih =>
    let k : Fin (l.d*l.d) := ⟨q,bound⟩
    let p := pairAt l.d k
    rw [prefix_step axis blocks owner l.teamID k,List.length_append,ih (by omega)]
    have hx : wordOwner owner (q/l.d) = owner p.1 := by
      have lo : q/l.d < l.d := p.1.isLt
      simp only [wordOwner,lo,dite_true]; rfl
    have eq : q/l.d = q%l.d ↔ p.1=p.2 := by
      change p.1.val = p.2.val ↔ p.1 = p.2
      exact Fin.val_inj
    simp only [vertexPrefix,Finset.sum_range_succ,hx]
    change _ + (if owner p.1=l.teamID then CubeVisits.orderedRow axis blocks p.1 p.2 else []).length = _
    by_cases o : owner p.1=l.teamID <;> by_cases same : p.1=p.2 <;>
      simp [o,same,length_row,eq] <;> simp [CubeVisits.orderedRow]

variable (A : Data n l.d blocks b h K s)

local notation "reading" => visit A.packetBase (bankWidth n b h K s) A.select A.demand A.supply

/-- The physical triplets for all already visited owned vertices are resident
at the actual consecutive addresses of the team's output column. -/
def Past (owner : Fin l.d → ℕ) (base q : ℕ) (mem : Memory w) : Prop :=
  Stored (readings mem) base ((visited A.axis blocks owner l.teamID q).map reading)

theorem past_zero (owner : Fin l.d → ℕ) (base : ℕ) (mem : Memory w) : Past (l := l) A owner base 0 mem := by
  intro i
  exact Fin.elim0 (by simpa only [visited,List.take_zero,List.flatMap_nil,List.map_nil,List.length_nil] using i)

variable {A} {owner : Fin l.d → ℕ} {base : ℕ} {m mt : Memory w}

/-- The excluded foreign row contributes no slots. -/
theorem Past.skip (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (miss : owner (pairAt l.d q).1 ≠ l.teamID) : Past (l := l) A owner base (q.val+1) m := by
  simpa only [Past,prefix_step,CubeVisits.teamRow,ite_eq_right miss,List.append_nil] using old

/-- An owned native role appends the physical column for its ordered row. -/
theorem Past.extend (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a)
    (appended : Stored (readings mt) (base+3*vertexPrefix l (wordOwner owner) n blocks q.val)
      ((CubeVisits.teamRow A.axis blocks owner l.teamID q).map reading)) : Past (l := l) A owner base (q.val+1) mt := by
  have count := prefix_length A.axis blocks owner q.val q.isLt.le
  unfold Past at old ⊢
  rw [prefix_step,List.map_append]
  apply Stored.append
  · apply old.preserve
    intro a lo hi
    simp only [List.length_map,count] at hi
    exact congrArg Fin.val (keep a lo hi)
  · simpa only [List.length_map,count] using appended

/-- A strict directed role appends the actual selected packet/vertex ranks
certified by `strict_stored`. -/
theorem Past.strict (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (pair : Symbols l.d) (high : Bool) (atRole : pairAt l.d q = if high then pair.val.swap else pair.val)
    (own : owner (pairAt l.d q).1 = l.teamID)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a)
    (appended : Stored (readings mt) (base+3*vertexPrefix l (wordOwner owner) n blocks q.val)
      ((CubeVisits.row A.axis pair high blocks).map reading)) : Past (l := l) A owner base (q.val+1) mt := by
  apply old.extend q keep
  rw [CubeVisits.teamRow,ite_eq_left own,atRole]
  have lt := pair.property
  cases high
  · simpa only [Bool.false_eq_true,ite_false,CubeVisits.orderedRow,dite_eq_left lt] using appended
  · simpa only [ite_true,Prod.fst_swap,Prod.snd_swap,CubeVisits.orderedRow,dite_eq_right lt.not_gt,dite_eq_left lt] using appended

/-- A diagonal role keeps the already emitted records and appends no vertices. -/
theorem Past.diagonal (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (same : (pairAt l.d q).1 = (pairAt l.d q).2)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a) :
    Past (l := l) A owner base (q.val+1) mt := by
  apply old.extend q keep
  intro i
  have empty : CubeVisits.teamRow A.axis blocks owner l.teamID q=[] := by
    dsimp only [CubeVisits.teamRow]
    split
    · simp only [CubeVisits.orderedRow,same,dite_eq_right (lt_irrefl _)]
    · rfl
  exact Fin.elim0 (by simpa only [empty,List.map_nil,List.length_nil] using i)

variable (A)

/-- After the true directory publication, frame word 46 is the length of the
owned semantic visit list, frame word 78 is its physical base, and every
published row has the exact three native words expected by the lookup. -/
theorem published (owner : Fin l.d → ℕ) (base : ℕ) (pre : Memory w) (r : Bank w)
    (past : Past (l := l) A owner base (l.d*l.d) pre)
    (ptr : readings pre (l.frame+78) = base) (frameBefore : l.frame+46 < base)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)) :
    let xs := CubeVisits.teamList A.axis blocks owner l.teamID
    let mt := publishVertexCount pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))
    readings mt (l.frame+46)=xs.length ∧ readings mt (l.frame+78)=base ∧
      ∀ i : Fin xs.length, (reading (xs.get i)).tripleAt (readings mt) (base+3*i.val) := by
  intro xs mt
  have full : visited A.axis blocks owner l.teamID (l.d*l.d)=xs := by
    simp only [visited,List.take_of_length_le (show (List.finRange (l.d*l.d)).length ≤ l.d*l.d by simp),xs,CubeVisits.teamList]
  have count := prefix_length A.axis blocks owner (l.d*l.d) le_rfl
  rw [full] at count
  have size : readings r 7 < 2^w := (r 7).isLt
  have fit : vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) < 2^w := by omega
  refine ⟨(publishVertexCount_here _ _ _ fit).trans count.symm,
    (congrArg Fin.val (publishVertexCount_other _ _ _ _ (by omega))).trans ptr,?_⟩
  unfold Past at past
  rw [full] at past
  have final := past.preserve (y := readings mt) (fun a lo _ =>
    congrArg Fin.val (publishVertexCount_other _ _ _ _ (by omega)))
  intro i
  simpa only [List.getElem_map,List.get_eq_getElem] using final ⟨i.val,by simpa only [List.length_map] using i.isLt⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedPreparedDiagonal

/-! # Inputs of the actual diagonal team view

A diagonal role takes no shared bits. Every selected singleton value is a
private choice, stored in the real ordered label-pair rectangle. The outer
machine already supplied both identical symbols and both absolute cursors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally DiagonalResidueRAM
open Padding.Banks

variable {w n d blocks b h K s : ℕ} {A : Data n d blocks b h K s}
variable {l : TeamRowPrepare.Layout} {power vertexBase stop : ℕ} {pub : Arg → Word w} {original m : Memory w}

/-- Complete diagonal calling convention and prepared destinations from the actual outer prepare return. -/
structure DiagonalReady (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout) (power : ℕ)
    (g : Fin d) (pub : Arg → Word w) (r : Bank w) (m : Memory w) : Prop where
  /-- The grouping axis and both ordered endpoint registers. -/
  entry : Entry A.axis g g r
  /-- Actual cursor at the start of the diagonal's empty selector prefix. -/
  selector : r 36 = word w (l.view (key (g,g)))
  /-- Actual cursor at the start of the diagonal's empty crossing stream. -/
  crossing : r 37 = word w (l.crossing (key (g,g)))
  /-- Current header and alphabet powers. -/
  loaded : (rowLayout A l power).Loaded n (readings pub) (readings m)
  /-- Machine-word bounds of the common setup. -/
  fit : (rowLayout A l power).Fits w n (readings pub 0)
  /-- The genuine destination words and empty source prefix for every selected singleton. -/
  prepared : (A.single g g (l.view (key (g,g))) (l.crossing (key (g,g)))).PreparedRow (source l power n) m
  /-- Protected actual singleton frame operands. -/
  fields : (pub 0).val+56 ∈ source l power n ∧ (pub 0).val+88 ∈ source l power n
  /-- Product-label range read from the native frame. -/
  labels : readings m ((pub 0).val+56) = d^(n+1)
  /-- Absolute singleton destination base read from the native frame. -/
  bank : readings m ((pub 0).val+88) = A.singleBase
  /-- Fit of both the endpoint keys and their physical address intervals. -/
  room : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase

/-- A diagonal role is prepared by the same concrete header and allocation as a strict
role. No incoming payload or table of per-row preparation certificates is necessary. -/
theorem diagonal_ready (seed : Seed A l power pub original) (space : Allocation A l power vertexBase stop w)
    (g : Fin d) (r : Bank w) (room : vertexBase ≤ stop) (same : ∀ j ∈ source l power n, m j = original j)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m)) :
    DiagonalReady A l power g pub r m := by
  have current := seed.transfer same
  have fr : (pub 0).val = l.frame := seed.frame
  let q := key (g,g)
  let D := A.single g g (l.view q) (l.crossing q)
  have left : q/l.d = g.val := by rw [seed.alphabet]; exact (key_digits (g,g)).1
  have right : q%l.d = g.val := by rw [seed.alphabet]; exact (key_digits (g,g)).2
  have ready : D.PreparedRow (source l power n) m := by
    apply D.preparedRow_of_streams
    · change Resident (source l power n) m D.crossing (if g=g then [] else _)
      simp only [ite_true]
      exact Resident.nil ..
    · intro t _ j hj
      exact space.singleDest room (D.pair t).1 (D.pair t).2 hj
  have rs : (r 36).val = l.view q := prep.selectorCursor
  have rc : (r 37).val = l.crossing q := prep.crossingCursor
  refine ⟨⟨prep.zero,prep.one,prep.axis.trans seed.axis,?_,?_⟩,
    Fin.ext (rs.trans (word_val _ _ (rs ▸ (r 36).isLt)).symm),
    Fin.ext (rc.trans (word_val _ _ (rc ▸ (r 37).isLt)).symm),current.loaded,
    seed.frame ▸ space.packets.layout,ready,⟨fr ▸ primary (by decide),fr ▸ primary (by decide)⟩,
    fr ▸ current.labels,fr ▸ current.singles,fr ▸ space.singles⟩
  · apply prep.smaller.trans
    change min (q/l.d) (q%l.d) = _
    simp only [left,right,min_self]
  · apply prep.larger.trans
    change max (q/l.d) (q%l.d) = _
    simp only [left,right,max_self]

/-- The actual native diagonal role writes exactly its owned singleton words and retains all
protected frame, declared-row, owner and routed-view words for the next iteration. -/
theorem diagonal_scatter (g : Fin d) (r : Bank w) (mac : TeamOpcode.Macros w 8)
    (ready : DiagonalReady A l power g pub r m) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    Owned.TraceRun pub mac (diagonalSide n) r m (Owned.rowChoices D.selected D.localBits) (singleStageCost D)
      (fun t mt => Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w (D.before m (singlePairTrials n d)).1 ∧
        mt = (D.before m (singlePairTrials n d)).2 ∧ ∀ j ∈ source l power n, mt j = m j) := by
  intro q D
  have run := singleStage_run pub mac (rowLayout A l power) D (source l power n) r m ready.entry
    ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation
  apply run.mono le_rfl
  rintro t mt ⟨keep,rs,rc,hm⟩
  exact ⟨keep,rs,rc,hm,fun j hj => (congrFun hm j).trans (D.before_source m ready.prepared _ j hj)⟩

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleSound

/-! # Inverting an arbitrary successful native triple-directory role

The actual private choices determine a scattered assignment with the same
routed exterior. The selector is read back from those scattered words and the
actual checker certifies its coordinate row. No passing global declaration is
required to invert a single role.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally
open BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows VPVNP.BurstRAM
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages
open scoped Classical

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

/-- Any normal return of the complete strict role, including the declaration
verifier, determines an actual physical private assignment, its memory image
and the verified declaration row for its original packet selector. -/
theorem strict_return_sound (ready : SideReady D A pub src r m) (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (capFit : declarationCap n d blocks b h s < 2^w)
    (directorySep : ∀ a ∈ src, a < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ a)
    (checkSep : ∀ a ∈ src, LocalRow.Protected n h actual (LocalRow.head (layout D A.power A.header) n b h K s) a)
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    ∃ x z, D.KeepsExterior x z ∧ SideReady (D.withWords x z) A pub src r m ∧
      StrictReturn (D.withWords x z) A src actual r m t mt ∧
      ∀ j, subtotals itemRow (crossCount b s D.select) D.axis (Sym2.mk D.pair.val.1 D.pair.val.2) j =
        rows (Sym2.mk D.pair.val.1 D.pair.val.2) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := RoutingISA.CellDispatch.seq_split run
  obtain ⟨x,z,ext,_,_,_,side⟩ := strictSide_recover D A pub mac src r m ready scatter
  let E := D.withWords x z
  have prepared : SideReady E A pub src r m := {ready with crosses := crossing_exterior D A x z ext ▸ ready.crosses}
  let L := layout D A.power A.header
  have keep (a : ℕ) (ha : a ∈ src) : mu a=m a := by
    rcases directorySep a ha with lo | hi
    · exact side.source a ha lo
    · exact side.above a ha hi
  have im := input.transfer keep
  have loaded := ready.protect.loaded ready.loaded keep
  have kept (j : Reg) (hj : Control j) (hne : j ≠ 7) : readings u j=readings r j :=
    congrArg Fin.val (side.keep j hj hne)
  have stored (p : {p : Packet n d blocks // p.1.1 D.axis = D.pair}) :
      SelectorRead.Stored (readings mu) (L.bank+packetIndex p.val*bankWidth n b h K s) (D.select p.val) := by
    simpa only [L,layout,OwnedVertex.bankAt,E,PacketRowData.withWords,ready.stride] using stored_after_strictSide prepared side p.val p.property
  have result := ((LocalRow.strictChecked_run pub mac u mu L D.axis D.pair b h K s actual claimed D.select rows
    loaded im.actualAt im.claimedAt im.table space rfl labelsFit packetFit capFit stored
    ((kept 0 (by decide) (by decide)).trans ready.entry.zero) ((kept 1 (by decide) (by decide)).trans ready.entry.one)
    ((kept 4 (by decide) (by decide)).trans ready.entry.axis) ((kept 14 (by decide) (by decide)).trans ready.entry.left)
    ((kept 15 (by decide) (by decide)).trans ready.entry.right)).sound checked)
  refine ⟨x,z,ext,prepared,?_,result.1⟩
  exact ⟨⟨result.2.cursor.trans (kept 22 (by decide) (by decide)),result.2.bound.trans (kept 23 (by decide) (by decide))⟩,
    result.2.vertex.trans side.output,fun a ha => (Fin.ext (result.2.outside a (checkSep a ha))).trans (keep a ha),
    u,mu,side,result.2⟩

/-- At every compact rank the public triple of any normal return names the
actual routed selector and owned vertex, even when private packet values vary. -/
theorem strict_sound (ready : SideReady D A pub src r m) (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (capFit : declarationCap n d blocks b h s < 2^w)
    (directorySep : ∀ a ∈ src, a < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ a)
    (checkSep : ∀ a ∈ src, LocalRow.Protected n h actual (LocalRow.head (layout D A.power A.header) n b h K s) a)
    (subtotal : actual+(n+1) ≤ A.out) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ A.out)
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map (visit D.base D.stride D.select D.demand D.supply)) := by
  obtain ⟨x,z,_,pre,ret,_⟩ := strict_return_sound D A ready actual claimed rows input space labelsFit packetFit capFit
    directorySep checkSep run
  have done := strict_stored (D.withWords x z) A pre ret subtotal scratch
  intro i
  let xs := CubeVisits.row D.axis D.pair D.high blocks
  let j : Fin (xs.map (visit D.base D.stride D.select x z)).length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
  have hit := done j
  simp only [List.getElem_map] at hit ⊢
  exact hit

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamDeclarationEntries

/-! # Constructing declaration-check evidence from the actual stage returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages RoutingISA.CellDispatch Physical Physical.Owned Cube.Tally Cube.Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The raw group program itself supplies its chronological history of ordered visits.
The initial vertex-pointer load and the outer cursor setup both preserve memory. -/
theorem ownedGroups_history {l : TeamRowPrepare.Layout} {resident : Memory w → Prop}
    (F : ScanFrame l (strictRole n b h K s) (diagonalRole n b h K s) resident pub mac)
    (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {r : Bank w} {m : Memory w} {es t mt} (initial : resident m)
    (run : Runs pub mac (ownedGroups n b h K s) r m es t mt) :
    ∃ a rows gs u mu, ReturnedRows pub mac l (strictRole n b h K s) (diagonalRole n b h K s)
      0 a m rows gs u mu := by
  obtain ⟨_,v,mv,_,_,start,tail⟩ := seq_split run
  obtain ⟨_,u,mu,_,_,scanRun,_⟩ := seq_split tail
  have room : l.frame+78 < 2^w := by have h := fit.frameFit; omega
  obtain ⟨_,_,_,same⟩ := startVertices_return frame room rfl start
  subst mv
  obtain ⟨_,a,rows,gs,_,_,hist,_,_,_⟩ := scan_decode F fit frame initial scanRun
  exact ⟨a,rows,gs,u,mu,hist⟩

/-- Inverting a strict scatter supplies the checker's addressed metadata, sorted endpoint
registers and the very selector prefixes that it subsequently validates. This argument
uses the return on its actual private tape and accepts arbitrary values of the public claim. -/
theorem strict_check_words (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    {src : Set ℕ} {r m es u mu} (ready : SideReady D A pub src r m)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (directorySep : ∀ x ∈ src, x < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x)
    (scatter : Runs pub mac (strictSide n b h K s) r m es u mu) :
    ∃ v : CheckAddresses, CheckWords blocks b h K s v pub (D.axis,rows) D.pair.val.1 D.pair.val.2 u mu ∧
      ∀ p : {p : Packet n d blocks // p.1.1 D.axis = D.pair}, SelectorRead.Stored (readings mu)
        (v.bank+packetIndex p.val*bankWidth n b h K s) (D.select p.val) := by
  obtain ⟨x,z,exterior,_,_,_,result⟩ := strictSide_recover D A pub mac src r m ready scatter
  let E := D.withWords x z
  have streams := crossing_exterior D A x z exterior
  have entry : SideReady E A pub src r m := {ready with crosses := streams ▸ ready.crosses}
  have keep (a : ℕ) (ha : a ∈ src) : mu a = m a := by
    rcases directorySep a ha with low | high
    · exact result.source a ha low
    · exact result.above a ha high
  have im := input.transfer keep
  let v : CheckAddresses := ⟨A.power,A.header,D.base,actual,claimed⟩
  have retain (j : Reg) (hj : Control j) (h7 : j ≠ 7) : readings u j = readings r j :=
    congrArg Fin.val (result.keep j hj h7)
  refine ⟨v,⟨ready.protect.loaded ready.loaded keep,im.actualAt,im.claimedAt,im.table,space,?_⟩,?_⟩
  · exact ⟨(retain _ (by decide) (by decide)).trans ready.entry.zero,
      (retain _ (by decide) (by decide)).trans ready.entry.one,(retain _ (by decide) (by decide)).trans ready.entry.axis,
      (retain _ (by decide) (by decide)).trans ready.entry.left,(retain _ (by decide) (by decide)).trans ready.entry.right⟩
  · intro p
    simpa only [v,E,PacketRowData.withWords,OwnedVertex.bankAt,ready.stride] using
      stored_after_strictSide entry result p.val p.property

/-- Inverting the scalar scatter retains the advertised diagonal row independently of the
private singleton bits. The local declaration checker thus receives the actual table. -/
theorem diagonal_check_words (v : CheckAddresses) (decl : LengthDeclaration n d) (x : Fin d)
    (D : SingleRowData n d (blocks*(h*b))) (axis : D.axis = decl.1) (left : D.left = x) (right : D.right = x)
    {src : Set ℕ} {r m es u mu} (en : Entry D.axis D.left D.right r)
    (sel : r 36 = DiagonalResidueRAM.word w D.selector) (cross : r 37 = DiagonalResidueRAM.word w D.crossing)
    (loaded : (v.layout d blocks b h).Loaded n (readings pub) (readings m))
    (protection : Protected (v.layout d blocks b h) n (pub 0).val src)
    (space : LocalRow.Space (v.layout d blocks b h) w n b h K s (readings pub 0) v.actual v.claimed)
    (input : CheckImage (v.layout d blocks b h) src n v.actual v.claimed decl.2 m)
    (prepared : D.PreparedRow src m) (fZ : (pub 0).val+56 ∈ src) (fB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n d (blocks*(h*b)) (pub 0).val D.bank)
    (scatter : Runs pub mac (diagonalSide n) r m es u mu) : CheckWords blocks b h K s v pub decl x x u mu := by
  let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
  obtain ⟨_,_,kept,_,_,out⟩ := singleStage_recover pub mac (v.layout d blocks b h) D src r m en sel cross
    loaded space.frameFit prepared fZ fB zAt bankAt room.frameFit room.keys room.allocation scatter
  have eprep : E.PreparedRow src m := D.prepared_withTape _ m prepared
  have keep (j : ℕ) (hj : j ∈ src) : mu j = m j := (congrFun out j).trans (E.before_source m eprep _ j hj)
  have im := input.transfer keep
  refine ⟨protection.loaded loaded keep,im.actualAt,im.claimedAt,im.table,space,?_⟩
  simpa only [axis,left,right] using en.keep kept

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRawDeclaration

/-! # Recovering one global selector tuple from real canonical-owner returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch Physical Physical.Owned Tally Scatter TeamRowPrepare VPVNP.BurstRAM

variable {Team : Type*} {w n d blocks b h K s : ℕ}

/-- On a strict row its public selector word identifies every physical selector at that row.
Assignments on other rows do not enter this equality. -/
theorem equal_selectors_at {i : Fin (n+1)} {sym : Symbols d} {u v : Packet n d blocks → Selector n K h}
    (eqn : commonSelectors u i sym = commonSelectors v i sym) (p : Packet n d blocks) (row : p.1.1 i = sym) :
    u p = v p := by
  have decoded := (commonSelectors_decode u i sym).symm.trans ((congrArg
    (decodeSelectors n K h (packetVisits blocks i sym).length) eqn).trans (commonSelectors_decode v i sym))
  exact List.map_inj_left.mp (Option.some.inj decoded) p ((mem_packetVisits ..).mpr row)

/-- Raw-prefix evidence on actual scatter returns. Each canonical owner supplies its own
selector witnesses and the corresponding physically stored words; no global tuple is given. -/
structure RawScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (decl : LengthDeclaration n d) (raw : Symbols d → List Bool)
    (blocks b h K s : ℕ) extends DispatchScans owner pub mac n b h K s where
  /-- The actual lower-owner strict scatter observed the received selector prefix and left
  its decoded fields in the final packet bank. -/
  strict : ∀ (p : Symbols d) {r m gs u mu},
    resident (owner p.val.1) (finProdFinEquiv p.val).val (r 7) m →
    ReadyRow (scanLayout (owner p.val.1)) (readings m) (finProdFinEquiv p.val).val (.ofWords r m) →
    Runs (pub (owner p.val.1)) (mac (owner p.val.1)) (OwnedStages.strictSide n b h K s) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner p.val.1)) decl p.val.1 p.val.2 u mu ∧
      ∃ localSelect : Packet n d blocks → Selector n K h, raw p = commonSelectors localSelect decl.1 p ∧
        ∀ z : {z : Packet n d blocks // z.1.1 decl.1 = p}, SelectorRead.Stored (readings mu)
          (v.bank+packetIndex z.val*bankWidth n b h K s) (localSelect z.val)
  /-- Repeated-symbol scatters restore the corresponding native checker inputs. -/
  diagonal : ∀ (x : Fin d) {r m gs u mu}, resident (owner x) (finProdFinEquiv (x,x)).val (r 7) m →
    ReadyRow (scanLayout (owner x)) (readings m) (finProdFinEquiv (x,x)).val (.ofWords r m) →
    Runs (pub (owner x)) (mac (owner x)) (OwnedStages.diagonalSide n) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner x)) decl x x u mu

variable {owner : Fin d → Team} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
    {decl : LengthDeclaration n d} {raw : Symbols d → List Bool}

/-- The square scan actually entered the lower owner's strict role for every increasing
symbol pair. Inverting the role sequence extracts the scatter's real chronological prefix. -/
theorem DispatchScans.strict_visit (scans : DispatchScans owner pub mac n b h K s) (p : Symbols d) :
    let team := owner p.val.1
    let q := (finProdFinEquiv p.val).val
    ∃ r m es u mu, scans.resident team q (r 7) m ∧ ReadyRow (scans.scanLayout team) (readings m) q (.ofWords r m) ∧
      Runs (pub team) (mac team) (OwnedStages.strictSide n b h K s) r m es u mu := by
  intro team q
  obtain ⟨r,m,_,_,_,_,start,returned⟩ := scans.history team
  have inRange : q < (scans.scanLayout team).d*(scans.scanLayout team).d := by
    rw [scans.dimension]; exact (finProdFinEquiv p.val).isLt
  obtain ⟨v,mv,_,y,my,reachable,ready,visit⟩ := returned.visit_at (scans.resident team) start
    (fun range hm h v => scans.advance team range hm h v) q (Nat.zero_le _) inRange
  have left : q/(scans.scanLayout team).d = p.val.1.val := by
    rw [scans.dimension]; exact congrArg (fun a : Fin d × Fin d => a.1.val) (finProdFinEquiv.symm_apply_apply p.val)
  have right : q%(scans.scanLayout team).d = p.val.2.val := by
    rw [scans.dimension]; exact congrArg (fun a : Fin d × Fin d => a.2.val) (finProdFinEquiv.symm_apply_apply p.val)
  have owns := scans.owns p.val.1 p.val.2 mv reachable
  cases visit with
  | skip miss => exact (miss (left ▸ owns)).elim
  | onDiagonal _ same => exact ((ne_of_lt p.property) (Fin.ext (left.symm.trans (same.trans right)))).elim
  | offDiagonal _ _ run =>
    obtain ⟨es,u,mu,_,_,scatter,_⟩ := seq_split run
    exact ⟨v,mv,es,u,mu,reachable,ready,scatter⟩

/-- Native lower-owner returns give one unique global selector function. Its row prefixes
agree with the delivered words, and its values inhabit all the reached physical checker
banks, including after both singleton orientations and the vertex-directory stage. -/
theorem RawScans.recover (scans : RawScans owner pub mac decl raw blocks b h K s) :
    ∃! u : Packet n d blocks → Selector n K h,
      (∀ p : Symbols d, raw p = commonSelectors u decl.1 p) ∧ Nonempty (CheckedScans owner pub mac decl u b s) := by
  have valid (p : Symbols d) : (decodeSelectors n K h (packetVisits blocks decl.1 p).length (raw p)).isSome := by
    obtain ⟨_,_,_,_,_,resident,ready,run⟩ := scans.toDispatchScans.strict_visit p
    obtain ⟨_,_,localSelect,he,_⟩ := scans.strict p resident ready run
    rw [he,commonSelectors_decode]
    rfl
  obtain ⟨u,words,unique⟩ := (validPrefixes_iff_existsUnique decl.1 raw).mp valid
  refine ⟨u,⟨words,⟨{ toDispatchScans := scans.toDispatchScans, strict := ?_, diagonal := scans.diagonal }⟩⟩,
    fun v hv => unique v hv.1⟩
  intro p r m gs y my resident ready run
  obtain ⟨v,data,localSelect,he,stored⟩ := scans.strict p resident ready run
  exact ⟨v,data,fun z => equal_selectors_at (he.symm.trans (words p)) z.val z.property ▸ stored z⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamScheduledMinimum

/-! # The minimum check on columns materialized by the signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA Cube.Physical VPVNP.BurstRAM

/-- Exact columns in the actual output of the declaration parser. Every summand is the
word at the matching dense-array offset, including padding zeros. -/
theorem columns_of_decoded (dyn : HeaderDecode.Layout) (l : CubeLengths.Layout) (initial : ℕ → ℕ)
    (dense : l.claimed = dyn.dense) (target : l.totals = dyn.totals) (dim : l.coordinates = dyn.a)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense) :
    CubeLengths.ColumnsAgree l (dyn.finalImage initial) (dyn.d*dyn.d) := by
  intro j hj
  have hj' : j < dyn.a := dim ▸ hj
  rw [target,dyn.finalTotal initial hj']
  unfold CubeLengths.columnPrefix
  rw [dim,dense]
  apply Finset.sum_congr rfl
  intro k hk
  apply (dyn.finalEntry initial ?_ separate).symm
  calc k*dyn.a+j < (k+1)*dyn.a := by rw [Nat.add_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right _ (Finset.mem_range.mp hk)

/-- Every schedule return of the header decoder and the following minimum check forces
all total words and the first minimum. The native decoder writes these sums itself. -/
theorem scheduledMinimum_return {w n d : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (dyn : HeaderDecode.Layout) {r : Bank w} {m : Memory w}
    {es u mu fs t mt} (decode : Runs pub mac HeaderDecode.program r m es u mu)
    (minimum : Runs pub mac CubeLengths.minimum u mu fs t mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings pub) (readings m))
    (primary : readings pub 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = d) (axes : dyn.a = n+1) :
    let l := CubeLengths.layout (readings pub) (readings mu)
    CubeLengths.Fits w (readings pub) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      decl.1 = firstMinimum (fun j => ∑ row, decl.2 row j) ∧
        ∀ j : Fin (n+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  intro l fit dense target dim index table
  have img : readings mu = dyn.finalImage (readings m) := ((HeaderDecode.program_run dyn r m fits atFrame
    primary header totalsRoom separate sumRoom).sound decode).2
  have columns : CubeLengths.ColumnsAgree l (readings mu) (d*d) := by
    rw [img,← radix]
    exact columns_of_decoded dyn l (readings m) dense target dim separate
  have least := ((CubeLengths.minimum_run (mac := mac) u mu fit).sound minimum).1
  exact ((CubeLengths.public_iff table (dim.trans axes) index).mp ⟨columns,least⟩).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
