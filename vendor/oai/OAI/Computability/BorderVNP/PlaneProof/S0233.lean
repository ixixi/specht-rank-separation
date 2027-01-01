module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0225
public import OAI.Computability.BorderVNP.PlaneProof.S0149
public import OAI.Computability.BorderVNP.PlaneProof.S0224

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorLink

/-! # Relocating chronological field traces within the assembled evaluator

A normal return carries a fixed marked event history in every table containing
its actual instruction rows. The continuation may be the next stage or a loop test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM

variable {w p : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The private identifiers occurring in a structured source fragment. -/
def uses (j : Macro) : Code → Bool
  | .call i .. => decide (i=j)
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => uses j a || uses j b
  | .whileLt _ _ a => uses j a
  | _ => false

/-- One chronological list of marked events read by every linked occurrence of the
fragment, and its actual private opcodes occur in the fragment's finite code. -/
structure Spelling (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (c : Code) (s : Bank w)
    (es : List (TeamRAM.Event w)) (xs : List (Mark 8 w)) : Prop where
  linked : ∀ (main : Code) (lab : ℕ → Fin (main.slots+1)) start finish, Contains main.row lab start finish c →
    trace main.program pub mac ⟨lab start,s⟩ es = xs
  ids : ∀ j e, (some j,e) ∈ xs → uses j c = true

/-- Actual native endpoint of a fragment in a containing structured table. -/
theorem linkedPrefix {c s mem es z mz} (run : Runs pub mac c s mem es z mz) {main : Code}
    {lab : ℕ → Fin (main.slots+1)} {start finish} (h : Contains main.row lab start finish c) :
    NativePrefix (main.program.fetch pub mac) ⟨lab start,s⟩ mem es ⟨lab finish,z⟩ mz := by
  simpa only [show fetch main.row pub mac = main.program.fetch pub mac from funext (fetch_row main pub mac)] using run.nativePrefix main.row lab h

/-- Both actual code intervals of a sequence. -/
theorem seq_intervals {main a b : Code} {lab : ℕ → Fin (main.slots+1)} {start finish}
    (h : Contains main.row lab start finish (.seq a b)) :
    Contains main.row lab start (start+a.slots) a ∧ Contains main.row lab (start+a.slots) finish b := by
  constructor <;> intro i hi hj
  · rw [h i hi (by simp only [Code.slots]; omega)]; simp [Code.emit,hj]
  · rw [h i (by omega) (by simp only [Code.slots]; omega)]; simp [Code.emit,not_lt.mpr hi]

private theorem tag_native (P : TeamOpcode.Program p 64 32 8) (pub : Arg → Word w) (pc : Fin p) (bank : Bank w)
    (h : P.tag pc = .native) : privateID (TeamOpcode.prepare P pub ⟨pc,bank⟩).1 = none := by
  simp only [TeamOpcode.prepare,h]
  split <;> rfl

private def atomID : Code → Option Macro
  | .call j .. => some j
  | _ => none

private theorem atomSpelling {c s mem action next sg bs} (hc : c.isAtom=true)
    (ha : (c.atom pub mac s).action = some action)
    (step : (c.atom pub mac s).advance bs (previous mem action) = some (next,sg)) :
    let e : TeamRAM.Event w := ⟨action,previous mem action,bs,sg⟩
    Spelling pub mac c s [e] [(atomID c,e)] := by
  intro e
  constructor
  · intro main lab start finish H
    have op := (fetch_entry H pub mac s).trans (fetch_atom lab start start finish c hc pub mac s)
    rw [fetch_row] at op
    have idEq : privateID (TeamOpcode.prepare main.program pub ⟨lab start,s⟩).1 = atomID c := by
      have tag : main.program.tag (lab start) = (c.emit lab start start finish).2 :=
        congrArg Prod.snd (H start le_rfl (Nat.lt_add_of_pos_right c.slots_pos))
      cases c <;> try contradiction
      all_goals simp only [Code.emit] at tag
      all_goals first
        | exact tag_native main.program pub (lab start) s tag
        | (simp only [TeamOpcode.prepare,tag,privateID,atomID])
    simp only [trace,e,op,resume_advance,step,Option.map_some,idEq]
  · intro j z hz
    have eq := congrArg Prod.fst (List.mem_singleton.mp hz)
    change some j = atomID c at eq
    cases c <;> try contradiction
    simp [atomID] at eq
    simp [uses,eq]

private inductive Fork where
  | eq (x y : Reg)
  | lt (x y : Reg)
  | guess (bit : Bool)

private def Fork.code : Fork → Code → Code → Code
  | .eq x y => .ifEq x y
  | .lt x y => .ifLt x y
  | .guess _ => .choose

private def Fork.bit (s : Bank w) : Fork → Bool
  | .eq x y => decide (s x = s y)
  | .lt x y => decide (s x < s y)
  | .guess b => b

private def Fork.event : Fork → TeamRAM.Event w
  | .eq .. | .lt .. => tick w
  | .guess b => choiceTick w b

private theorem forkSpelling (f : Fork) (a b : Code) {s es xs}
    (child : Spelling pub mac (if f.bit s then a else b) s es xs) :
    Spelling pub mac (f.code a b) s (f.event::es) ((none,f.event)::xs) := by
  constructor
  · intro main lab start finish H
    let dest := if f.bit s then start+1 else start+1+a.slots
    have part : Contains main.row lab dest finish (if f.bit s then a else b) := by
      dsimp only [dest]
      split
      · apply H.forkLeft (b := b) (by cases f <;> rfl)
        intro i hlo hhi; cases f <;> simp only [Fork.code,Code.emit,ite_eq_right (Nat.ne_of_gt hlo),ite_eq_left hhi]
      · apply H.forkRight (a := a) (by cases f <;> rfl)
        intro i hlo hhi; cases f <;> simp only [Fork.code,Code.emit,ite_eq_right (Nat.ne_of_gt hlo),ite_eq_right (not_lt.mpr hhi)]
    have op := fetch_entry H pub mac s
    rw [fetch_row] at op
    have idEq : privateID (TeamOpcode.prepare main.program pub ⟨lab start,s⟩).1 = none := by
      apply tag_native
      have tag := congrArg Prod.snd (H start le_rfl (Nat.lt_add_of_pos_right (f.code a b).slots_pos))
      cases f <;> simpa only [Fork.code,Code.program,Code.emit,ite_true] using tag
    have step : (main.program.fetch pub mac ⟨lab start,s⟩).advance (f.event (w := w)).choices f.event.old =
        some (⟨lab dest,s⟩,.plus) := by
      rw [op]
      cases f <;> simp only [Fork.code,Fork.event,Code.emit,ite_true,fetch_jumpEq,fetch_jumpLt,fetch_choose,Instr.advance,tick,choiceTick,dest,Fork.bit,decide_eq_true_eq]
      all_goals split <;> simp_all
    simp only [trace,step,idEq,child.linked main lab dest finish part]
  · intro j e he
    rcases List.mem_cons.mp he with he | he
    · cases he
    · have idOk := child.ids j e he
      cases f <;> simp only [Fork.code,uses] <;> split at idOk <;> simp [idOk]

private theorem loopChild {main a : Code} {x y : Reg} {lab : ℕ → Fin (main.slots+1)} {start finish}
    (h : Contains main.row lab start finish (.whileLt x y a)) : Contains main.row lab (start+1) start a := by
  intro i hlo hhi
  rw [h i (by omega) (by simp only [Code.slots]; omega)]
  simp only [Code.emit,ite_eq_right (by omega : i≠start)]

private theorem loopHead {main a : Code} {x y : Reg} {lab : ℕ → Fin (main.slots+1)} {start finish}
    (h : Contains main.row lab start finish (.whileLt x y a)) (s : Bank w) (rest : List (TeamRAM.Event w)) :
    trace main.program pub mac ⟨lab start,s⟩ (tick w :: rest) =
      (none,tick w)::trace main.program pub mac ⟨if s x<s y then lab (start+1) else lab finish,s⟩ rest := by
  have op := fetch_entry h pub mac s
  rw [fetch_row] at op
  have tag : main.program.tag (lab start) = .native := by
    have hi := congrArg Prod.snd (h start le_rfl (Nat.lt_add_of_pos_right (Code.whileLt x y a).slots_pos))
    simpa only [Code.program,Code.emit,ite_true] using hi
  simp only [trace,tick,op,Code.emit,ite_true,fetch_jumpLt,Instr.advance,tag_native main.program pub (lab start) s tag]

/-- All actual instruction fetches in any linked occurrence of the run have
the same chronological words, branch scripts and routine identifiers. -/
theorem spelling {c s mem es z mz} (h : Runs pub mac c s mem es z mz) :
    ∃ xs, Spelling pub mac c s es xs := by
  induction h with
  | atom hc ha step => exact ⟨_,atomSpelling hc ha step⟩
  | seq first second ih1 ih2 =>
    obtain ⟨xs,hx⟩ := ih1
    obtain ⟨ys,hy⟩ := ih2
    refine ⟨xs++ys,⟨?_,?_⟩⟩
    · intro main lab start finish H
      obtain ⟨left,right⟩ := seq_intervals H
      rw [trace_append (linkedPrefix first left),hx.linked _ _ _ _ left,hy.linked _ _ _ _ right]
    · intro j e he
      exact (List.mem_append.mp he).elim (fun h => by simp [uses,hx.ids _ _ h]) (fun h => by simp [uses,hy.ids _ _ h])
  | @ifEq x y a b s _ _ _ _ _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨_,forkSpelling (.eq x y) a b (by simpa only [Fork.bit,decide_eq_true_eq] using hx)⟩
  | @ifLt x y a b s _ _ _ _ _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨_,forkSpelling (.lt x y) a b (by simpa only [Fork.bit,decide_eq_true_eq] using hx)⟩
  | @choose a b s _ _ _ _ bit _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨_,forkSpelling (.guess bit) a b hx⟩
  | whileDone guard =>
    exact ⟨[(none,tick w)],⟨fun _ _ _ _ H => by rw [loopHead H]; rfl,fun _ _ h => by simp at h⟩⟩
  | whileStep guard first tail ih1 ih2 =>
    obtain ⟨xs,hx⟩ := ih1
    obtain ⟨ys,hy⟩ := ih2
    refine ⟨(none,tick w)::(xs++ys),⟨?_,?_⟩⟩
    · intro main lab start finish H
      have body := loopChild H
      rw [loopHead H,ite_eq_left guard,trace_append (linkedPrefix first body),hx.linked _ _ _ _ body,hy.linked _ _ _ _ H]
    · intro j e he
      rcases List.mem_cons.mp he with h | h
      · cases h
      · exact (List.mem_append.mp h).elim (hx.ids _ _) (hy.ids _ _)

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACellBankPhysical

/-! # The two-word receiving-cell directory realizes the physical team assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM BorderVNP.Cube
open BorderVNP.Cube.GroupWeights

variable {l : Layout} {g : GroupWeights.Layout} {teams : TeamNative.Layout}
variable {old after : ℕ → ℕ} {n blocks b K h : ℕ} {D : Physical.LengthDeclaration n g.groups}
variable {label : Fin g.cells → Cube.Label (n+1) g.groups}
variable {A : Type*} [Fintype A] {recv : A → Fin g.cells} {width : A → ℕ}

/-- The bank installer consumes the actual label and owner arrays. The
three output banks of the preceding team schedule lie after the label array. -/
structure ScheduleLayout (l : Layout) (g : GroupWeights.Layout) (teams : TeamNative.Layout) : Prop where
  /-- Both passes enumerate exactly the same cells. -/
  cells : l.cells=g.cells
  /-- Both use the same coordinate alphabet. -/
  groups : l.groups=g.groups
  /-- The label word addresses agree. -/
  labels : l.labels=g.labels
  /-- The chosen positional factor agrees. -/
  place : l.place=g.place
  /-- The group-owner address is the schedule's actual output. -/
  owners : l.owners=teams.owners
  /-- All computed group weights follow the immutable labels. -/
  weightSep : g.labels+g.cells ≤ g.weights
  /-- The team totals follow the immutable labels. -/
  totalSep : g.labels+g.cells ≤ teams.totals
  /-- The emitted owners follow the immutable labels. -/
  ownerSep : g.labels+g.cells ≤ teams.owners

/-- The owner lookup in the new directory is the greedy owner of the actual
chosen digit of this cell's geometric label. -/
theorem ScheduleLayout.cell_owner (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old after) (image : PhysicalImage g old blocks b K h D label recv width)
    (c : Fin g.cells) :
    l.owner after c.val = (TeamNative.owner teams.r (g.weight old) (label c D.1).val).val := by
  have preserve : after (g.labels+c.val) = old (g.labels+c.val) := by
    apply res.other
    · intro t _; have := layout.weightSep; have := c.isLt; omega
    · intro t; have := layout.totalSep; have := c.isLt; omega
    · intro t _; have := layout.ownerSep; have := c.isLt; omega
  have digit : l.group after c.val = (label c D.1).val := by
    rw [Layout.group,layout.labels,layout.groups,layout.place,preserve]
    exact image.symbol_eq c
  rw [Layout.owner,layout.owners,digit]
  exact res.owners _ (label c D.1).isLt

/-- In rational units this is the first least-loaded team after all symbols
preceding the cell's chosen symbol have been assigned. -/
theorem ScheduleLayout.rational_owner (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old after) (image : PhysicalImage g old blocks b K h D label recv width)
    (c : Fin g.cells) :
    let t := label c D.1
    let prior := (List.finRange t.val).map (fun j ↦ jointCost blocks b K h D label recv width
      ⟨j.val, j.isLt.trans t.isLt⟩)
    l.owner after c.val = (firstMinimum (assignGroups prior (fun _ : Fin (teams.r+1) ↦ 0))).val := by
  intro t prior
  have he : ((List.range t.val).map (fun j ↦ TeamNative.unscale (g.weight old j))) = prior := by
    apply List.ext_getElem (by simp [prior])
    intro j hj hj'
    have hjt : j<t.val := by simpa using hj
    have h : TeamNative.unscale (g.weight old j) = jointCost blocks b K h D label recv width
        ⟨j,hjt.trans t.isLt⟩ := by
      rw [← res.weights j (hjt.trans t.isLt)]
      exact res.weight_physical image ⟨j,hjt.trans t.isLt⟩
    simpa only [prior,List.getElem_map,List.getElem_range,List.getElem_finRange,Fin.val_cast] using h
  rw [layout.cell_owner res image c, TeamNative.owner,← he,← TeamNative.loads_unscale,
    TeamNative.firstMinimum_unscale]

/-- The actual register-machine loop publishes the correct first-minimum
owner and the true absolute input-bank address for every cell. -/
theorem install_physical {W : ℕ} (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
    (s : Bank W) (m : Memory W) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits W) (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old (readings m)) (image : PhysicalImage g old blocks b K h D label recv width) :
    BoundedRun pub mac install s m (setup.slots+l.cells*15+1) (fun z ↦
      z.mem=l.written (readings m) l.cells ∧ ∀ c : Fin g.cells,
        z.mem (l.dest+2*c.val)=(TeamNative.owner teams.r (g.weight old) (label c D.1).val).val ∧
        z.mem (l.dest+2*c.val+1)=l.bank c.val) := by
  apply (install_run pub mac l s m frame fields fit).mono le_rfl
  intro z hz
  refine ⟨hz,?_⟩
  intro c
  rw [hz]
  have r := l.written_at (readings m) (i:=l.cells) (c:=c.val) (by rw [layout.cells]; exact c.isLt)
  exact ⟨r.1.trans (layout.cell_owner res image c),r.2⟩

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRowVisitAt

/-! # Locating an actual ordered-pair visit in a returned team traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA VPVNP.BurstRAM TeamRowPrepare

/-- At each ordinal in the remaining interval there is an actual visit, with its
prepared control bank and input memory. A memory property propagated by the genuine
visits still holds at the chosen ordinal. -/
theorem ReturnedRows.visit_at {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {l : Layout} {strict diagonal : Code} {k r m rows es t mt}
    (returned : ReturnedRows pub mac l strict diagonal k r m rows es t mt)
    (resident : ℕ → Word w → Memory w → Prop) (start : resident k (r 7) m)
    (step : ∀ {q a ma gs u mu}, q < l.d*l.d → resident q (a 7) ma → ReadyRow l (readings ma) q (.ofWords a ma) →
      Visit pub mac l strict diagonal q a ma gs u mu → resident (q+1) (u 7) mu)
    (j : ℕ) (lo : k ≤ j) (hi : j < l.d*l.d) :
    ∃ a ma gs u mu, resident j (a 7) ma ∧ ReadyRow l (readings ma) j (.ofWords a ma) ∧
      Visit pub mac l strict diagonal j a ma gs u mu := by
  induction returned with
  | done => omega
  | @row q _ _ _ _ a _ b _ _ _ _ _ _ inRange prep ready visit bump _ ih =>
    have prep7 := prep.keepsReg prepare_keeps
    have bumped := bump.keepsReg (k := 7) (by decide)
    by_cases atHead : j = q
    · subst j
      exact ⟨a,_,_,b,_,prep7 ▸ start,ready,visit⟩
    · exact ih (bumped ▸ step inRange (prep7 ▸ start) ready visit) (by omega)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
