module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0400
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0400B
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part01
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0401
public import OAI.Computability.BorderVNP.PlaneProof.S0260

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkWrapped

/-! # Width readback on the wrapped physical epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}

/-- The assigned physical boundary pins, including the two per-site widths. -/
noncomputable abbrev OuterWidthPins (S : SiteSchedule e) (start : ℕ) (shape : ℕ → Shape) (w t : ℕ) :=
  WithWidths (Pins S start shape w t) (shape t).sites w

/-- The assigned physical pins of one source stage, including the two per-site widths. -/
noncomputable abbrev InnerWidthPins (S : SiteSchedule e) (start t : ℕ) (V E : ℕ → ℕ) (w j : ℕ) :=
  WithWidths (S.source.StatePins S.last (S.high (offset S start t)) V E w j) (V j) w

local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "next" => WithWidths (outer (t+1)) (Shape.sites (shape (t+1))) w
local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "stages" => (fun j => WithWidths (stagePins j) (V j) w)
local notation "counts" => Count S start t (fun _ => w)
local notation "admitted" => Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget)

/-- Full geometric words, live work and extent, and zeros in all vacant width slots of the
actual physical boundary state. -/
structure WidthReads (a : State S start P bits shape outer t) (programs : Site.Programs a.pack.layout)
    (z : child → Bool) : Prop where
  geometry : z ∘ Sum.inl = a.words
  covers : ∀ b, WorkWords.Covers a.rows.site
    (fun v => if b then (programs v).program.size else (programs v).program.work) (assignedColumn b) z

namespace Compilation

variable (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (preFrame : Frame (Fin (fan S) × OuterWidthPins S start shape w t) (Fin (fan S) × InnerWidthPins S start t V E w 0))
    (step : Steps S.fanIn S.rounds (InnerWidthPins S start t V E w) (Count S start t (fun _ => w)))

/-- One augmented physical step, wrapping its actual width subdivision, shared inner nodes,
and geometric return with the two retained root width columns. -/
noncomputable def widthStep : Frame ((Fin (fan S) × child) ⊕ Slot S.fanIn counts S.rounds) (Result next) :=
  wrappedEpoch (W := stages) (G := counts) preFrame step A.widthPost

/-- Exactly the subdivision gates, the inner history gates, and the original terminal placement. -/
theorem widthStep_size : (A.widthStep preFrame step).size = preFrame.size + (flatEpoch step).size + A.post.size :=
  (wrappedEpoch_size preFrame step A.widthPost).trans (congrArg (_+·) A.widthPost_size)

variable (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t) (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) (x : Fin (fan S) × OuterWidthPins S start shape w t → Bool)

/-- The augmented root assignment reached by the real histogram in this wrapped step. -/
noncomputable def widthRoot : stages S.rounds → Bool := fun j => (flatEpoch (k := S.fanIn) (b := S.rounds) (W := stages) (G := counts) step).eval (Sum.elim (preFrame.eval x)
    ((A.epoch.run c).word A.epoch.room q)) (.inl j)

/-- The last inner traversal has read the whole assigned root and its true replayed programs. -/
structure RootWidthReads (y : stages S.rounds → Bool) : Prop where
  geometry : y ∘ Sum.inl = ((A.returned c).run.root q).val.words
  covers : ∀ b, WorkWords.Covers (((A.returned c).run.root q).val.names.sites)
    (fun v => let p := (A.rootPrivate rows c old number q v).program
              if b then p.size else p.work) (assignedColumn b) y

/-- The wrapped circuit on the canonical count words returns the complete boundary assignment
and both width columns on this actual physical successor. -/
theorem widthStep_read (childRead : ∀ i, WidthReads (c i).val (old i) (fun j => x (i,j)))
    (rootRead : A.RootWidthReads rows number c old q (A.widthRoot preFrame step c q x)) :
    WidthReads (A.epoch.term c q).val (A.epoch.privatePrograms rows c old number q)
      (fun j => (A.widthStep preFrame step).eval (Sum.elim x ((A.epoch.run c).word A.epoch.room q)) (.inl j)) := by
  let y := A.widthRoot preFrame step c q x
  rw [widthStep,wrappedEpoch_state]
  constructor
  · funext j
    have oldWords : (fun a : Fin (fan S) × outer t => x (a.1,.inl a.2)) = childWords c :=
      funext fun a => congrFun (childRead a.1).geometry a.2
    change A.widthPost.eval (Sum.elim x y) (.inl j) = A.post.eval
      (Sum.elim (childWords c) ((A.returned c).run.root q).val.words) j
    rw [A.widthPost_geo,oldWords,rootRead.geometry]
  · exact fun b => A.widthPost_covers rows c old number q x y b (rootRead.covers b)

end Compilation
end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCompleteBoundary

/-! # The actual crossing widths of every returned compiled boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

namespace EnrichedOuter.Boundary

variable {t : ℕ} {shape : ℕ → Shape} {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T}
    {budget V E cap : ℕ → ℕ} {w : ℕ} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (C : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)

/-- The node's input subdivision, each installed motion, and the selected terminal rounding
turn complete incoming routes into an exact outgoing charge mask on this particular histogram. -/
theorem Compilation.exactCrossings (hc : ∀ i, (c i).val.route.CoversCrossings)
    (q : (C.epoch.choice c).Index) : ((C.epoch.choice c).term q).val.route.ExactCrossings := by
  let run := C.epoch.run c
  have leaf (i : Fin (fan S)) : (run.flat i).val.placed.CoversCrossings := by
    let initial := run.initialSites i
    have pre : (routes deep ht c i).CoversCrossings :=
      SiteRoutes.CoversCrossings.reindex _ (hc i) _
    have charge : initial.routes.CoversCrossings :=
      SiteRoutes.CoversCrossings.of_heq (p := (c i).val.pack) (p' := initial.pack) (routes deep ht c i)
        initial.routes (S.start_level _) (run.originalPack i) (run.originalRoutes i) pre
    rw [show (run.flat i).val.placed = initial.routes.initialPlacedPack S.radius_pos from initial.realizes]
    exact initial.routes.initialPlaced_coversCrossings S.radius_pos charge
  have terminal := C.program.terminal_coversCrossings run.flat leaf q
  have mask : (run.output.out q).routes.flatten.ExactCrossings :=
    fun a => run.active_iff_crossing q terminal a
  let s := (run.output.out q).routes.flatten
  have transport {a z : ℕ} {p : Pack D (Port (fan S) P (t+1)) (width bits (fan S) (t+1)) K}
      (eqn : a = z) (r : SiteRoutes p (Cube D) a S.budget) (mask : r.ExactCrossings) :
      (reindexRoutes eqn r).ExactCrossings := by subst z; exact mask
  exact transport (levels S deep ht).2.1 s mask

end EnrichedOuter.Boundary

namespace SelectedSchedule

open EnrichedOuter

variable {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w : ℕ}
    (C : Compiled bits deep budget cap w)
    (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0)

/-- Every attained boundary of the selected named processor marks exactly its genuine
crossing cables when the original seed uses its physical nonlocal mask. -/
theorem Compiled.history_exactCrossings (seed : bottom.val.route.ExactCrossings) (j : ℕ)
    (q : (packHistory bottom C.machine.epoch j).Index) :
    ((packHistory bottom C.machine.epoch j).term q).val.route.ExactCrossings := by
  refine history_induction bottom C.machine.epoch (fun _ z => z.val.route.ExactCrossings) seed ?_ j q
  intro t c hc
  by_cases ht : t<T
  · rw [show C.machine.epoch t c = (C.atLevel t ht).epoch.choice c from dite_eq_left ht]
    exact (C.atLevel t ht).exactCrossings c (fun i a => (hc i a).2)
  · let empty : ProfileSum (Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
        (shape := boundaryShape S start) (w := w) budget) (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show C.machine.epoch t c = empty from dite_eq_right ht]
    exact fun a => Empty.elim a

/-- The measured nonlocal width in the decay theorem counts every crossing of the actual
flattened terminal layout, exactly once per cable and with its full stored width. -/
theorem Compiled.history_intercellWidth (seed : bottom.val.route.ExactCrossings) (j : ℕ)
    (q : (packHistory bottom C.machine.epoch j).Index) :
    let z := ((packHistory bottom C.machine.epoch j).term q).val
    (Diagonal.ExternalSew.intercellWidth (flattenPack j z.pack).layout
      (fun v => reduceMove (depth S start j) (z.route.origin v)) : ℝ) = z.route.nonlocalWidth :=
  ((packHistory bottom C.machine.epoch j).term q).val.route.intercellWidth_eq (C.history_exactCrossings bottom seed j q)

end SelectedSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNamedBoxReplay

/-! # The complete factor roster on a selected named inner history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Epoch Epoch.Round Cover
open Packing Packing.Inherited Packing.Inherited.BoxRoster CellSparse Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
    {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type u}
    {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, src.Node last high V E w k i}
    (r : src.NamedRun last high V E w cap keep hk nodes)
local notation3 "States" => NamedState.Admissible (src.NamedGood last high V E w cap keep)
variable (rows : r.program.SiteRows) (number : e.Entry → ℕ)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val)
    (rosterSeeds src last high i))
variable (base : Fin (V 0) → List (List Factor))

/-- Every attained original histogram has the same public slot array, with
the actual original factors in the repeated input rows and all holes preserved. -/
theorem replayPrivatePrograms_roster (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → States 0)
    (initial : ∀ z, Site.Programs (flat z).val.placed.pack.layout)
    (leaf : ∀ z, Realizes (flat z).val.names.sites (fun v => (initial z v).program.boxes) base)
    (q : (r.program.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    let state := RowTrace.state r.program.system n hn (leavesEquiv k _ n flat) q
    let input := nestedPrivatePrograms (fun a : States 0 => a.val.placed.pack) n flat initial
    Realizes state.val.names.sites
      (fun v => (r.program.replayPrivatePrograms r.saveNames rows number n hn (leavesEquiv k _ n flat) input q v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base n) := by
  intro state input
  let valid := fun (n : ℕ) (x : States n) (pr : Site.Programs x.val.placed.pack.layout) =>
    Realizes x.val.names.sites (fun v => (pr v).program.boxes) (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base n)
  have start : Program.LeavesWithin (view := fun _ (a : States _) => a.val.placed) valid n (leavesEquiv k _ n flat) input :=
    Program.nestedLeaves_within (fun _ (a : States _) => a.val.placed) valid n flat initial leaf
  exact r.program.replayPrivatePrograms_invariant r.saveNames rows number valid
    (fun i c q old h => r.savePrivatePrograms_roster rows number rect base i c q old h) n hn _ input start q

/-- The actual terminal flatten keeps every prescribed public row at its native
site index, including unused slots and original private table references. -/
theorem flatPrivatePrograms_roster (flat : Fin (k^b) → States 0) (initial : ∀ z, Site.Programs (flat z).val.placed.pack.layout)
    (leaf : ∀ z, Realizes (flat z).val.names.sites (fun v => (initial z v).program.boxes) base)
    (q : r.program.Hist flat) :
    let state := RowTrace.state r.program.system b le_rfl (leavesEquiv k _ b flat) q
    Realizes state.val.names.sites
      (fun v => (r.program.flatPrivatePrograms r.saveNames rows number flat initial q v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base b) := by
  intro state
  exact r.replayPrivatePrograms_roster rows number rect base b le_rfl flat initial leaf q

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys

/-! # Gate-level site requests from the enabled, numerically encoded frozen owner columns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0260 (zero_value)

variable {a k w d t q : ℕ} {R B U V E σ A : Type}

/-- Physical table for one real final site's cell, bit start, and merged box start. -/
abbrev Column (k w : ℕ) := Fin k ⊕ (Bool × Fin w)

/-- Static pin selections on the actual joined public upstream frame. -/
structure Access (R B U V E σ : Type) (a d t k w : ℕ) where
  /-- The saved numeric records and owner flags of the historical site program. -/
  history : Pins R B d → σ
  /-- The final absolute incidence record bus. -/
  binding : Pins U V t → σ
  /-- The final cell, bit start, and box start of each stable site ID. -/
  table : Fin a → Column k w → σ
  /-- The shared private-size, report-address, and original-site pointer words. -/
  field : E × Fin w → σ
  /-- The validity bit propagated to the packet frame. -/
  valid : σ
  /-- One shared false wire for zero extension and empty field slots. -/
  zero : σ

/-- Copy a narrower big-endian word onto the suffix of a wider bus. -/
def widen {s z : ℕ} (h : s≤z) (f : Fin s → Expr σ) : Fin z → Expr σ :=
  fun j => prepend (fun _ : Fin (z-s) => .const false) f (j.cast (by omega))

theorem widen_value {s z : ℕ} (h : s≤z) (f : Fin s → Expr σ) (x : σ → Bool) :
    wordValue x (widen h f) = wordValue x f := by
  have cast_value {n m : ℕ} (he : n=m) (v : Fin m → Bool) : value (v ∘ Fin.cast he)=value v := by
    cases he; rfl
  have e := prepend_map (StatementCircuit.Expr.eval x) (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ)) f
  have hc := cast_value (show z=s+(z-s) by omega)
    (fun j => (prepend (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ)) f j).eval x)
  exact hc.trans ((congrArg value e).trans (by simp [value_prepend,zero_value,Function.comp_def,StatementCircuit.Expr.eval,wordValue]))

theorem widen_pin_size {s z : ℕ} (h : s≤z) (f : Fin s → σ) (j : Fin z) :
    (widen h (fun i => .input (f i)) j).size = 1 := by
  let e := prepend_map StatementCircuit.Expr.size (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ))
    (fun i : Fin s => .input (f i))
  have he := prepend_map (fun _ : Unit => (1:ℕ)) (fun _ : Fin (z-s) => ()) (fun _ : Fin s => ())
  exact congrFun (e.trans he.symm) (j.cast (by omega))

variable (A₀ : Access R B U V E σ a d t k w) (hd : d≤q) (ht : t≤q) (room : a<2^q)

/-- Disabled row slots use the separate hole anchor. All original numeric owner
bits are forwarded, independently of how many old pieces share their site. -/
noncomputable def request : Slot a R U → Fin q → Expr σ
  | .inl i => fixed ⟨i.val,i.isLt.trans room⟩
  | .inr none => fixed ⟨a,room⟩
  | .inr (some (.inl r)) => fun j => mux (.input (A₀.history (.inl (r,.inl ()))))
      (widen hd (fun b => .input (A₀.history (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)
  | .inr (some (.inr u)) => fun j => mux (.input (A₀.binding (.inl (u,.inl ()))))
      (widen ht (fun b => .input (A₀.binding (.inl (u,.inr b)))) j) (fixed ⟨a,room⟩ j)

theorem request_size (r : Slot a R U) (j : Fin q) : (request A₀ hd ht room r j).size ≤ 8 := by
  rcases r with i | _ | r | u <;> simp [request,mux,StatementCircuit.Expr.size,widen_pin_size,fixed]

private theorem name_value {T X : Type} {d' : ℕ} (f : Pins T X d' → σ) (h : d'≤q)
    (x : σ → Bool) (r : T) (live : x (f (.inl (r,.inl ()))) = true → owner (x ∘ f) r < a) :
    wordValue x (fun j => mux (.input (f (.inl (r,.inl ()))))
      (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)) =
      (name a (x ∘ f) r).elim a Fin.val := by
  by_cases yes : x (f (.inl (r,.inl ()))) = true
  · have bit : (fun j => (mux (.input (f (.inl (r,.inl ()))))
        (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)).eval x) =
        fun j => (widen h (fun b => .input (f (.inl (r,.inr b)))) j).eval x := by
      funext j; simp [mux_eval,StatementCircuit.Expr.eval,yes]
    rw [wordValue,bit,← wordValue,widen_value]
    have hn : name a (x ∘ f) r = some ⟨owner (x ∘ f) r,live yes⟩ := dite_eq_left ⟨yes,live yes⟩
    rw [hn]
    rfl
  · have bit : (fun j => (mux (.input (f (.inl (r,.inl ()))))
        (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)).eval x) =
        fun j => (fixed (σ := σ) ⟨a,room⟩ j).eval x := by
      funext j; simp [mux_eval,StatementCircuit.Expr.eval,yes]
    rw [wordValue,bit,← wordValue,fixed_value]
    simp [name,Function.comp_def,yes]

/-- On all actual roster slots the native address is exactly the real grouping
anchor, including every disabled history/binding row. -/
theorem request_value (S : Schema R B) (L : Schema U V) (x : σ → Bool)
    (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
    (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
    (i : Fin (roster a S L).length) :
    wordValue x (request A₀ hd ht room ((roster a S L).get i)) =
      (anchor S L (x ∘ A₀.history) (x ∘ A₀.binding) i).val := by
  have mem := List.get_mem (roster a S L) i
  unfold anchor
  rcases z : (roster a S L).get i with j | _ | r | u
  · simp [request,siteOf,anchorSlot]
  · simp [request,siteOf,holeSlot]
  · rw [z] at mem
    have rm : r ∈ S.rows := by simpa [roster] using mem
    have key := name_value room A₀.history hd x r (old r rm)
    change _ = ((name a _ _).elim (holeSlot a S L) (anchorSlot S L)).val
    exact key.trans (by cases name a (x ∘ A₀.history) r <;> rfl)
  · rw [z] at mem
    have um : u ∈ L.rows := by simpa [roster] using mem
    have key := name_value room A₀.binding ht x u (last u um)
    change _ = ((name a _ _).elim (holeSlot a S L) (anchorSlot S L)).val
    exact key.trans (by cases name a (x ∘ A₀.binding) u <;> rfl)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
