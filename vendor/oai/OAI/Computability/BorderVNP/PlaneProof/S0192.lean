module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0182
public import OAI.Computability.BorderVNP.PlaneProof.S0183

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorSortReplay

/-! # Deterministic terminal witnesses of the physical signed team sorter

The record routing and sorting routines read their branches from stacks. Their unique
terminal execution leaves an arbitrary suffix of private choice bits untouched. The
unmasked sorter verdict records whether the physical assignment is consistent even when
the incoming signed weight is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape RAMSerialization Layout TeamTapeSorting
attribute [local instance] TeamTapeSorting.portDecidableEq

private def quiet {K Q : Type} : StackOp K Q → Bool
  | .choose .. => false
  | _ => true

private theorem terminal_quiet (q : SitePost.terminal.State) : quiet (SitePost.terminal.body.code q) = true := by
  rcases q with (q | q)
  · rcases q with (q | ⟨_,q⟩)
    · cases q <;> rfl
    · cases q with
      | field m j ok phase => cases phase <;> rfl
      | _ => rfl
  · cases q <;> rfl

variable {K L Q : Type} [DecidableEq K] [DecidableEq L]

/-- An internal halting row reached by a deterministic execution. The routine's ordinary
return port is excluded so the verdict survives installation into a larger routine. -/
private def Ends (r : FiniteRoutine K) (s : Stacks K) := ∃ t q out b,
  StackRuns r.body.standalone t (some r.body.entry) s (some q) out ∧ r.body.code q = .halt b

private theorem terminal_of_stops (r : FiniteRoutine K) (det : ∀ q, quiet (r.body.code q) = true)
    (n : ℕ) (q : Option r.State) (s : Stacks K) (stop : r.body.AllStopsFrom (fun _ _ => False) n q s) :
    ∃ t u out b, StackRuns r.body.standalone t q s (some u) out ∧ r.body.code u = .halt b := by
  induction n generalizing q s with
  | zero => cases q <;> exact stop.elim
  | succ n ih =>
    cases q with
    | none => exact stop.elim
    | some q =>
      rw [Routine.AllStopsFrom] at stop
      have go {q' s'} (step : StackStep r.body.standalone (some q) s q' s')
          (h : r.body.AllStopsFrom (fun _ _ => False) n q' s') :
          ∃ t u out b, StackRuns r.body.standalone t (some q) s (some u) out ∧ r.body.code u = .halt b := by
        obtain ⟨t,u,out,b,run,halt⟩ := ih q' s' h
        exact ⟨t+1,u,out,b,StackRuns.cons step run,halt⟩
      cases he : r.body.code q with
      | push k b u => exact go (.push he) (by simpa only [he] using stop)
      | pop k f => exact go (.pop he) (by simpa only [he] using stop)
      | goto u => exact go (.goto he) (by simpa only [he] using stop)
      | choose l h => have hh := det q; simp [he,quiet] at hh
      | halt b => exact ⟨0,q,s,b,.nil ..,he⟩

private theorem installed {src : Routine K Q} {R : Type} {target : Routine K R}
    (labels : Q → R) (next : Option R) (rows : ∀ u, target.code (labels u) = src.install labels next u)
    {q u s out t} (run : StackRuns src.standalone t (some q) s (some u) out) :
    StackRuns target.standalone t (some (labels q)) s (some (labels u)) out := by
  let lab (x : Option Q) := x.elim next (some ∘ labels)
  have h := run.lift id Function.injective_id lab s (target := target.standalone) (by
    rintro (_ | i) h
    · contradiction
    · exact rows i)
  have eq (v : Stacks K) : installStacks id s v = v := funext fun i => installStacks_at Function.injective_id ..
  simpa only [lab,Option.elim_some,Function.comp_apply,eq] using h

private theorem followed {a b : FiniteRoutine K} {s mid : Stacks K} {n : ℕ}
    (first : a.Runs n s mid) (last : Ends b mid) : Ends (a.followedBy b) s := by
  obtain ⟨t,q,out,ok,run,halt⟩ := last
  let target := (a.followedBy b).body
  have l := first.link target Sum.inl (some (.inr b.body.entry)) (fun _ => rfl)
  have r := installed Sum.inr none (target := target) (fun _ => rfl) run
  exact ⟨_,.inr q,out,ok,l.trans r,by change (b.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem on_ports {r : FiniteRoutine K} (ports : K → L) (inj : Function.Injective ports)
    (s : Stacks L) (h : Ends r (s ∘ ports)) : Ends (r.onPorts ports) s := by
  obtain ⟨t,q,out,b,run,halt⟩ := h
  have lift := run.lift ports inj id s (target := (r.onPorts ports).body.standalone) (by
    intro i _; cases i <;> rfl)
  rw [installStacks_eq inj s (s ∘ ports) (fun _ => rfl)] at lift
  exact ⟨t,q,_,b,lift,by change (r.body.code q).rename _ _ = _; rw [halt]; rfl⟩

variable {d e w : ℕ}

private theorem site_ends (hw : 2 ≤ w) (cap : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) : Ends TeamTapeSorting.program (siteInput hw a v x) := by
  let prev := incoming a v
  let sent := outgoing a v
  let raw := rawBlock hw e v x
  let tail := (List.ofFn (RAMLayout.incidentBits (embedFields a) v)).drop (16*w)
  let flags := [Sorter.verifyOK sent sent,Sorter.verifyOK prev prev]
  obtain ⟨out,guardRun,hbank⟩ := guard_runs v prev sent (raw,[]) tail
  change guard.Runs _ (siteInput hw a v x) out at guardRun
  change out ∘ Sum.inr = SitePost.prestate v prev sent (raw,flags) tail at hbank
  apply followed guardRun
  apply on_ports Sum.inr Sum.inr_injective
  rw [hbank]
  have can : SortReplay.CanonicalBlock hw raw := fun i => (SortReplay.canonical_iff hw _).mpr ⟨_,rfl⟩
  obtain ⟨t,_,y,run,_,_,_⟩ := SitePost.prepareSort_messages hw cap (embedFields a) v prev sent (raw,flags) can
  apply followed run
  exact terminal_of_stops SitePost.terminal terminal_quiet _ _ _ (SitePost.terminal_total v prev sent y _ 0)

private def firstLane (r : FiniteRoutine K) : FiniteRoutine K := .ofRoutine
  { entry := r.body.entry
    code := fun q => match r.body.code q with
      | .halt true => .goto none
      | op => op }

private theorem both_ends (r : FiniteRoutine K) (s : Stacks (Bool × K))
    (low : Ends r (s ∘ Prod.mk false)) (high : Ends r (s ∘ Prod.mk true)) : Ends (Lanes.both r) s := by
  let a := (firstLane r).onPorts (Prod.mk false)
  let b := r.onPorts (Prod.mk true)
  have eq : Lanes.both r = a.followedBy b := by
    unfold Lanes.both a b
    congr 3
    change Routine.mk _ _ = Routine.mk _ _
    congr 1
    funext q
    cases he : r.body.code q <;> first | rfl | (rename_i ok; cases ok <;> rfl)
  rw [eq]
  have inj (i : Bool) : Function.Injective (Prod.mk i : K → Bool × K) := fun _ _ h => (Prod.mk.inj h).2
  obtain ⟨t,q,out,ok,run,halt⟩ := low
  let z := installStacks (Prod.mk false) s out
  have h := run.lift (Prod.mk false) (inj false) id s (target := a.body.standalone) (by
    rintro (_|u) h
    · contradiction
    · change (((match r.body.code u with | .halt true => StackOp.goto none | op => op)).rename _ id) = _
      change (r.body.code u).returns = false at h
      cases op : r.body.code u <;> simp_all only [Routine.standalone,Routine.close,StackOp.returns,Bool.true_eq_false] <;> rfl)
  rw [installStacks_eq (inj false) s (s ∘ Prod.mk false) (fun _ => rfl)] at h
  change StackRuns a.body.standalone t (some a.body.entry) s (some q) z at h
  cases ok with
  | false =>
    have last : a.body.code q = .halt false := by change ((match r.body.code q with | .halt true => StackOp.goto none | op => op).rename _ id) = _; rw [halt]; rfl
    exact ⟨_,.inl q,z,false,installed Sum.inl (some (.inr b.body.entry)) (target := (a.followedBy b).body)
      (fun _ => rfl) h, by change (a.body.code q).rename _ _ = _; rw [last]; rfl⟩
  | true =>
    have last : a.body.standalone (some q) = .goto none := by change ((match r.body.code q with | .halt true => StackOp.goto none | op => op).rename _ id) = _; rw [halt]; rfl
    apply followed (h.trans (.cons (.goto last) (.nil ..)))
    apply on_ports (Prod.mk true) (inj true)
    have same : z ∘ Prod.mk true = s ∘ Prod.mk true := funext fun i => installStacks_outside s out (by simp)
    rwa [same]

private theorem pop_low {U V : Type} [Fintype U] [Fintype V] (port : K) (low : FiniteRoutine K) (high : Routine K U)
    (missing : Routine K V) (s : Stacks K) (tail : List Bool) (h : s port = false :: tail)
    (st : Ends low (Function.update s port tail)) : Ends (.ofRoutine (Routine.popCase port missing low.body high)) s := by
  let outer := Routine.popCase port missing low.body high
  obtain ⟨t,q,out,ok,run,halt⟩ := st
  let lab : low.State → Unit ⊕ (V ⊕ (low.State ⊕ U)) := Sum.inr ∘ Sum.inr ∘ Sum.inl
  have follow := installed lab none (target := outer) (fun _ => rfl) run
  have step : StackStep outer.standalone (some outer.entry) s (some (lab low.body.entry)) (Function.update s port tail) := by
    simpa only [lab,Function.comp_apply,h,List.head?_cons,List.tail_cons] using StackStep.pop (code := outer.standalone) (s := s)
      (q := some outer.entry) (show outer.standalone (some outer.entry) = .pop port _ from rfl)
  exact ⟨_,lab q,out,ok,.cons step follow,by change (low.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem pop_high {U V : Type} [Fintype U] [Fintype V] (port : K) (low : Routine K U) (high : FiniteRoutine K)
    (missing : Routine K V) (s : Stacks K) (tail : List Bool) (h : s port = true :: tail)
    (st : Ends high (Function.update s port tail)) : Ends (.ofRoutine (Routine.popCase port missing low high.body)) s := by
  let outer := Routine.popCase port missing low high.body
  obtain ⟨t,q,out,ok,run,halt⟩ := st
  let lab : high.State → Unit ⊕ (V ⊕ (U ⊕ high.State)) := Sum.inr ∘ Sum.inr ∘ Sum.inr
  have follow := installed lab none (target := outer) (fun _ => rfl) run
  have step : StackStep outer.standalone (some outer.entry) s (some (lab high.body.entry)) (Function.update s port tail) := by
    simpa only [lab,Function.comp_apply,h,List.head?_cons,List.tail_cons] using StackStep.pop (code := outer.standalone) (s := s)
      (q := some outer.entry) (show outer.standalone (some outer.entry) = .pop port _ from rfl)
  exact ⟨_,lab q,out,ok,.cons step follow,by change (high.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem owner_ends (hw : 2 ≤ w) (cap : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) (other : Option (Word d))
    (s : Stacks TeamTapeInputRoute.Verify.Port) (tail : List Bool)
    (flag : s (.inr TeamTapeInputRoute.secondFlag) = other.isSome :: tail)
    (real : s ∘ TeamTapeInputRoute.Verify.lanePort false = siteInput hw a v x)
    (virt : ∀ u, other = some u → s ∘ TeamTapeInputRoute.Verify.lanePort true = siteInput hw a u x) :
    Ends TeamTapeInputRoute.Verify.terminal s := by
  let port : TeamTapeInputRoute.Verify.Port := .inr TeamTapeInputRoute.secondFlag
  let pair (i : Bool × TeamTapeSorting.Port) := TeamTapeInputRoute.Verify.lanePort i.1 i.2
  let low := TeamTapeSorting.program.onPorts (TeamTapeInputRoute.Verify.lanePort false)
  let high := (Lanes.both TeamTapeSorting.program).onPorts pair
  let after := Function.update s port tail
  have eq (b : Bool) : after ∘ TeamTapeInputRoute.Verify.lanePort b = s ∘ TeamTapeInputRoute.Verify.lanePort b := by
    funext i; cases i <;> simp [after,port,TeamTapeInputRoute.Verify.lanePort]
  have hi : Function.Injective pair := by
    rintro ⟨b,i|i⟩ ⟨j,k|k⟩ he <;> simp_all [pair,TeamTapeInputRoute.Verify.lanePort]
  cases other with
  | none =>
    apply pop_low port low high.body (Routine.halt false) s tail flag
    apply on_ports _ (fun i j h => (Prod.mk.inj (hi (a₁ := (false,i)) (a₂ := (false,j)) h)).2)
    change Ends _ (after ∘ _)
    rw [eq,real]; exact site_ends hw cap a v x
  | some u =>
    apply pop_high port low.body high (Routine.halt false) s tail flag
    apply on_ports pair hi
    apply both_ends
    · change Ends _ (after ∘ TeamTapeInputRoute.Verify.lanePort false)
      rw [eq,real]; exact site_ends hw cap a v x
    · change Ends _ (after ∘ TeamTapeInputRoute.Verify.lanePort true)
      rw [eq,virt u rfl]; exact site_ends hw cap a u x

private theorem before_clock {C : StackCode K Q} {n q s u out t}
    (run : StackRuns C n q s u out) (stop : StopsWithin C t q s) : n < t := by
  by_contra hn
  have h := (run.stopsWithin_iff 0).mp (stop.mono (by omega))
  exact h

private theorem raw_sort_replay (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w)
    (v : Word d) (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (raw : Stacks TeamTapeInputRoute.Port)
    (tail rest : List Bool) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n) (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (hi : raw TeamTapeInputRoute.metadata = TeamTapeInputRoute.metadataBits n e w v other ++ tail)
    (hs : raw TeamTapeInputRoute.source = TeamTapeInputRoute.ownerBits f v other ++ rest)
    (width : (raw TeamTapeInputRoute.widthSource).length = w) (bucket : (raw TeamTapeInputRoute.bucket).length = 2^e)
    (suffix : raw .suffixSize = []) (bits : raw (.entry (.inl .bits)) = []) (hh : raw (.entry (.inl .high)) = [])
    (tmp : raw (.entry (.inl .scratch)) = []) (count : raw (.work .count) = []) (scratch : raw (.work .tmp) = [])
    (post : ∀ b i, raw (.post b i) = [])
    (closed : raw TeamTapeInputRoute.closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let r := TeamTapeInputRoute.Verify.processor
    let ok := TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other
    ∃ t < fuel, ∃ q out b, StackRuns r.body.standalone t (some r.body.entry) (TeamTapeInputRoute.Verify.initial raw)
      (some q) out ∧ r.body.code q = .halt b ∧ (b = true ↔ ok) := by
  intro r ok
  obtain ⟨_,_,out,run,_,_,hflag,hfirst,hsecond,_,_⟩ := TeamTapeInputRoute.loader_spec n hw₂ f v other raw tail rest (rows v)
    hd hw hc hL hi hs width bucket suffix bits hh tmp count scratch post closed
  have load := run.lift Sum.inr Sum.inr_injective id (TeamTapeInputRoute.Verify.initial raw)
    (target := (TeamTapeInputRoute.loader.onPorts Sum.inr).body.standalone) (by intro q _; cases q <;> rfl)
  have eq (x : Stacks TeamTapeInputRoute.Port) : installStacks Sum.inr (TeamTapeInputRoute.Verify.initial raw) x =
      TeamTapeInputRoute.Verify.initial x := by
    apply installStacks_frame (target := TeamTapeInputRoute.Verify.initial x) (small := x) Sum.inr_injective (fun _ => rfl)
    rintro (i|i) h; exacts [rfl,(h i rfl).elim]
  rw [eq,eq] at load
  have bank_eq (lane : Bool) (u : Word d) (h : out ∘ TeamTapeInputRoute.Port.post lane = SitePost.prestate u (incoming f u) (outgoing f u)
      (SortReplay.emittedBlock hw₂ e (rows u),[]) (TeamTapeInputRoute.comparisonBits f u)) :
      TeamTapeInputRoute.Verify.initial out ∘ TeamTapeInputRoute.Verify.lanePort lane = siteInput hw₂ f u (rowInput e rows) := by
    rw [siteInput,rawBlock_eq_emitted]; funext i; cases i with | inl => rfl | inr => exact congrFun h _
  have endRun : Ends r (TeamTapeInputRoute.Verify.initial raw) := followed load (owner_ends hw₂ cap f v (rowInput e rows) other
    _ _ hflag (bank_eq _ _ hfirst) (fun u hu => bank_eq _ _ (by simpa only [empty u hu] using hsecond u hu)))
  obtain ⟨t,q,out,b,path,halt⟩ := endRun
  have spec := TeamTapeInputRoute.Verify.processor_spec n hw₂ cap f v other rows empty raw tail rest hd hw hc hL hi hs
    width bucket suffix bits hh tmp count scratch post closed fuel budget
  have bound : t < fuel := before_clock path ((Routine.stopsWithin_close_iff ..).2 (spec.2 _))
  refine ⟨t,bound,q,out,b,path,halt,?_⟩
  let rem := fuel - (t+1)
  have he : rem+1+t = fuel := by dsimp [rem]; omega
  have countEq := path.paths (rem+1)
  rw [he,stackPaths,show r.body.standalone (some q) = .halt b from halt,Routine.stackPaths_close] at countEq
  have verdict := (spec.1 (fun n _ => if n = 0 then 0 else false.toNat)).symm.trans countEq
  change (@ite ℕ ok (Classical.propDecidable _) 1 0) = b.toNat at verdict
  by_cases h : ok <;> cases b <;> simp [h] at verdict ⊢

variable {Γ : Type} {p r k a m g n : ℕ}

/-- The actual two-lane sorter reaches an internal terminal without reading any choices.
Its unmasked halt records owner validity. Its physical halt also accounts for zero weight. -/
theorem sort_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (closed : s (buffer .output) = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let checker := TeamTapeInputRoute.Verify.processor.body
    ∃ t < fuel, ∃ q out b, (∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (.sort sg (some checker.entry),suffix) s (.sort sg (some q),suffix) out) ∧
      checker.code q = .halt b ∧ (b = true ↔ TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other) ∧
      code P lib (.sort sg (some q)) = .halt (b && sg.isSome) := by
  intro checker
  let raw := s ∘ Layout.Port.route ∘ Sum.inr
  have eq : s ∘ Layout.Port.route = TeamTapeInputRoute.Verify.initial raw := by
    funext i; cases i with | inl i => exact ready.guard i | inr i => rfl
  rcases ready.literal with ⟨tail,hi⟩; rcases ready.wires with ⟨rest,hs⟩
  obtain ⟨t,ht,q,out,b,run,halt,hb⟩ := raw_sort_replay n hw₂ cap f v other rows empty raw tail rest hd hw hc hL
    hi hs ready.width ready.bucket ready.suffix ready.bits ready.high ready.tmp ready.count ready.scratch ready.post closed fuel budget
  have inj : Function.Injective (Layout.Port.route (r := r) (k := k) (d := m*g)) := fun _ _ h => Layout.Port.route.inj h
  have h := run.lift Layout.Port.route inj (.sort sg) s (target := code P lib) (by
    intro u hu
    change (withWeight sg checker.standalone u).rename _ _ = (checker.standalone u).rename _ _
    change (checker.standalone u).returns = false at hu
    unfold withWeight; cases op : checker.standalone u <;> first | rfl | (simp [op] at hu))
  rw [installStacks_eq inj s (TeamTapeInputRoute.Verify.initial raw) (congrFun eq)] at h
  refine ⟨t,ht,q,_,b,TeamPrivateFragment.replay_segment h,halt,hb,?_⟩
  change (withWeight sg checker.standalone (some q)).rename _ _ = _
  unfold withWeight; rw [show checker.standalone (some q) = .halt b from halt]; rfl

/-- Closing the record buffer and checking its one or two virtual blocks preserves every
unused choice bit, including when a valid signed path has weight zero. -/
theorem closeSort_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n) (records : RecordBuffer.Holds hw₂ (2^e) (rows v) (s ∘ buffer))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let closeTime := (4*2^e-(rows v).length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)
    let checker := TeamTapeInputRoute.Verify.processor.body
    ∃ t < fuel+closeTime, ∃ q out b, (∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (.close sg RecordBuffer.close.body.entry,suffix) s (.sort sg (some q),suffix) out) ∧
      checker.code q = .halt b ∧ (b = true ↔ TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other) ∧
      code P lib (.sort sg (some q)) = .halt (b && sg.isSome) := by
  intro closeTime checker
  let out := Function.update (Function.update (Function.update (s ∘ buffer) .remaining []) .reverseBuffer [])
    .output (Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))))
  have hclose := SortReplay.close_emittedBlock records
  have inj : Function.Injective (buffer (r := r) (k := k) (d := m*g)) := by intro i j he; simpa using he
  have hr := TeamLink.routine hclose (code P lib) buffer inj (.close sg)
    (.sort sg (some checker.entry)) s (fun _ => rfl)
  rw [installStacks_eq inj s (s ∘ buffer) (fun _ => rfl)] at hr
  have closed : installStacks buffer s out (buffer .output) =
      List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))) := by
    rw [installStacks_at inj,show out .output = Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))) from Function.update_self ..]
    exact SortReplay.emittedBlock_bytes ..
  obtain ⟨t,ht,q,u,b,run,halt,valid,physical⟩ := sort_replay P lib sg n hw₂ cap f v other rows empty _
    (ready.installBuffer _) hd hw hc hL closed fuel budget
  exact ⟨closeTime+t,by omega,q,u,b,fun bs => (TeamPrivateFragment.replay_segment hr bs).trans (run bs),halt,valid,physical⟩

/-- A terminal replay from the same sorter input uses the same time, terminal state and bank,
and returns the entire choice suffix. The accepted bit includes the incoming path's weight. -/
theorem sort_terminal_unique {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
    {entry u : Label P Q m g} {sg : Option Bool} {q : TeamTapeInputRoute.Verify.processor.State}
    {s out other : Stacks (Layout.Port r k (m*g))} {t t' : ℕ} {b ok : Bool} {bits rest : List Bool}
    (canonical : ∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (entry,suffix) s (.sort sg (some q),suffix) out)
    (row : code P lib (.sort sg (some q)) = .halt (b && sg.isSome))
    (run : StackRuns (TeamPrivateFragment.replay (code P lib)) t' (entry,bits) s (u,rest) other)
    (halt : code P lib u = .halt ok) :
    t' = t ∧ u = .sort sg (some q) ∧ rest = bits ∧ other = out ∧ ok = (b && sg.isSome) := by
  have h₁ : TeamPrivateFragment.replay (code P lib) (u,rest) = .halt ok := by simp [TeamPrivateFragment.replay,halt]
  have h₂ : TeamPrivateFragment.replay (code P lib) (.sort sg (some q),bits) = .halt (b && sg.isSome) := by
    simp [TeamPrivateFragment.replay,row]
  obtain ⟨time,control,bank⟩ := TeamContraction.Replay.terminal_unique run (canonical bits) h₁ h₂
  obtain ⟨rfl,suffix⟩ := Prod.mk.inj control
  exact ⟨time,rfl,suffix,bank,StackOp.halt.inj (halt.symm.trans row)⟩

/-- The sorter's accepting-leaf dictionary contains exactly the empty choice word with
its incoming sign on success. A valid zero-weight path retains its unmasked terminal
witness in `closeSort_replay`. -/
theorem sort_mem_leaves_iff {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
    {entry : Label P Q m g} {sg : Option Bool} {q : TeamTapeInputRoute.Verify.processor.State}
    {s out : Stacks (Layout.Port r k (m*g))} {t fuel : ℕ} {b : Bool} (time : t < fuel)
    (canonical : ∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (entry,suffix) s (.sort sg (some q),suffix) out)
    (row : code P lib (.sort sg (some q)) = .halt (b && sg.isSome)) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ TeamContraction.Replay.leaves (code P lib) negative fuel entry s ↔ bits = [] ∧ b = true ∧ sg = some z := by
  rw [TeamContraction.Replay.mem_leaves_iff]
  constructor
  · rintro ⟨t',_,u,other,run,halt,sign⟩
    obtain ⟨_,rfl,suffix,_,accept⟩ := sort_terminal_unique canonical row run halt
    have ⟨valid,live⟩ := Bool.and_eq_true_iff.mp accept.symm
    exact ⟨suffix.symm,valid,by cases sg with | none => contradiction | some v => exact congrArg some sign⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨t,time,_,_,canonical [],row,rfl⟩

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteClockPhases

/-! # Processor initialization before any private call

The endpoint startup is entered only from the physical prelude. Once a site starts
its RAM loop, its deterministic steps and its signed choices cannot re-enter the
startup. Thus replacing the private-call rows preserves the existing physical
initialization proof, even for a prelude whose exact internal labels were hidden.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TrustedClock

open VPVNP RAMTape BurstRAM

variable {K J Q S : Type}

/-- Predicate on all successor labels of one instruction, for both values of every
choice and all possible symbols read by a pop. -/
def successors (good : Q → Prop) : StackOp K Q → Prop
  | .push _ _ q | .goto q => good q
  | .pop _ f => ∀ b, good (f b)
  | .choose l r => good l ∧ good r
  | .halt _ => True

private theorem successor_rename (ports : K → J) (labels : Q → S) (good : S → Prop)
    (op : StackOp K Q) : successors good (op.rename ports labels) ↔ successors (good ∘ labels) op := by
  cases op <;> rfl

private theorem all_successors (ports : K → J) (labels : Q → S) {good : S → Prop} (h : ∀ q, good (labels q))
    (op : StackOp K Q) : successors good (op.rename ports labels) := by
  rw [successor_rename]
  cases op <;> simp only [successors,Function.comp_apply] <;> aesop

private theorem step_next [DecidableEq K] {C : StackCode K Q} {q s q' t} (step : StackStep C q s q' t)
    {good : Q → Prop} (h : successors good (C q)) : good q' := by
  cases step with
  | push eq => simpa only [eq,successors] using h
  | goto eq => simpa only [eq,successors] using h
  | pop eq =>
    rw [eq] at h
    exact h _

variable {p r k a m g : ℕ} {Γ : Type} (P : TeamOpcode.Program p r k a)
variable (lib : Fin a → Macro Q Γ m g)

/-- Once initialization finishes the processor can visit the loop, final frame,
sorter and terminal states. None of these can enter the frame startup again. -/
def afterStartup : Processor.Label P Q m g → Prop
  | .block (.startup _ _) => False
  | .block _ | .close _ _ | .sort _ _ | .reject => True
  | _ => False

private theorem finish_late (sign : Option Bool) (ok : Bool) :
    afterStartup P (.block (Endpoint.finishLabel sign ok) : Processor.Label P Q m g) := by
  cases ok <;> trivial

private theorem phase_step (q : Processor.Label P Q m g) (late : afterStartup P q) :
    successors (afterStartup P) (Processor.code P lib q) := by
  cases q with
  | block x =>
    cases x with
    | startup => contradiction
    | done => trivial
    | invalid => trivial
    | loop last x =>
      rw [Processor.code,successor_rename] <;> try (intro sg eq; cases eq)
      cases x <;> simp only [Endpoint.code] <;> first | trivial | exact all_successors _ _ (fun _ => by trivial) _
    | finish sign x =>
      rw [Processor.code,successor_rename] <;> try (intro sg eq; cases eq)
      cases x <;> simp only [Endpoint.code] <;> first | apply finish_late | exact all_successors _ _ (fun _ => by trivial) _
  | close sign x =>
    change successors _ ((_ : StackOp _ _).rename _ _)
    apply all_successors
    rintro (_|_) <;> trivial
  | sort sign x =>
    apply all_successors
    intro; trivial
  | reject => trivial
  | _ => contradiction

/-- The original processor never returns from an already started RAM loop to the
initial endpoint state. -/
theorem afterStartup_runs {t q s q' s'} (run : StackRuns (Processor.code P lib) t q s q' s')
    (late : afterStartup P q) : afterStartup P q' := by
  induction run with
  | nil => exact late
  | cons step tail ih => exact ih (step_next step (phase_step P lib _ late))

private theorem step_lift_row {K J Q R : Type} [DecidableEq K] [DecidableEq J] {src : StackCode K Q}
    {target : StackCode J R} {q s q' s'} (step : StackStep src q s q' s') (ports : K → J)
    (inj : Function.Injective ports) (label : Q → R) (outer : Stacks J)
    (row : target (label q) = (src q).rename ports label) :
    StackStep target (label q) (installStacks ports outer s) (label q') (installStacks ports outer s') := by
  cases step with
  | push eq =>
    rw [eq,StackOp.rename] at row
    simpa only [installStacks_at inj,installStacks_update inj] using
      (StackStep.push (s := installStacks ports outer s) row)
  | pop eq =>
    rw [eq,StackOp.rename] at row
    simpa only [Function.comp_apply,installStacks_at inj,installStacks_update inj] using
      (StackStep.pop (s := installStacks ports outer s) row)
  | goto eq => exact .goto (row.trans (by simp [eq]))

/-- Transport any actual physical prelude into a processor that changes only the
private-call phase, while retaining the trusted template and all other extra stacks. -/
theorem lift_prelude {R : Type} {J : Type} [DecidableEq J] (target : StackCode J R)
    (ports : Layout.Port r k (m*g) → J) (inj : Function.Injective ports) (label : Processor.Label P Q m g → R)
    (outer : Stacks J) (rows : ∀ q, ¬ afterStartup P q → target (label q) = ((Processor.code P lib) q).rename ports label)
    {t q s q' s'} (run : StackRuns (Processor.code P lib) t q s q' s') (early : ¬ afterStartup P q') :
    StackRuns target t (label q) (installStacks ports outer s) (label q') (installStacks ports outer s') := by
  induction run with
  | nil => exact .nil ..
  | cons step tail ih =>
    have e : ¬ afterStartup P _ := fun h => early (afterStartup_runs P lib (.cons step tail) h)
    exact .cons (step_lift_row step ports inj label outer (rows _ e)) (ih early)

end TeamSite.TrustedClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchPrewireBudget

/-! # Bit volume of the interior-wired physical verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript TeamContraction
open scoped Classical

variable {X Y I W J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype W] [Fintype J] {s : ℕ}

/-- Rewiring keeps all gate and weight sites. When private edge names and public
slots fit in the original input count, the physical bit volume can only decrease. -/
theorem rewire_volume (f : X → (Y ⊕ I) ⊕ Bool) (c : BooleanTranscript.Circuit (X ⊕ W) s)
    (w : J → W) (h : Fintype.card Y + Fintype.card I ≤ Fintype.card X) :
    (BooleanLayout.layout (circuit (projection f) c) (fun j => Sum.inr (w j))).network.bitVolume ≤
      (BooleanLayout.layout c w).network.bitVolume := by
  unfold Crossing.Network.bitVolume
  rw [Layout.volume_eq,Layout.volume_eq, Layout.uses_eq, Layout.uses_eq]
  simp only [BooleanLayout.layout, Layout.ofArguments, BooleanLayout.Hidden, Fintype.card_sum]
  omega

/-- The actual frame, boundary and comparator variables of one physical team
fit in its interior slot budget. No edge is introduced for a zero clamp. -/
theorem tape_edges_le (r k w e W : ℕ) (hr : 0 < r) :
    Fintype.card (Wires.Edge r k w e W) ≤ r * Wires.innerWidth r k w e W := by
  let d := Nat.clog 2 r
  have hc := (TeamSorting.padding_lt_twice hr).le
  change 2^d ≤ 2*r at hc
  have h₁ := Nat.mul_le_mul_right (Wires.frameWidth k w) (Nat.sub_le r 1)
  have h₂ := Nat.mul_le_mul_right (5*W) ((Nat.sub_le (2^d) 1).trans hc)
  have h₃ := Nat.mul_le_mul_left (RAMLayout.layerCount d)
    (Nat.mul_le_mul_right (RAMLayout.blockBits (2^e) W) hc)
  simp only [Wires.Edge, Wires.SortEdge, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  change (r-1)*Wires.frameWidth k w +
    ((2^d-1)*(5*W) + Fintype.card (RAMLayout.Layer d)*(2^d*RAMLayout.blockBits (2^e) W)) ≤ _
  rw [Fintype.card_congr (RAMLayout.layerEquiv d), Fintype.card_fin]
  refine (Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃)).trans ?_
  change r*Wires.frameWidth k w + (2*r*(5*W) + RAMLayout.layerCount d*(2*r*RAMLayout.blockBits (2^e) W)) ≤
    r*(2*Wires.frameWidth k w + 2*(10*W + TeamTapeInputRoute.comparisonSize d e W))
  simp only [RAMLayout.layerCount, RAMLayout.blockBits, TeamTapeInputRoute.comparisonSize]
  nlinarith [Nat.zero_le (r * Wires.frameWidth k w),
    Nat.zero_le ((d+1).choose 2 * r * 2^e * W), Nat.zero_le (r * W)]

/-- The original slot count covers the active public leaves and all shared
private variables before any routing, with the actual padded input width. -/
theorem card_public_private_le {R r t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t d link inner n Edge) (he : Fintype.card Edge ≤ r*inner) :
    Fintype.card (Fin r × Fin (publicWidth G)) + Fintype.card Edge ≤ Fintype.card (Fin r × Fin n) := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.add_le_add_left he _).trans ((Nat.mul_add ..).symm.le.trans
    (Nat.mul_le_mul_left r G.fits))

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewPortReads

/-! # Reading the three public fields of a processor

The coordinates are the physical bit offsets in the prewired Boolean input.
Exterior partners are enumerated in the local order that skips the current team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamContraction ParseBatch

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (j : Fin r)

private theorem lookup (i : Fin (Prewire.publicWidth G)) :
    some (Prewire.publicBits G team pin ext (j,i)) =
      (((G.program ++ List.ofFn (G.literal team j)) ++
        List.ofFn (fun off : Fin (R*link) =>
          let kb := finProdFinEquiv.symm off
          ext (Layout.blockOf team (team.succAbove kb.1) (team.ne_succAbove kb.1), j, kb.2))) ++
        List.ofFn (fun a : Fin (G.program.length+t) => liveBit team pin (finProdFinEquiv (j,a)).val))[i.val]? := by
  let fields := G.processorFields team pin ext 0 0 0
  have hi : i.val < (fields.row j).length := by
    rw [fields.row_length j]
    simpa [Prewire.publicWidth, Wiring.pinLayout, RoutingISA.Pins.Layout.stride,
      RoutingISA.Pins.Layout.offset, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using i.isLt
  change some ((fields.row j)[i.val]'hi) = _
  rw [← List.getElem?_eq_getElem hi]
  apply congrArg (fun l : List Bool => l[i.val]?)
  change (((G.program ++ List.ofFn (G.literal team j)) ++
    (Layout.exteriorRows team j (assignments ext (fun _ (_ : Edge) => false))).flatten) ++ _) = _
  rw [Layout.flatten_exteriorRows team j _ pin]
  rfl

/-- The first field reads a bit of the processor's program followed by its literal tail. -/
theorem publicBits_literal (a : Fin (G.program.length+t)) :
    Prewire.publicBits G team pin ext (j, ⟨a.val, by
      unfold Prewire.publicWidth
      have := a.isLt
      omega⟩) =
      (G.program ++ List.ofFn (G.literal team j))[a.val]'(by simp) := by
  apply Option.some.inj
  rw [lookup]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem?_append_left (by simp), List.getElem?_eq_getElem (by simp)]

private theorem exterior_lt (k : Fin R) (b : Fin link) : k.val*link+b.val < R*link := by
  simpa [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm] using (finProdFinEquiv (k,b)).isLt

/-- A partner field reads the common exterior wire of the two teams at the same
processor and the same within-link bit. -/
theorem publicBits_exterior (k : Fin R) (b : Fin link) :
    Prewire.publicBits G team pin ext (j, ⟨G.program.length+t+(k.val*link+b.val), by
      unfold Prewire.publicWidth
      have := exterior_lt k b
      omega⟩) =
      ext (Layout.blockOf team (team.succAbove k) (team.ne_succAbove k), j, b) := by
  have hk := exterior_lt k b
  have pos : (finProdFinEquiv (k,b)).val = k.val*link+b.val := by
    simp only [finProdFinEquiv_apply_val]
    ac_rfl
  apply Option.some.inj
  rw [lookup, List.getElem?_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem?_append_right (by simp only [List.length_append, List.length_ofFn]; omega)]
  simp only [List.length_append, List.length_ofFn, Nat.add_sub_cancel_left]
  rw [← pos, List.getElem?_eq_getElem (by
    simp only [List.length_ofFn]
    exact (finProdFinEquiv (k,b)).isLt), List.getElem_ofFn]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- The final field reads the flat live-pin coordinate for this processor. -/
theorem publicBits_pin (a : Fin (G.program.length+t)) :
    Prewire.publicBits G team pin ext (j, ⟨G.program.length+t+R*link+a.val, by
      unfold Prewire.publicWidth
      have := a.isLt
      omega⟩) =
      liveBit team pin (finProdFinEquiv (j,a)).val := by
  apply Option.some.inj
  rw [lookup, List.getElem?_append_right (by simp only [List.length_append, List.length_ofFn]; omega)]
  simp only [List.length_append, List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMBroadcast

/-! # Uniqueness of the actual common bit prefix

Each team constrains a different row in a row-major encoding. A fixed field width gives
each bounded subtotal a unique little-endian representation, so the physical broadcast
has multiplicity one for a fully assigned substituted contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM VPVNP.TapeWord

variable {w b R d : ℕ}

/-- Flatten a table of subtotal words to their literal little-endian fields. -/
def broadcast (b : ℕ) (a : Fin R → Fin d → ℕ) : List (List Bool) :=
  List.ofFn fun k : Fin (R*d) => wordBits (word b (a k.divNat k.modNat))

/-- Native input word at a row and coordinate. -/
def fieldWord (w : ℕ) (xs : List (List Bool)) (i : Fin R) (j : Fin d) : Word w :=
  word w (value (xs[(finProdFinEquiv (i,j)).val]?.getD []))

/-- The native reader and the rectangular array use the same flattening order. -/
theorem claimWord_fieldWord (f : Frame) (hd : f.dim = d) (xs : List (List Bool))
    (i : Fin R) (j : Fin d) : claimWord (w := w) f xs i.val j.val = fieldWord w xs i j := by
  simp only [claimWord,fieldWord,hd,finProdFinEquiv_apply_val]

private theorem encoded_field (a : Fin R → Fin d → ℕ) (b : ℕ) (i : Fin R) (j : Fin d) :
    (broadcast b a)[(finProdFinEquiv (i,j)).val]?.getD [] = wordBits (word b (a i j)) := by
  let k := finProdFinEquiv (i,j)
  have hh : k.val < (broadcast b a).length := by simp [broadcast]
  change (broadcast b a)[k.val]?.getD [] = _
  rw [List.getElem?_eq_getElem hh]
  simp only [Option.getD_some,broadcast,List.getElem_ofFn]
  have he : (k.divNat,k.modNat) = (i,j) := finProdFinEquiv.symm_apply_apply _
  exact congrArg (fun p => wordBits (word b (a p.1 p.2))) he

/-- The actual width-limited decode of a generated word gives the specified subtotal. -/
theorem fieldWord_broadcast (a : Fin R → Fin d → ℕ) (hfit : ∀ i j, a i j < 2^b)
    (i : Fin R) (j : Fin d) : fieldWord w (broadcast b a) i j = word w (a i j) := by
  rw [fieldWord,encoded_field,value_wordBits,word_val _ _ (hfit i j)]

private theorem force_field (a : Fin R → Fin d → ℕ) (hb : b ≤ w)
    (hfit : ∀ i j, a i j < 2^b) (xs : List (List Bool)) (hlen : xs.length = R*d)
    (hw : ∀ z ∈ xs, z.length = b)
    (hclaim : ∀ i j, fieldWord w xs i j = word w (a i j)) :
    xs = broadcast b a := by
  apply List.ext_getElem (by simpa [broadcast] using hlen)
  intro k h1 h2
  let l : Fin (R*d) := ⟨k,hlen ▸ h1⟩
  let i := l.divNat
  let j := l.modNat
  have hp : (finProdFinEquiv (i,j)).val = k :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply l)
  have hb' : xs[k].length = b := hw _ (List.getElem_mem h1)
  have hcap : 2^b ≤ 2^w := Nat.pow_le_pow_right (by decide) hb
  have hv := value_lt xs[k]
  rw [hb'] at hv
  have hword := hclaim i j
  rw [fieldWord,hp,List.getElem?_eq_getElem h1,Option.getD_some] at hword
  have hval := congrArg Fin.val hword
  rw [word_val _ _ (hv.trans_le hcap),word_val _ _ ((hfit i j).trans_le hcap)] at hval
  have hdest := encoded_field a b i j
  rw [hp,List.getElem?_eq_getElem h2,Option.getD_some] at hdest
  rw [hdest]
  apply eq_of_length_value
  · simpa using hb'
  · rwa [value_wordBits,word_val _ _ (hfit i j)]

/-- Exactly one fixed-width common bit buffer passes all numeric row constraints. -/
theorem unique_broadcast (a : Fin R → Fin d → ℕ) (hb : b ≤ w) (hfit : ∀ i j, a i j < 2^b) :
    ∃! xs : List (List Bool), xs.length = R*d ∧ (∀ z ∈ xs, z.length = b) ∧
      ∀ i j, fieldWord w xs i j = word w (a i j) := by
  refine ⟨broadcast b a, ⟨by simp [broadcast], ?_, fieldWord_broadcast a hfit⟩, ?_⟩
  · intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact length_wordBits _
  · rintro xs ⟨hl,hw,hc⟩
    exact force_field a hb hfit xs hl hw hc

/-- A common broadcast accepted by every native team table equals the literal encoding
of its actual local count words, regardless of the traces and ending states. -/
theorem broadcast_of_complete_runs (a : Fin R → Fin d → ℕ) (hb : b ≤ w)
    (hfit : ∀ i j, a i j < 2^b) (xs : List (List Bool)) (hlen : xs.length = R*d)
    (hw : ∀ z ∈ xs, z.length = b) (f : Fin R → Frame)
    (pub : Fin R → Arg → Word w) (mac : Fin R → TeamOpcode.Macros w 8)
    (s : Fin R → Bank w) (m : Fin R → Memory w) (rs : Fin R → List (ℕ × ℕ))
    (hf : ∀ i, (f i).dim = d ∧ (f i).team = i.val)
    (input : ∀ i, Input (f i) (pub i) (m i) (rs i) xs)
    (localCounts : ∀ i (j : Fin d),
      DiagonalTallyScatter.after (f i).localBase (rs i) (m i) ((f i).localBase+j.val) = word w (a i j))
    (accepted : ∀ i, ∃ es t mt, Runs (pub i) (mac i) complete (s i) (m i) es t mt) :
    xs = broadcast b a := by
  apply force_field a hb hfit xs hlen hw
  intro i j
  obtain ⟨es,t,mt,r⟩ := accepted i
  have hm := complete_sound (pub i) (mac i) (s i) (m i) (f i) (rs i) xs (input i) r
    j.val ((hf i).1 ▸ j.isLt)
  rw [(hf i).2,claimWord_fieldWord (f i) (hf i).1 xs i j,localCounts] at hm
  exact hm.symm

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionProgramBits

/-! # A physical transmission run with its exact chronological choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The transmission program realizes each allowed row assignment. Its only binary
choices are the local shared-wire bits, in row and slot order. The cost charges payload
work to the executing team. -/
theorem table_runs_bits (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val,
      (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) :
    ∃ es t, Runs pub macros transmitRanges s m es t
        (tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val) ∧
      es.flatMap TeamRAM.Event.choices =
        tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val ∧
      traceCost es ≤ setup.slots + (20 + decision.depth) * (directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 := by
  let team := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows team pub m bits
  let B := tableChoiceBits rows team bits
  let cost (i : ℕ) := 20 + decision.depth + (rows i).teamCost team
  have loop (k i : ℕ) (remains : i+k=count.val) (u : Bank w) (hu : AtRow team base count ord i u) :
      ∃ es t, Runs pub macros (.whileLt 5 4 step) u (M i) es t (M count.val) ∧
        B i ++ es.flatMap TeamRAM.Event.choices = B count.val ∧
        traceCost es ≤ (∑ j ∈ Finset.Ico i count.val, cost j) + 1 := by
    induction k generalizing i u with
    | zero =>
      have h : i = count.val := by omega
      subst i
      have guard : ¬u 5 < u 4 := by
        change ¬(u 5).val < (u 4).val
        simp only [hu.index, hu.bound, lt_self_iff_false, not_false_eq_true]
      exact ⟨_,u,Runs.whileDone guard,by simp [tick],by simp; exact le_rfl⟩
    | succ k ih =>
      have hi : i < count.val := by omega
      have guard : u 5 < u 4 := by
        change (u 5).val < (u 4).val
        simpa only [hu.index, hu.bound] using hi
      obtain ⟨es,t,r,hb,ht,hc⟩ := directory_step_bits (macros := macros) hu hi
        (table i hi) (bits i) (allowed i hi)
      obtain ⟨fs,v,rr,hb',hc'⟩ := ih (i+1) (by omega) t ht
      refine ⟨_,v,Runs.whileStep guard r rr,?_,?_⟩
      · simp only [tick,List.flatMap_cons,List.nil_append,List.flatMap_append,hb]
        simpa only [B,tableChoiceBits,List.append_assoc] using hb'
      · change 1 + traceCost (es ++ fs) ≤ _
        rw [cost_append, Finset.sum_eq_sum_Ico_succ_bot hi]
        dsimp only [cost] at *
        omega
  obtain ⟨es,u,setupRun,hs,hteam,h1,h0,h5,hbase,hcount,hord⟩ := setup_runs pub macros s m
  have start : AtRow team base count ord 0 u :=
    ⟨hteam,h1,h0,by simpa [cursorAt,base] using hbase,hcount,by simp [h5],by simpa [cursorAt,ord] using hord⟩
  obtain ⟨fs,t,r,hb,hc⟩ := loop count.val 0 (Nat.zero_add _) u start
  refine ⟨_,t,setupRun.seq r,?_,?_⟩
  · rw [List.flatMap_append, Pins.noChoices setupRun (by decide), List.nil_append]
    exact hb
  · rw [cost_append]
    rw [Nat.Ico_zero_eq_range] at hc
    simp only [cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at hc
    exact (Nat.add_le_add hs hc).trans_eq (by dsimp [team,count]; ring)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionTableInverse

/-! # Recovering the permitted bit assignment from a returning transmission program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Every returning physical traversal determines a permitted assignment to its
locally shared wires. Arithmetic safety and the directory contents are input conditions;
the comparison with each remote sender's source word follows from the return. -/
theorem table_sound (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (safe : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      (rows i).arithmeticSafe (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i))
    {es t mt} (run : Runs pub macros transmitRanges s m es t mt) :
    ∃ bits : ℕ → ℕ → Bool,
      (∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) ∧
      mt = tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val ∧
      es.flatMap TeamRAM.Event.choices = tableChoiceBits rows (directoryFrame pub m 0) bits
        (directoryFrame pub m 13).val := by
  let self := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows self pub m
  let choices := tableChoiceBits rows self
  let Inv (bs : List Bool) (t : Bank w) (mt : Memory w) :=
    ∃ i ≤ count.val, ∃ bits : ℕ → ℕ → Bool, AtRow self base count ord i t ∧
      mt = M bits i ∧ bs = choices bits i ∧ ∀ j < i, (rows j).allowed self pub (M bits j) (bits j)
  have next {bs a ma fs b mb} (h : Inv bs a ma) (guard : a 5 < a 4)
      (r : Runs pub macros step a ma fs b mb) : Inv (bs ++ fs.flatMap TeamRAM.Event.choices) b mb := by
    obtain ⟨i, _, bits, frame, rfl, rfl, before⟩ := h
    have hi : i < count.val := by
      change (a 5).val < (a 4).val at guard
      rwa [frame.index, frame.bound] at guard
    obtain ⟨rowBits, ok, hm, hb, frame', _⟩ := directory_step_sound frame hi (table bits i hi) (safe bits i hi) r
    let bits' := Function.update bits i rowBits
    have previous {j : ℕ} (hj : j ≤ i) : M bits' j = M bits j :=
      tableMemory_congr rows self pub m (fun k hk => Function.update_of_ne (by omega : k ≠ i) ..)
    have stream : choices bits' i = choices bits i :=
      tableChoiceBits_congr rows self (fun k hk => Function.update_of_ne (Nat.ne_of_lt hk) ..)
    have current : bits' i = rowBits := Function.update_self ..
    refine ⟨i+1, hi, bits', frame', ?_, ?_, ?_⟩
    · change mb = (rows i).apply self pub (M bits' i) (bits' i)
      rw [previous le_rfl, current, hm]
    · change choices bits i ++ fs.flatMap TeamRAM.Event.choices =
        choices bits' i ++ (rows i).choiceBits self (bits' i)
      rw [stream, current, hb]
    · intro j hj
      rw [previous (by omega)]
      by_cases he : j = i
      · subst j; rwa [current]
      · rw [show bits' j = bits j from Function.update_of_ne he ..]
        exact before j (by omega)
  change Runs _ _ (.seq setup (.whileLt 5 4 step)) _ _ _ _ _ at run
  cases run with
  | atom ha => cases ha
  | @seq _ _ _ _ fs a ma gs _ _ rs loop =>
    obtain ⟨es,u,rs',_,hself,h1,h0,h5,h3,h4,h6⟩ := setup_runs pub macros s m
    obtain ⟨_,ha,hm⟩ := rs'.unique_of_deterministic (by decide) rs
    subst a; subst ma
    have frame : AtRow self base count ord 0 u :=
      ⟨hself,h1,h0,by simpa [cursorAt,base] using h3,h4,by simp [h5],by simpa [cursorAt,ord] using h6⟩
    have init : Inv [] u m := ⟨0, Nat.zero_le _, fun _ _ => false, frame, rfl, rfl, by simp⟩
    obtain ⟨⟨i, hle, bits, frame', hmt, hstream, permitted⟩, hexit⟩ :=
      loop.while_choices_invariant 5 4 step Inv next rfl [] init
    have heq : i = count.val := by
      change ¬(t 5).val < (t 4).val at hexit
      rw [frame'.index, frame'.bound] at hexit
      omega
    subst i
    refine ⟨bits, permitted, hmt, ?_⟩
    rw [List.flatMap_append, Pins.noChoices rs (by decide)]
    exact hstream

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end
