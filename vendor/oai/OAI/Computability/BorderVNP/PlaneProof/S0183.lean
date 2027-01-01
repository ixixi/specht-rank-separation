module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0175
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0137
public import OAI.Computability.BorderVNP.PlaneProof.S0148
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.Computability.BorderVNP.PlaneProof.S0157

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteRowUnique

/-! # Unique local instruction history from one processor's exact choices

A canonical predecessor and the complete physical guess spelling determine
the native signed events and the complete outgoing frame. The proof follows
the finite native machine on the spelled branch supply, including valid
zero-weight paths and an already halted predecessor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteChoices TeamSiteEvents SupplyRun
open BurstRAM (Word)
open TeamRAM (Event)

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- Decode a local physical end mode back to its canonical output frame. -/
private def resultFrame (z : TeamOpcode.State w p r) (fin : Window w) (out : Frame w r) : Verdict → Prop
  | .accepted => out = .accepted fin.elapsed
  | .handoff => out = .live (packed w z.pc.val) z.reg fin.elapsed
  | .reject => False

private theorem live_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (H limit cap : Word w)
    (word : Word w) (regs : Fin r → Word w) (elapsed : Word w) (es : List (Event w)) (f : Frame w r)
    (h : EndpointRow P pub (macros lib fuel) H limit cap (.live word regs elapsed) es f) :
    ∃ pc : Fin p, ∃ z fin verdict, word = packed w pc.val ∧
      Run P pub lib fuel ⟨pc,regs⟩ (blockWindow H limit elapsed cap) (extend (chunkBits es)) es z fin verdict ∧
      resultFrame z fin f verdict := by
  obtain ⟨_,pc,z,fin,word,chunk,stopped⟩ := h
  have hp : Prefix (extend (chunkBits es)) (chunkBits es) := prefix_extend _
  rcases stopped with ⟨ha,frame⟩ | ⟨hh,frame⟩
  · exact ⟨pc,z,fin,.accepted,word,of_chunk chunk hp (Run.accept (congrArg Prod.fst ha)),frame⟩
  · exact ⟨pc,z,fin,.handoff,word,of_chunk chunk hp (Run.handoff (congrArg Prod.fst hh)),frame⟩

/-- An accepted or propagated local row has a unique native event list and output
frame once its input frame and exact finite spelling are fixed. -/
theorem EndpointRow.determined (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (H limit cap : Word w) (fits : p ≤ 2^w)
    (f : Frame w r) {x y : List (Event w)} {out₁ out₂ : Frame w r}
    (hx : EndpointRow P pub (macros lib fuel) H limit cap f x out₁)
    (hy : EndpointRow P pub (macros lib fuel) H limit cap f y out₂)
    (bits : chunkBits x = chunkBits y) : x = y ∧ out₁ = out₂ := by
  cases f with
  | accepted elapsed => exact ⟨hx.1.trans hy.1.symm,hx.2.2.trans hy.2.2.symm⟩
  | live word regs elapsed =>
    obtain ⟨pc,z,c,v,hpc,run,out⟩ := live_run P pub lib fuel H limit cap word regs elapsed _ _ hx
    obtain ⟨pc',z',c',v',hpc',run',out'⟩ := live_run P pub lib fuel H limit cap word regs elapsed _ _ hy
    have same : pc = pc' := by
      apply Fin.ext
      have he := congrArg Fin.val (hpc.symm.trans hpc')
      simpa only [packed_val (lt_of_lt_of_le pc.isLt fits), packed_val (lt_of_lt_of_le pc'.isLt fits)] using he
    subst pc'
    obtain ⟨he,rfl,rfl,rfl⟩ := run.of_same_bits run' bits
    cases v with
    | accepted | handoff => exact ⟨he,out.trans out'.symm⟩
    | reject => exact False.elim out

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTrustedClock

/-! # Measuring the private call deadline on the real processor input

This fixed program measures its own complete input once, prior to decoding the site.
A separate unary bank retains one mark for every allowed native private-tape transition.
The ordinary signed processor clock still bounds the whole computation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TrustedClock

open VPVNP RAMTape UniversalMachine StackCompiler Filter
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0046 (prepared startup_runs)

variable {K Q : Type} [DecidableEq K]

/-- Canonical bank after measuring the raw, prefix-bearing physical input. -/
def installed (input : K) (raw : Word) : Stacks (TeamClocked.Port K) :=
  Function.update (Function.update (labeledInput (.user input) raw) (.tally .length)
    (List.replicate raw.length true)) (.tally .fuel) (List.replicate (raw.length^25) true)

/-- The original raw input, every ordinary site stack, and both private counters at entry. -/
theorem installed_fields (input : K) (raw : Word) :
    (installed input raw) ∘ TeamClocked.Port.user = labeledInput input raw ∧
      installed input raw (.tally .length) = List.replicate raw.length true ∧
      installed input raw (.tally .fuel) = List.replicate (raw.length^25) true ∧
      ∀ p, installed input raw (.reader p) = [] := by
  constructor
  · funext p
    simp [installed,labeledInput]
  · simp [installed,labeledInput]

/-- Measure the actual raw input and then execute the fixed site table. The latter
may access the separate trusted template at each genuine private call boundary. -/
def code (input : K) (body : StackCode (TeamClocked.Port K) Q) (start : Q) :
    StackCode (TeamClocked.Port K) ((TeamClocked.startup input 25).State ⊕ Q)
  | .inl q => ((TeamClocked.startup input 25).body.code q).rename id (Option.elim · (.inr start) Sum.inl)
  | .inr q => (body q).rename id Sum.inr

/-- The measuring prefix makes no signed or nondeterministic choices. -/
def negative (input : K) (neg : Q → Bool) : (TeamClocked.startup input 25).State ⊕ Q → Bool :=
  Sum.elim (fun _ => false) neg

/-- Exact physical startup from an otherwise empty stack bank, reaching the entry of
the actual site body with the preserved input and its length-dependent unary template. -/
theorem prepare (input : K) (body : StackCode (TeamClocked.Port K) Q) (start : Q) (raw : Word) :
    StackRuns (code input body start) (TeamClocked.prepSteps 25 raw.length)
      (.inl (TeamClocked.startup input 25).body.entry) (labeledInput (.user input) raw)
      (.inr start) (installed input raw) := by
  let label (z : Option (TeamClocked.startup input 25).State) :
      (TeamClocked.startup input 25).State ⊕ Q := z.elim (.inr start) Sum.inl
  have row (q) (hc : ((TeamClocked.startup input 25).body.standalone q).returns = false) :
      code input body start (label q) = ((TeamClocked.startup input 25).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  let base := labeledInput (TeamClocked.Port.user input) raw
  have eqs (s : Stacks (TeamClocked.Port K)) : installStacks id base s = s := by
    funext i; exact installStacks_at Function.injective_id base s i
  simpa only [eqs,label,Option.elim_some,Option.elim_none,installed,prepared] using
    (startup_runs input 25 raw).lift id Function.injective_id label base row

/-- The measuring prefix and its deterministic native startup consume exactly their
charged steps. After that prefix, all signed paths are paths of the selected site body. -/
theorem paths_after (input : K) (body : StackCode (TeamClocked.Port K) Q) (neg : Q → Bool)
    (start : Q) (raw : Word) (fuel : ℕ) :
    TeamStack.paths (code input body start) (negative input neg) (fuel+TeamClocked.prepSteps 25 raw.length)
      (.inl (TeamClocked.startup input 25).body.entry) (labeledInput (.user input) raw) =
      TeamStack.paths body neg fuel start (installed input raw) := by
  let bank := installed input raw
  have h := TeamGuard.paths_lift (target := code input body start) (src := body) (neg := neg)
    (neg' := negative input neg) id Function.injective_id Sum.inr bank (fun _ => rfl)
    (fun _ => rfl) fuel start bank
  have eq : installStacks id bank bank = bank := by funext p; exact installStacks_at Function.injective_id bank bank p
  rw [eq] at h
  exact (TeamGuard.runs_paths (prepare input body start raw) (negative input neg) fuel).trans h

/-- The trusted preparation leaves at least `n^35` steps to the ordinary site body
inside its independently measured `n^36` processor clock. -/
theorem eventually_prep_room :
    ∀ᶠ n : ℕ in atTop, n^35 + TeamClocked.prepSteps 25 n ≤ n^36 := by
  let c := (26*25+113)*2^26
  filter_upwards [eventually_ge_atTop (c+8)] with n hn
  have one : 1 ≤ n := by omega
  have hp := SiteFuel.work_le n 0 0 25 (by decide) (Nat.zero_le _) (Nat.zero_le _)
  have hmul : (n+1)^26 ≤ (2*n)^26 := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at hmul
  have work : (SiteFuel.program 25).work (SiteFuel.initial n 0 0) ≤ c*n^26 :=
    hp.trans ((Nat.mul_le_mul_left _ hmul).trans_eq (Nat.mul_assoc ..).symm)
  have n35 : n^26 ≤ n^35 := Nat.pow_le_pow_right one (by decide)
  have lin : n ≤ n^35 := Nat.le_self_pow (by decide) _
  have pos : 1 ≤ n^35 := Nat.one_le_pow _ _ one
  change n^35+(5*n+2+(SiteFuel.program 25).work (SiteFuel.initial n 0 0)) ≤ n^36
  rw [show n^36 = n*n^35 by ring]
  calc
    _ ≤ (c+8)*n^35 := by
      have hwork := work.trans (Nat.mul_le_mul_left c n35)
      rw [Nat.add_mul]; omega
    _ ≤ n*n^35 := Nat.mul_le_mul_right _ hn

variable [Fintype K] [Fintype Q]

/-- A single physical universal program with an independent clock for all site work.
Neither the program code nor its private transition allowance is supplied as advice. -/
noncomputable def machine (input : K) (body : StackCode (TeamClocked.Port K) Q) (neg : Q → Bool) (start : Q) : Program :=
  TeamClocked.machine (.user input) 36 (code input body start) (negative input neg)
    (.inl (TeamClocked.startup input 25).body.entry)

/-- The actual signed coefficient of every sufficiently long word carrying this code
is precisely the body running on the physical input and its true private clock bank. -/
theorem eventually_value (input : K) (body : StackCode (TeamClocked.Port K) Q) (neg : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix (machine input body neg start) ++ payload
      raw.length = n → signedCount raw.get =
        TeamStack.paths body neg (n^36-TeamClocked.prepSteps 25 n) start (installed input raw) := by
  filter_upwards [TeamClocked.eventually_prefix_value (.user input) 36 (by decide) (by decide)
    (code input body start) (negative input neg) (.inl (TeamClocked.startup input 25).body.entry),
    eventually_prep_room] with n eval room
  intro payload raw hn
  have run := eval payload hn
  have endRun := paths_after input body neg start raw (n^36-TeamClocked.prepSteps 25 n)
  rw [hn, Nat.sub_add_cancel (by omega)] at endRun
  exact run.trans endRun

end TeamSite.TrustedClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateMeterCall

/-! # Complete fixed private code with per-call initialization of the native timer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open VPVNP.RAMTape TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

/-- Finite private control remembers the first burst digit during the independent clock reset. -/
inductive Control (Q : Type) (m g : ℕ) where
  | load (q : TeamPrivateInput.State g)
  | reset (inputHead : Option Bool) (q : TeamPrivateMeterReset.State g)
  | run (q : TeamPrivateFragment.Label Q ((m+1)*g))
  | result (out : Option Bool)

noncomputable instance [Fintype Q] : Fintype (Control Q m g) := derive_fintype% _

private def dataLabel : TeamPrivateInput.State g → Control Q m g
  | .done h => .reset h (TeamPrivateMeterReset.entry g)
  | q => .load q

private def resetLabel (M : TeamSite.Macro Q Γ m g) (mark : Γ) (data : Option Bool) :
    TeamPrivateMeterReset.State g → Control Q m g
  | .inr (.done meter) => .run (.inl (.ready M.start (timedHeads M mark data meter)))
  | q => .reset data q

/-- Fixed program loading both tapes and clearing all private tape stacks at the signed return. -/
noncomputable def code (M : TeamSite.Macro Q Γ m g) (mark : Γ) : StackCode (Port m g) (Control Q m g)
  | .load q => (TeamPrivateInput.code (fun b => M.alphabet.bits (M.digit b)) q).rename
      (dataPorts M.inputTape) dataLabel
  | .reset data q => (TeamPrivateMeterReset.code (M.alphabet.bits mark) q).rename
      meterPorts (resetLabel M mark data)
  | .run q => TeamPrivateFragment.rows
      (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      trackPort Control.run Control.result q
  | .result out => .halt out.isSome

/-- Exact elementary steps of both deterministic loaders, the timed native simulation, and cleanup. -/
def steps {m g : ℕ} (bs : List Bool) (N n : ℕ) (u : Fin ((m+1)*g) → Track) :=
  TeamPrivateInput.steps g bs + TeamPrivateMeterReset.steps g N +
    (n * (2*((m+1)*g)+2) + 1 + TeamPrivateCleanup.steps (bank u))

/-- A physical call replays the exact native choices and returns with its reusable template intact. -/
theorem run_input (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ)
    {n choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      n M.start (timedInput M mark bs N) choices out u) (suffix : List Bool) :
    StackRuns (TeamPrivateFragment.replay (code M mark)) (steps bs N n u)
      (.load .start, choices ++ suffix) (initial bs N) (.result out, suffix) (finished N) := by
  have loadRun := (TeamPrivateInput.runs (fun b => M.alphabet.bits (M.digit b)) bs).lift
    (dataPorts M.inputTape) (dataPorts_injective M.inputTape) dataLabel (initial bs N)
    (target := code M mark) (by
      intro q h
      cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  have before (p : TeamPrivateInput.Port g) : initial bs N (dataPorts M.inputTape p) =
      TeamPrivateInput.store bs [] (fun _ => []) p := by cases p <;> rfl
  rw [installStacks_eq (dataPorts_injective M.inputTape) _ _ before,install_data] at loadRun
  have resetRun := (TeamPrivateMeterReset.runs (M.alphabet.bits mark) N).lift
    meterPorts meterPorts_injective (resetLabel M mark bs.head?) (loaded M bs N)
    (target := code M mark) (by
      intro q h
      rcases q with (q | q)
      · rfl
      · cases q <;> first | rfl | simp [TeamPrivateMeterReset.code,TeamPrivateInput.code,StackOp.rename] at h)
  rw [installStacks_eq meterPorts_injective _ _ (loaded_meter M bs N),install_meter] at resetRun
  simp only [resetLabel,timedHeads_eq] at resetRun
  have run := TeamPrivateFragment.run_linked native trackPort trackPort_injective Control.run Control.result
    (code M mark) (fun _ => rfl) (clocked M mark bs N) suffix
  rw [installStacks_eq trackPort_injective (clocked M mark bs N) (bank (timedInput M mark bs N))
    (fun _ => rfl),install_empty] at run
  exact (TeamPrivateFragment.replay_segment (loadRun.trans resetRun) (choices ++ suffix)).trans run

/-- Embed the entire clocked call at named labels of the physical site. Other caller stacks retain
their contents, and the entry's private choice suffix is returned without consuming extra bits. -/
theorem run_wired {reg k : ℕ} {R : Type} (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ)
    {n choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      n M.start (timedInput M mark bs N) choices out u) (suffix : List Bool)
    (target : StackCode (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))) R)
    (label : Control Q m g → R) (base : Stacks (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))))
    (ready : ∀ p, base (wired reg k m g p) = initial bs N p)
    (rows : ∀ q, (code M mark q).returns = false → target (label q) =
      (code M mark q).rename (wired reg k m g) label) :
    StackRuns (TeamPrivateFragment.replay target) (steps bs N n u)
      (label (.load .start), choices ++ suffix) base (label (.result out), suffix)
      (installStacks (wired reg k m g) base (finished N)) := by
  have lift := TeamLink.replay_lift (run_input M mark bs N native suffix) target (wired reg k m g)
    (wired_injective reg k m g) label base rows
  rwa [installStacks_eq (wired_injective reg k m g) _ _ ready] at lift

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchPrewire

/-! # Prewiring a team's query inputs before placing any of its vertices

The visible prefix is the literal, partner-ordered exterior and reserved pin
fields. Each following interior slot either reads its shared private variable
or is clamped to zero. Trailing padding is a constant in the Boolean verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript TeamContraction
open scoped Classical

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Number of public positions per processor in literal, exterior, pin order. -/
def publicWidth := 2*(G.program.length+t) + R*link

/-- Variable or zero-clamp assigned to every original query input before
fanout is built. The public ordinal is processor-major then field-major. -/
def source (j : Fin r) (i : Fin n) : ((Fin r × Fin (publicWidth G)) ⊕ Edge) ⊕ Bool :=
  if hv : i.val < publicWidth G then .inl (.inl (j,⟨i.val,hv⟩))
  else if hi : i.val-publicWidth G < inner then
    (G.interior j ⟨i.val-publicWidth G,hi⟩).elim (.inr false) (.inl ∘ .inr)
  else .inr false

/-- The visible values of the actual physical team, including the designated pin bits. -/
def publicBits (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (u : Fin r × Fin (publicWidth G)) : Bool :=
  ((G.processorFields team pin ext 0 0 0).row u.1)[u.2.val]'(by
    rw [(G.processorFields team pin ext 0 0 0).row_length u.1]
    simpa [publicWidth,Wiring.pinLayout,RoutingISA.Pins.Layout.stride,RoutingISA.Pins.Layout.offset,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm, two_mul] using u.2.isLt)

/-- The rewired Boolean input recovers the signed processor word on every
combination of actual private links, global exterior links and pin. -/
theorem source_read (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (privateBits : Edge → Bool) (j : Fin r) (i : Fin n) :
    (source G j i).elim (Sum.elim (publicBits G team pin ext) privateBits) id =
      G.word pin ext privateBits team j i := by
  let row := (G.processorFields team pin ext 0 0 0).row j
  have len : row.length = publicWidth G := by
    change ((G.processorFields team pin ext 0 0 0).row j).length = _
    rw [(G.processorFields team pin ext 0 0 0).row_length j]
    simp [publicWidth,Wiring.pinLayout,RoutingISA.Pins.Layout.stride,RoutingISA.Pins.Layout.offset]
    omega
  have h := G.word_processorFields team j pin ext privateBits 0 0 0
  change List.ofFn (G.word pin ext privateBits team j) = row ++ _ ++ _ at h
  have hi := congrArg (fun l : List Bool => l[i.val]?) h
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at hi
  change some (G.word pin ext privateBits team j i) = _ at hi
  by_cases hv : i.val < publicWidth G
  · simp only [source, dite_eq_left hv, Sum.elim_inl, publicBits]
    rw [List.getElem?_append_left (by simp only [List.length_append, len, List.length_ofFn]; omega),
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at hi
    exact (Option.some.inj hi).symm
  · by_cases he : i.val-publicWidth G < inner
    · simp only [source, dite_eq_right hv, dite_eq_left he]
      rw [List.getElem?_append_left (by simp only [List.length_append, len, List.length_ofFn]; omega),
        List.getElem?_append_right (by omega), len, List.getElem?_eq_getElem (by simpa using he),
        List.getElem_ofFn] at hi
      cases heq : G.interior j ⟨i.val-publicWidth G,he⟩ <;> simpa [heq] using (Option.some.inj hi).symm
    · simp only [source, dite_eq_right hv, dite_eq_right he, Sum.elim_inr, id_eq]
      rw [List.getElem?_append_right (by simp only [List.length_append, len, List.length_ofFn]; omega),
        List.length_append, len, List.length_ofFn, List.getElem?_eq_getElem (by
          simp only [List.length_replicate]
          change i.val - (publicWidth G+inner) < n-(publicWidth G+inner)
          have := i.isLt; omega), List.getElem_replicate] at hi
      exact (Option.some.inj hi).symm

variable {X Y W I : Type} {s : ℕ}

/-- Substitute variables or Boolean constants directly at the operands. No
gate is added, including when many processor inputs use the same interior wire. -/
def gates (f : Projection Bool X Y) : {s : ℕ} → BooleanTranscript.Program X s → BooleanTranscript.Program Y s
  | _, .nil => .nil
  | _, .snoc p (.and a b) => .snoc (gates f p) (.and (a.subst f id) (b.subst f id))
  | _, .snoc p (.not a) => .snoc (gates f p) (.not (a.subst f id))

/-- Rewire the designated result by the same input substitution as the gates. -/
def circuit (f : Projection Bool X Y) (c : BooleanTranscript.Circuit X s) : BooleanTranscript.Circuit Y s :=
  ⟨gates f c.program,c.output.subst f id⟩

private theorem read_ref (f : Projection Bool X Y) (a : Y → Bool) (w : Fin s → Bool) (v : Ref Bool X s) :
    (v.subst f id).read id a w = v.read id (fun i => (f i).elim a id) w := by
  cases v with
  | var i => cases h : f i <;> simp [Ref.read,Ref.subst,h]
  | const | gate => rfl

private theorem run_gates (f : Projection Bool X Y) (p : BooleanTranscript.Program X s) (a : Y → Bool) :
    (gates f p).run a = p.run (fun i => (f i).elim a id) := by
  induction p with
  | nil => rfl
  | snoc p g ih => cases g <;> simp [gates, BooleanTranscript.Program.run, BooleanTranscript.Gate.eval, ih, read_ref]

/-- Evaluation of the physical gate table uses the actual substituted bits. -/
theorem circuit_eval (f : Projection Bool X Y) (c : BooleanTranscript.Circuit X s) (a : Y → Bool) :
    (circuit f c).eval a = c.eval (fun i => (f i).elim a id) := by
  simp [circuit,BooleanTranscript.Circuit.eval,run_gates,read_ref]

/-- Move every interior wire to the private side of the verifier while keeping
each original parse and histogram guess independently named. -/
def projection (f : X → (Y ⊕ I) ⊕ Bool) : Projection Bool (X ⊕ W) (Y ⊕ (I ⊕ W))
  | .inr w => .inl (.inr (.inr w))
  | .inl x => (f x).elim (fun yi => .inl (yi.map id Sum.inl)) Sum.inr

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMLayout

/-!
# Installing the native tally stage on disjoint word intervals

Only the input memory and the numerical interval endpoints need to be checked by the
caller. The emitted instructions preserve their directory, the still unread common bits,
and every local count outside a written interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter

variable {w : ℕ}

/-- Disjoint half-open physical intervals, allowing either physical ordering. -/
def separated (base len base' len' : ℕ) : Prop :=
  base+len ≤ base' ∨ base'+len' ≤ base

private theorem outside_of_separated {a b x y i : ℕ} (hs : separated a b x y)
    (hl : x ≤ i) (hu : i < x+y) : i < a ∨ a+b ≤ i := by
  rcases hs with h | h <;> omega

private theorem scatter_outside (m : Memory w) (base dim i : ℕ) (rs : List (ℕ × ℕ))
    (hs : ∀ r ∈ rs, r.1 < dim) (ho : i < base ∨ base+dim ≤ i) : after base rs m i = m i := by
  have hz : incrementAt base i rs = 0 := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hc := hs r List.mem_cons_self
      have he : base+r.1 ≠ i := by omega
      simp only [incrementAt,he,ite_false,zero_add]
      exact ih (fun x hx => hs x (.tail _ hx))
  simp [DiagonalTallyScatter.after,hz,word]

private theorem resident_congr (f : Frame) (pub : Arg → Word w) (m m' : Memory w)
    (hr : f.resident pub m)
    (he : ∀ j, (pub 0).val+32 ≤ j → j < (pub 0).val+44 → m' j = m j) :
    f.resident pub m' := by
  dsimp [Frame.resident] at *
  repeat' rw [he _ (by omega) (by omega)]
  exact hr

/-- Build the execution input from the initial directory, records, and common bit buffer,
using disjoint address intervals. No proof about an intermediate instruction state is needed. -/
theorem Input.of_disjoint (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (fit : f.addressesFit w (pub 0).val) (resident : f.resident pub m)
    (records : RecordsAt m f.records rs) (count : rs.length = f.count)
    (coords : ∀ r ∈ rs, r.1 < f.dim)
    (valuesFit : ∀ a, (m a).val + incrementAt f.localBase a rs < 2^w)
    (raw : DiagonalTallyBits.WordsAt m f.rawBits xs)
    (num : xs.length = f.teams*f.dim) (lengths : ∀ b ∈ xs, b.length = f.width)
    (recordsDisjoint : separated f.records (2*f.count) f.localBase f.dim)
    (localDir : separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (rawLocal : separated f.localBase f.dim f.rawBits ((f.teams*f.dim)*f.width))
    (rawClaim : separated f.rawBits ((f.teams*f.dim)*f.width) f.claims (f.teams*f.dim))
    (claimLocal : separated f.localBase f.dim f.claims (f.teams*f.dim))
    (claimBeforeTotal : f.claims+f.dim*f.teams ≤ f.totals) :
    Input f pub m rs xs := by
  let localMem := after f.localBase rs m
  have keep j (hl : (pub 0).val+32 ≤ j) (hu : j < (pub 0).val+44) :
      localMem j = m j :=
    scatter_outside m f.localBase f.dim j rs coords (outside_of_separated localDir hl (by omega))
  have localFrame := resident_congr f pub m localMem resident keep
  refine ⟨fit,resident,records,count,coords,valuesFit,?_,localFrame,?_,num,lengths,rawClaim,?_,
    claimBeforeTotal,claimLocal⟩
  · intro i hi
    exact outside_of_separated recordsDisjoint (Nat.le_add_right ..) (by omega)
  · apply DiagonalTallyBits.words_congr m localMem f.rawBits f.width xs raw lengths
    intro i hl hu
    rw [num] at hu
    exact scatter_outside m _ _ _ rs coords (outside_of_separated rawLocal hl hu)
  · apply resident_congr f pub localMem _ localFrame
    intro j hl hu
    apply DiagonalTallyBits.outputMemory_outside
    rw [num]
    exact outside_of_separated claimDir hl (by omega)

private theorem total_outside (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w) (j len p : ℕ)
    (h : p < f.totals+j ∨ f.totals+(j+len) ≤ p) : writeTotals f a m j len p = m p := by
  induction len generalizing m j with
  | zero => rfl
  | succ len ih =>
    rw [writeTotals,ih _ _ (by omega)]
    exact Function.update_of_ne (by omega) ..

/-- The final bit encoder can use the original directory in every ordinary layout. -/
theorem resultBank_serializeFrame (f : Frame) (g : DiagonalTallyUnpack.Frame) (pub : Arg → Word w)
    (m : Memory w) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (hi : Input f pub m rs xs) (hg : serializeFrame pub m g f.dim)
    (localDir : separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (totalDir : separated f.totals f.dim ((pub 0).val+32) 12) :
    serializeFrame pub (resultBank f rs xs m) g f.dim := by
  have he (i : ℕ) (hl : (pub 0).val+32 ≤ i) (hu : i < (pub 0).val+44) :
      resultBank f rs xs m i = m i := by
    have ht := outside_of_separated totalDir hl (by omega : i < (pub 0).val+32+12)
    have hc := outside_of_separated claimDir hl (by omega : i < (pub 0).val+32+12)
    have hh := outside_of_separated localDir hl (by omega : i < (pub 0).val+32+12)
    rw [resultBank,total_outside _ _ _ _ _ _ (by simpa using ht),
      DiagonalTallyBits.outputMemory_outside _ _ _ _ (hi.claimCount ▸ hc)]
    exact scatter_outside m _ _ _ rs hi.coords hh
  dsimp [serializeFrame] at *
  repeat' rw [he _ (by omega) (by omega)]
  exact hg

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionInverseRow

/-! # Physical choice multiplicities and acceptance tests for one directory row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0157 (ready_of_allowed)

variable {w : ℕ}

private theorem choiceBits_eq {row : Range w} {s : Bank w} {self : Word w} {role : Option Role}
    {bits : ℕ → Bool} (hr : rangeBank s = row) (sel : row.selected self = some role) :
    row.choiceBits self bits = optionBits role (s 11).val bits := by
  have hw : row.width = s 11 := (congrArg Range.width hr).symm
  cases role with
  | none => simp [Range.choiceBits, sel, optionBits]
  | some mode => simp [Range.choiceBits, sel, optionBits, Role.prefixBits, hw]

/-- A prescribed permitted row assignment executes with exactly its ordered choice list. -/
theorem directory_step_bits {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {r : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = r)
    (bits : ℕ → Bool) (ok : r.allowed self pub m bits) :
    ∃ es t, Runs pub macros step s m es t (r.apply self pub m bits) ∧
      es.flatMap TeamRAM.Event.choices = r.choiceBits self bits ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + r.teamCost self := by
  obtain ⟨es,a,load,hc,ha,ha3,ha6,hoff,hkeep⟩ := loadRange_runs pub macros s m hs.one hs.zero
  have hr : rangeBank a = r := by rwa [hs.baseAddr, hs.ordinal, table] at ha
  have ateam := (hkeep 0 (by decide) (by decide)).trans hs.team
  have aone := (hkeep 1 (by decide) (by decide)).trans hs.one
  have azero := (hkeep 2 (by decide) (by decide)).trans hs.zero
  obtain ⟨role,sel,hready⟩ := ready_of_allowed ok hr ateam aone azero
  obtain ⟨fs,b,dispatch,bs,low,hf⟩ := Decision.run_bits pub macros a m bits
    ((Range.role_eq hr ateam aone azero).trans sel) aone hoff hready
  rw [decision_code, Range.finished_eq hr ateam aone azero sel] at dispatch
  let t := Function.update b 5 (b 5 + b 1)
  have inc : Runs pub macros (.binary .add 5 5 1) b (r.apply self pub m bits) [tick w] t
      (r.apply self pub m bits) := Runs.localStep _ rfl rfl
  refine ⟨_,t,load.seq (dispatch.seq inc),?_,?_,?_⟩
  · have hb := Pins.noChoices load (by decide)
    simp only [List.flatMap_append, hb, bs, tick, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil]
    exact (choiceBits_eq hr sel).symm
  · have same (j : Reg) (hj : j.val < 16) (h5 : j ≠ 5) : t j = a j :=
      (Function.update_of_ne h5 ..).trans (low j hj)
    refine ⟨(same 0 (by decide) (by decide)).trans ateam, (same 1 (by decide) (by decide)).trans aone,
      (same 2 (by decide) (by decide)).trans azero, ?_, ?_, ?_, ?_⟩
    · rw [same 3 (by decide) (by decide), ha3, hs.baseAddr]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
    · exact (same 4 (by decide) (by decide)).trans ((hkeep 4 (by decide) (by decide)).trans hs.bound)
    · have h5 := hkeep 5 (by decide) (by decide)
      have hfit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt count.isLt
      simp only [t,Function.update_self,low 5 (by decide),low 1 (by decide),aone,h5,
        Fin.val_add, hs.index]
      have hw : 1 < 2^w := by omega
      simp [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hfit]
    · rw [same 6 (by decide) (by decide), ha6, hs.ordinal]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
  · have hp : r.teamCost self = payloadCost role (a 11).val := by
      rw [Range.teamCost, sel, ← congrArg Range.width hr]
      rfl
    rw [cost_append,cost_append,hc,hp]
    change 17 + (traceCost fs + 1) ≤ _
    omega

private theorem row_assignment {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {row : Range w}
    (hs : AtRow self base count ord i s)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = row)
    (safe : row.arithmeticSafe self pub m) {es t mt} (r : Runs pub macros step s m es t mt) :
    ∃ bits : ℕ → Bool, row.allowed self pub m bits ∧
      es.flatMap TeamRAM.Event.choices = row.choiceBits self bits := by
  change Runs _ _ (.seq loadRange (.seq dispatch (.binary .add 5 5 1))) _ _ _ _ _ at r
  cases r with
  | atom ha => cases ha
  | @seq _ _ _ _ ls a ma rs _ _ load tail =>
    obtain ⟨fs,u,ref,_,hr,_,_,hoff,hlow⟩ := loadRange_runs pub macros s m hs.one hs.zero
    obtain ⟨etr,eb,em⟩ := ref.unique_of_deterministic (by decide) load
    subst a; subst ma
    have hrow : rangeBank u = row := by rwa [hs.baseAddr,hs.ordinal,table] at hr
    have hteam := (hlow 0 (by decide) (by decide)).trans hs.team
    have h1 := (hlow 1 (by decide) (by decide)).trans hs.one
    have h0 := (hlow 2 (by decide) (by decide)).trans hs.zero
    cases tail with
    | atom ha => cases ha
    | @seq _ _ _ _ gs v mv is _ _ dispatchRun inc =>
      rw [← decision_code] at dispatchRun
      obtain ⟨role,bits,sel,ok,_,bs,_,_⟩ := Decision.sound decision pub macros u m h1 hoff
        (Range.safeScan safe hrow hteam h1 h0) dispatchRun
      have selected := (Range.role_eq hrow hteam h1 h0).symm.trans sel
      refine ⟨bits,Range.allowed_of_ready safe hrow hteam h1 h0 selected ok,?_⟩
      rw [choiceBits_eq hrow selected]
      simp only [List.flatMap_append, Pins.noChoices load (by decide), Pins.noChoices inc (by decide),
        List.nil_append, List.append_nil,bs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The entire transmission row uses the native instruction table. -/
theorem directory_step_native : ∀ pc, step.program.tag pc = .native := by decide

/-- Every returned directory row decodes a permitted assignment, including the actual
sender comparison. Its trace, register advance, memory and cost agree with replay of
that assignment. -/
theorem directory_step_sound {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {row : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = row)
    (safe : row.arithmeticSafe self pub m) {es t mt} (r : Runs pub macros step s m es t mt) :
    ∃ bits : ℕ → Bool, row.allowed self pub m bits ∧ mt = row.apply self pub m bits ∧
      es.flatMap TeamRAM.Event.choices = row.choiceBits self bits ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + row.teamCost self := by
  obtain ⟨bits,ok,bs⟩ := row_assignment hs table safe r
  obtain ⟨fs,u,rr,bf,hr,hc⟩ := directory_step_bits (macros := macros) hs hi table bits ok
  have he : fs.flatMap TeamRAM.Event.choices ++ [] = es.flatMap TeamRAM.Event.choices ++ [] := by rw [bf,bs]
  obtain ⟨et,eb,em⟩ := DiagonalResidueRAM.unique_returns directory_step_native rr r he
  exact ⟨bits,ok,em.symm,bs,eb ▸ hr,et ▸ hc⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionChoiceDecoder

/-! # Decoding finite words into locally shared transmission bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Number of actual private choices made by rows strictly before row `k`. -/
def choiceOffset (rows : ℕ → Range w) (self : Word w) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if (rows i).selected self = some (some .sharedHere) then (rows i).width.val else 0

/-- Read row `i`, slot `j` from the chronological stream at its absolute bit offset.
Out-of-range accesses have a fixed default and never contribute to the encoded stream
when its length matches the directory. -/
def decodeChoices (rows : ℕ → Range w) (self : Word w) (bs : List Bool) (i j : ℕ) : Bool :=
  (bs[choiceOffset rows self i + j]?).getD false

private theorem decode_prefix (rows : ℕ → Range w) (self : Word w) (bs : List Bool) (k : ℕ) :
    tableChoiceBits rows self (decodeChoices rows self bs) k =
      List.ofFn (fun i : Fin (choiceOffset rows self k) => (bs[i.val]?).getD false) := by
  induction k with
  | zero => simp [tableChoiceBits, choiceOffset]
  | succ k ih =>
    rw [tableChoiceBits, ih]
    have next : choiceOffset rows self (k+1) = choiceOffset rows self k +
        if (rows k).selected self = some (some .sharedHere) then (rows k).width.val else 0 :=
      Finset.sum_range_succ ..
    by_cases h : (rows k).selected self = some (some .sharedHere)
    · simp only [Range.choiceBits,h,ite_true] at next ⊢
      rw [next,List.ofFn_add]
      rfl
    · simp only [h,ite_false,Nat.add_zero] at next
      simp only [Range.choiceBits,h,ite_false,List.append_nil,next,Fin.val_cast]

/-- Every bit string of the physical directory's exact length round-trips through the
canonical offset decoder. This gives one representative assignment per finite word. -/
theorem tableChoiceBits_decodeChoices (rows : ℕ → Range w) (self : Word w) (bs : List Bool)
    {k : ℕ} (h : bs.length = choiceOffset rows self k) :
    tableChoiceBits rows self (decodeChoices rows self bs) k = bs := by
  rw [decode_prefix, ← h]
  calc
    _ = List.ofFn (fun i : Fin bs.length => bs[i.val]) := by
      apply congrArg List.ofFn
      funext i
      rw [List.getElem?_eq_getElem i.isLt]
      rfl
    _ = bs := List.ofFn_getElem

/-- Replacing a raw assignment by the canonical decoding of its chronological stream
preserves each row's address and data checks at the actual intermediate memory. -/
theorem decodeChoices_allowed (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (a : ℕ → ℕ → Bool) (k i : ℕ) (hi : i < k) :
    let decoded := decodeChoices rows self (tableChoiceBits rows self a k)
    (rows i).allowed self pub (tableMemory rows self pub m decoded i) (decoded i) ↔
      (rows i).allowed self pub (tableMemory rows self pub m a i) (a i) := by
  dsimp only
  have round := tableChoiceBits_decodeChoices rows self _ (tableChoiceBits_length rows self a k)
  rw [tableMemory_eq_of_choices rows self pub m round i hi.le]
  exact (rows i).allowed_congr_choices self pub _ ((tableChoiceBits_eq_iff rows self _ a k).mp round i hi)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeUnit

/-! # The unit branch of the native diagonal evaluator

The branch first checks every incident exterior word and then, on team zero, compares
the true secondary pin with the advised distinguished column. It contributes one
positive accepting trace precisely when both physical tests hold.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Compose two actual read-only checks. The second starts in the registers returned
by the first and sees the same complete physical memory. -/
theorem NativeLinkCheck.seq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {ca cb : ℕ} {A B : Prop}
    (ha : NativeLinkCheck pub macros a s m ca A)
    (hb : ∀ t, NativeLinkCheck pub macros b t m cb B) :
    NativeLinkCheck pub macros (.seq a b) s m (ca+cb) (A ∧ B) := by
  constructor
  · rintro ⟨hA,hB⟩
    obtain ⟨fs,u,r,ct⟩ := ha.complete hA
    obtain ⟨gs,v,r',ct'⟩ := (hb u).complete hB
    exact ⟨_,v,r.seq r', (Transmission.cost_append fs gs).trans_le (Nat.add_le_add ct ct')⟩
  · intro es t mt r
    obtain ⟨u,mu,fs,gs,_,first,next⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,hA⟩ := ha.sound first
    obtain ⟨hm,hB⟩ := (hb u).sound next
    exact ⟨hm,hA,hB⟩

namespace Evaluator

open Pins

/-- The actual physical condition checked on the unit branch. -/
def UnitTest (f : BroadcastFrame) (L : Layout) (m : Memory w) : Prop :=
  (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) 0 i) ∧ IdentityMatches L m

/-- Charged ticks for the exterior scan and the pin comparison. -/
def unitBudget (f : BroadcastFrame) (L : Layout) : ℕ :=
  f.linkCheckTicks (headerSetup.slots+1) 1 + (pinSetup.slots + 2 + L.width*(1+identityPinStep.slots))

/-- The entire unit branch validates the incident link blocks and the advised H* test in
the actual RAM image, with a concrete tick budget and exact memory preservation. -/
theorem unit_check (f : BroadcastFrame) (L : Layout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (frame : Frame L (readings pub) (readings m)) (hframe : readings pub 0 + 24 < 2^w)
    (ht : 0 < L.teams) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (pins : L.team = 0 → IdentityFits L w) :
    NativeLinkCheck pub macros unit s m (unitBudget f L) (UnitTest f L m) := by
  apply (unitLinks_check f pub macros s m image fit).seq
  intro t
  constructor
  · exact checkIdentityPins_run L pub macros m t frame hframe ht hs hc pins
  · intro fs u mu r
    exact ⟨(checkIdentityPins_effects L pub macros m t frame hframe ht hs hc pins r).1,
      (checkIdentityPins_iff L pub macros m t frame hframe ht hs hc pins).mp ⟨fs,u,mu,r⟩⟩

/-- Actual accepting native paths, including the chronological word used by each fetch. -/
def NativeAccepts (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :=
  {z : List (List Bool) × List (TeamRAM.Event w) //
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m z.1 = some z.2}

/-- A deterministic table with a single final accepting continuation has at most
one actual accepting tape and event list at fixed input registers and memory. -/
theorem nativeAccepts_subsingleton {c : Code} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (det : c.deterministic = true) (ha : c.withoutAccept = true) :
    Subsingleton (NativeAccepts c pub macros s m) := by
  constructor
  rintro ⟨⟨b,fs⟩,hb⟩ ⟨⟨b',fs'⟩,hb'⟩
  obtain ⟨⟨u,mu,rr⟩,be⟩ := (Code.execute_iff_runs ha).mp hb
  change fs.map TeamRAM.Event.choices = b at be
  obtain ⟨⟨v,mv,rr'⟩,be'⟩ := (Code.execute_iff_runs ha).mp hb'
  change fs'.map TeamRAM.Event.choices = b' at be'
  subst b; subst b'
  have same : fs = fs' := (rr.unique_of_deterministic det rr').1
  exact Subtype.ext (by simp only [same])

/-- The cardinality of a deterministic native check is its zero-one acceptance indicator. -/
theorem native_check_card {c : Code} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {bound : ℕ} {test : Prop} [Decidable test]
    (chk : NativeLinkCheck pub macros c s m bound test)
    (det : c.deterministic = true) (ha : c.withoutAccept = true) :
    Nat.card (NativeAccepts c pub macros s m) = if test then 1 else 0 := by
  have sub : Subsingleton (NativeAccepts c pub macros s m) := nativeAccepts_subsingleton det ha
  by_cases ht : test
  · rw [ite_eq_left ht, Nat.card_eq_one_iff_unique]
    obtain ⟨bs,es,run⟩ := (chk.execute_iff ha).mpr ht
    exact ⟨sub, ⟨⟨⟨bs,es⟩,run⟩⟩⟩
  · rw [ite_eq_right ht]
    have : IsEmpty (NativeAccepts c pub macros s m) :=
      ⟨fun z => ht ((chk.execute_iff ha).mp ⟨z.val.1,z.val.2,z.property⟩)⟩
    simp

/-- The returning unit trace carries no private choices and every event has positive sign. -/
theorem unit_trace {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros unit s m es t mt) :
    es.flatMap TeamRAM.Event.choices = [] ∧ ∀ e ∈ es, e.sign = .plus :=
  ⟨Pins.noChoices r (by decide),r.positive (by decide)⟩

/-- The native selector on a saved zero tag has exactly the returns of the unit branch.
The selected evaluation code is arbitrary. -/
theorem select_zero_check (f : BroadcastFrame) (eval : Code) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (stable : f.Stable (readings s))
    (zero : (m f.dst).val = 0) {b : ℕ} {ok : Prop}
    (h : NativeLinkCheck pub macros unit (Function.update s 10 (m f.dst)) m b ok) :
    NativeLinkCheck pub macros (select eval) s m (2+b) ok := by
  constructor
  · intro yes
    obtain ⟨es,t,r,ct⟩ := h.complete yes
    refine ⟨_,t,(select_iff f eval s m stable).mpr ⟨es,rfl, by simpa [zero] using r⟩,?_⟩
    change 1+(1+traceCost es) ≤ 2+b
    omega
  · intro es t mt r
    obtain ⟨fs,_,rr⟩ := (select_iff f eval s m stable).mp r
    simp only [zero, ite_true] at rr
    exact h.sound rr

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionAcross

/-! # Cross-team consistency of native endpoint reads

The sender, relay and recipient may have different scratch states. The processor input
images share the same exterior variables, and the built scheduling tables assign both
ends of each physical block the same position.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}

/-- The actual routing frame for one team in the common physical wiring. -/
def Wiring.transferFrame (G : Wiring R r t d link inner n Edge) (team : Fin (R+1))
    (header dst : ℕ) : BroadcastFrame :=
  ⟨team, R+1, r, G.program.length+t, link, header, dst⟩

/-- A team memory at a read of a transmission or relay bit. Only the processor input,
the routing tables, and the fields naming these allocations need to survive. -/
structure TransferBank (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (width : Fin (R+1) → Fin (R+1) → ℕ)
    (w header : ℕ) (team : Fin (R+1)) where
  /-- Native public arguments. -/
  pub : Arg → Word w
  /-- The team's current native memory. -/
  mem : Memory w
  /-- Scratch base for the substituted row pin. -/
  ibase : ℕ
  /-- Scratch base for the original pin. -/
  hbase : ℕ
  /-- Advice pin base. -/
  starbase : ℕ
  /-- Scratch destination of the common prefix. -/
  dst : ℕ
  /-- The inputs at their actual processor addresses. -/
  physical : (G.processorFields team pin ext ibase hbase starbase).ContainsInput mem
  /-- The populated schedule and its capacity in the allocated physical link. -/
  schedule : Schedule (G.transferFrame team header dst) width pub mem

private theorem hop_relay {N : ℕ} {h : 2 < N} {a : Fin N → Fin N → ℕ} {u v : Fin N}
    (p : Routing.Hop h a u v) :
    ∃ hd : u ≠ p.1, Routing.relay h hd p.2.val = v := by
  have hp := p.2.property
  by_cases hd : u ≠ p.1
  · simp only [Routing.pairBits, dite_eq_left hd] at hp
    exact ⟨hd, (Finset.mem_filter.mp hp).2⟩
  · simp only [Routing.pairBits, dite_eq_right hd, Finset.notMem_empty] at hp

/-- Reading the scheduled position at the logical endpoint and at the intermediate
team yields the same word of the shared physical exterior assignment. -/
theorem TransferBank.leg_read_swap {u v : Fin (R+1)}
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header v)
    {h : 2 < R+1} (bit : Routing.Hop h width u v) :
    A.mem (routedAddress (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val / (R+1-2))) =
      B.mem (routedAddress (readings B.pub) (readings B.mem) u v bit.1 (bit.2.val / (R+1-2))) := by
  obtain ⟨hd, eq⟩ := hop_relay bit
  have hvu : v ≠ u := eq ▸ (Routing.relay_ne_endpoints h hd bit.2.val).1
  have hval : v.val ≠ u.val := fun e => hvu (Fin.ext e)
  let pos := (Routing.legEquiv h width u v bit).val + header +
    (if v < u then Routing.legLoad h width v u else 0)
  have hc := A.schedule.capacity v hval
  change header + Routing.legLoad h width u v + Routing.legLoad h width v u ≤ link*r at hc
  have hp : pos < r*link := by
    have hl := (Routing.legEquiv h width u v bit).isLt
    dsimp only [pos]
    rw [Nat.mul_comm r link]
    split <;> omega
  obtain ⟨a0, a1, _, a3, a4, a5, _⟩ := A.schedule.frame
  obtain ⟨b0, b1, _, b3, b4, b5, _⟩ := B.schedule.frame
  have pa : legPosition (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val/(R+1-2)) = pos :=
    (A.schedule.table.legPosition_eq bit).trans (by rw [a5]; rfl)
  have pb : legPosition (readings B.pub) (readings B.mem) u v bit.1 (bit.2.val/(R+1-2)) = pos :=
    (B.schedule.table.legPosition_eq bit).trans (by rw [b5]; rfl)
  simp only [routedAddress, a0, a1, a3, a4, b0, b1, b3, b4, pa, pb,
    Wiring.transferFrame, ite_true, ite_eq_right hval]
  exact G.read_exterior_swap u v hvu.symm pin ext A.ibase A.hbase A.starbase
    B.ibase B.hbase B.starbase A.mem B.mem A.physical B.physical ⟨pos,hp⟩

/-- A relay that passes its equality test transmits the same word to the two
logical endpoints at their separately computed local addresses. -/
theorem TransferBank.hop_read_eq {u v : Fin (R+1)} {h : 2 < R+1} (bit : Routing.Hop h width u v)
    (A : TransferBank G pin ext width w header u) (V : TransferBank G pin ext width w header v)
    (B : TransferBank G pin ext width w header bit.1)
    (checked : RelayWordAgrees (readings V.pub) (readings V.mem) u v bit.1 (bit.2.val / (R+1-2))) :
    A.mem (routedAddress (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val / (R+1-2))) =
      B.mem (routedAddress (readings B.pub) (readings B.mem) bit.1 v u (bit.2.val / (R+1-2))) :=
  (A.leg_read_swap V bit).trans <| (Fin.ext checked.1).trans
    (B.leg_read_swap V (Routing.otherHop h width bit)).symm

/-- The word read by the actual endpoint register program on a descriptor bit. -/
theorem TransferBank.endpoint_eq {u z : Fin (R+1)} (hd : u ≠ z)
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header z)
    {h : 2 < R+1} {j : ℕ} (bound : j < Routing.demand width u z)
    (V : TransferBank G pin ext width w header (Routing.relay h hd j))
    (checked : RelayWordAgrees (readings V.pub) (readings V.mem) u (Routing.relay h hd j) z (j / (R+1-2)))
    (pA pB : Reg) (sA sB : Bank w) (ha : (sA pA).val = z.val) (hb : (sB pB).val = u.val)
    (oa : (sA 15).val + (sA 16).val = j) (ob : (sB 15).val + (sB 16).val = j) :
    A.mem (endpointNat pA A.pub sA A.mem) = B.mem (endpointNat pB B.pub sB B.mem) := by
  let bit : Routing.Hop h width u (Routing.relay h hd j) :=
    ⟨z, ⟨j, by simp [Routing.pairBits, hd, bound]⟩⟩
  have eq := TransferBank.hop_read_eq bit A V B checked
  obtain ⟨a0, a1, _⟩ := A.schedule.frame
  obtain ⟨b0, b1, _⟩ := B.schedule.frame
  simp only [endpointNat_eq, a0, a1, b0, b1, Wiring.transferFrame, ha, hb, oa, ob,
    endpointRelay_eq h hd, endpointRelay_eq h hd.symm, ← Routing.relay_swap h hd j]
  exact eq

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryOutputTable

/-! # Native output of a typed geometry table

After the shared gate program has populated its valuation bank, the compiled
reference directory supplies the operands of the guard and the gather. A
valid frame returns its output words and a false validity flag rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM

variable {o b w u v : ℕ}

/-- Exact number of temporary one-word bits written for the complete geometry output. -/
theorem chunks_flatten_length {σ : Type*} (t : Table σ o b) (x : σ → Bool) :
    (chunks t x).flatten.length = o*b := by
  rw [List.length_flatten,
    List.map_eq_replicate_iff.mpr (chunk_width t x), List.sum_replicate_nat, chunks_length]

private theorem base_le_address {k : ℕ} (base : ℕ) (r : Ref Bool (Fin u ⊕ Fin v) k) :
    base ≤ address base r := by
  cases r with
  | const b => simp [address]
  | var i => cases i <;> simp [address] <;> omega
  | gate i => simp [address,gateBase]; omega

/-- Each gathered output is a constant, input or gate inside the shared valuation bank. -/
theorem outputPairs_address_range (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) (p : ℕ × Bool) (hp : p ∈ outputPairs base t x) :
    base ≤ p.1 ∧ p.1 < gateBase base u v + t.size := by
  refine ⟨?_,outputPairs_address_lt base t x p hp⟩
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact base_le_address base r

/-- A valid typed table returns the specified packed words after exactly the native output
tick count. Either ordering of the temporary buffer and the valuation bank is allowed. -/
theorem table_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (count : l.count = o) (width : l.width = b)
    (fit : l.Fits w) (loaded : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (advice : Words m l.refs (referenceWords w base t))
    (knows : Knows base x y (t.program.run (Sum.elim x y)) m)
    (bound : gateBase base u v + t.size ≤ 2^w)
    (disjoint : l.temp+o*b ≤ base ∨ gateBase base u v + t.size ≤ l.temp)
    (valid : validBit t (Sum.elim x y) = true) :
    ∃ z, Exact pub mac code s m [] (ticks l.count l.width) z (resultMemory m l (chunks t (Sum.elim x y))) := by
  obtain ⟨ref,bit,src⟩ := references_loaded base l.refs t x y m advice knows bound
  rw [valid] at bit
  refine code_runs pub mac s m l (address base t.valid) (outputPairs base t _) (chunks t _) fit loaded hb
    ((address_lt base t.valid).trans_le bound) ref bit src ?_ (outputPairs_bits ..)
    ((chunks_length ..).trans count.symm) (fun bs h => (chunk_width t _ bs h).trans width.symm)
  intro p hp
  obtain ⟨lo,hi⟩ := outputPairs_address_range base t _ p hp
  rw [count,width]
  exact disjoint.elim (fun h => .inr (h.trans lo)) (fun h => .inl (hi.trans_le h))

/-- If the typed validity reference evaluates to false, the native output interpreter
rejects before either write loop. This holds for every event trace and final state. -/
theorem table_invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (fit : l.Fits w) (loaded : l.loaded pub m)
    (hb : (pub 0).val+108 < 2^w) (advice : Words m l.refs (referenceWords w base t))
    (knows : Knows base x y (t.program.run (Sum.elim x y)) m)
    (bound : gateBase base u v + t.size ≤ 2^w) (invalid : validBit t (Sum.elim x y) = false)
    {es z mz} : ¬ Runs pub mac code s m es z mz := by
  obtain ⟨ref,bit,_⟩ := references_loaded base l.refs t x y m advice knows bound
  rw [invalid] at bit
  have hr := fit.refsEnd
  exact invalid_no_run pub mac s m l (address base t.valid) loaded hb (by omega)
    ((address_lt base t.valid).trans_le bound) ref bit

end GeometryOutput

end BorderVNP
end Computability
end OAI

end
