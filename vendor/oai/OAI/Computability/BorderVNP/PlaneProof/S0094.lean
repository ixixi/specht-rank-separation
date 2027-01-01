module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0086
public import OAI.Computability.BorderVNP.PlaneProof.S0025
public import OAI.Computability.BorderVNP.PlaneProof.S0087
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0055
public import OAI.Computability.BorderVNP.PlaneProof.S0054

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputRouteBank

/-! # Identification of the extracted bit fields with the physical sorting bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes blockBytes)

variable {d e w : ℕ}

/-- Only the parser's retained incident source and the three specified post-pass ports
can change. This also frames the complete ordinary RAM and private-call verification. -/
theorem routed_other (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port)
    (k : Port) (hi : k ≠ source) (hp : k ≠ .post lane SitePost.previousPort)
    (hs : k ≠ .post lane SitePost.sentPort) (hc : k ≠ .post lane SitePost.incidentPort) :
    routed lane a v rest s k = s k := by simp [routed,putField,Field.sink,hi,hp,hs,hc]

/-- A complete sorting bank with its three routed fields initially vacant becomes the
bank of the original post-pass, bit for bit. -/
theorem routed_post_bank (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool)
    (s : Stacks Port) (slots : ℕ) (addr block flags : List Bool)
    (hbank : s ∘ Port.post lane = SitePost.rawBank d w slots addr block [] flags [] []) :
    routed lane a v rest s ∘ Port.post lane = SitePost.rawBank d w slots addr block
      (comparisonBits a v) flags (recordBytes (incoming a v)) (recordBytes (outgoing a v)) := by
  have he (i : SitePost.Port) : s (.post lane i) = SitePost.rawBank d w slots addr block [] flags [] [] i :=
    congrFun hbank i
  obtain ⟨hprev,hsent,hcmp⟩ := routed_fields lane a v rest s
  funext i
  by_cases hp : i = SitePost.previousPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.previousPort = [] from rfl, List.append_nil] at hprev; exact hprev
  by_cases ho : i = SitePost.sentPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.sentPort = [] from rfl, List.append_nil] at hsent; exact hsent
  by_cases hc : i = SitePost.incidentPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.incidentPort = [] from rfl, List.append_nil] at hcmp; exact hcmp
  rw [Function.comp_apply, routed_other _ _ _ _ _ _ (by simp) (by simpa) (by simpa) (by simpa), he]
  rcases i with (c | (((r|z)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> first | rfl | exact (hc rfl).elim
  · cases z <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> first | rfl | exact (hp rfl).elim | exact (ho rfl).elim

/-- After routing, the concrete post-pass bank is precisely the typed prestate used in
the correctness theorem of the sort and boundary checker. -/
theorem routed_prestate {h : ℕ} (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool)
    (s : Stacks Port) (x : SortReplay.State h w)
    (hb : s ∘ Port.post lane = SitePost.rawBank d w (2^h) (wordBits v)
      (blockBytes (List.ofFn x.1)) [] x.2 [] []) :
    routed lane a v rest s ∘ Port.post lane = SitePost.prestate v (incoming a v)
      (outgoing a v) x (comparisonBits a v) := by
  rw [SitePost.prestate_eq_raw]
  exact routed_post_bank lane a v rest s _ _ _ _ hb

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSitePrivate

/-! # Private macro execution inside the signed processor

The same finite alphabet, entry, input tape and native transition table determine
the RAM's private evaluator and its physical bit-stack code. A private halt returns
one of the three signed weights after clearing every private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {m g w r k : ℕ}

/-- A fixed native private subroutine. Its architecture and code are independent
of the input length, the processor count and the clock. -/
structure Macro (Q Γ : Type) (m g : ℕ) where
  /-- Encoding of symbols on synchronized bit tracks. -/
  alphabet : Alphabet Γ g
  /-- Native symbol for each input bit. -/
  digit : Bool → Γ
  /-- Tape receiving the consecutive RAM words. -/
  inputTape : Fin m
  /-- Native program with deterministic transitions, private guesses and signed halts. -/
  table : TapeTable Q Γ m
  /-- Initial control state. -/
  start : Q

/-- Private initial tapes built from the actual values read by the burst. -/
def Macro.initial (M : Macro Q Γ m g) (vs : List (Word w)) : Fin (m*g) → Track :=
  tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs))

/-- The native evaluator used in the outer RAM's instruction semantics. -/
noncomputable def Macro.eval (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool) :
    Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable M.alphabet M.table) fuel M.start (M.initial vs) bits).map
    (fun z => TeamPrivateCall.sign z.1)

/-- A signed RAM result uses exactly the bits on a bounded native path. -/
theorem Macro.eval_iff (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool)
    (result : TeamRAM.Sign) :
    M.eval fuel vs bits = some result ↔
      ∃ n < fuel, ∃ out u, Run (trackTable M.alphabet M.table) n M.start (M.initial vs) bits out u ∧
        TeamPrivateCall.sign out = result := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hn, hs⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n,hf,run⟩ := TeamPrivateCall.evaluate_spec hn
    exact ⟨n,hf,out,u,run,hs⟩
  · rintro ⟨n, hf, out, u, run, h⟩
    simp [Macro.eval, TeamPrivateCall.evaluate_of_run run hf, h]

/-- The actual private machine reaches a native halt on every branch within the
given number of native clock checks. -/
def Macro.bounded (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) : Prop :=
  TeamPrivateValue.TapeStops M.table M.alphabet.blank fuel M.start
    (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs))

/-- All possible private prefixes come from the native program even when its
fresh branch supply is chosen after all RAM probe guesses. -/
theorem Macro.prefix_run (M : Macro Q Γ m g) {fuel : ℕ} (vs : List (Word w))
    (bound : M.bounded fuel vs) (s : Supply) :
    ∃ a n, a ≤ n ∧ n < fuel ∧ ∃ out u, Run (trackTable M.alphabet M.table) n M.start
      (M.initial vs) (takeBits s a) out u ∧ M.eval fuel vs (takeBits s a) = some (TeamPrivateCall.sign out) := by
  obtain ⟨a,n,ha,hn,out,u,run⟩ := private_prefix (P := trackTable M.alphabet M.table)
    ((TeamPrivateValue.track_stops_iff _ _ _ _ _).2 bound) s
  exact ⟨a,n,ha,hn,out,u,run,(M.eval_iff ..).2 ⟨n,hn,out,u,run,rfl⟩⟩

/-- Native macro compiler wired directly to the site burst input and its private scratch. -/
noncomputable def Macro.rows (M : Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (TeamPrivateCompiler.Control Q m g) :=
  fun q => (TeamPrivateCompiler.code M.alphabet M.digit M.inputTape M.table M.start q).rename privateTape id

/-- Replaying the real call in the site bank consumes exactly its own native choices.
Only the private workspace is erased, so the outer program and the already emitted
probe records survive the return. -/
theorem Macro.run (M : Macro Q Γ m g) (vs : List (Word w)) {n choices out u}
    (h : Run (trackTable M.alphabet M.table) n M.start (M.initial vs) choices out u)
    (rest : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ privateTape = TeamPrivateInput.initial (TeamPrivateCall.inputBits vs)) :
    ∃ t ≤ (2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+5,
      StackRuns (replay M.rows) t (.load .start, choices++rest) base (.result out,rest)
        (installStacks privateTape base (fun _ => [])) := by
  let bs := TeamPrivateCall.inputBits vs
  have src := TeamPrivateCompiler.run_input M.alphabet M.digit M.inputTape M.table M.start bs h rest
  have time := TeamPrivateCompiler.run_input_cost_le M.alphabet M.digit M.inputTape M.table M.start bs h
  have lift := TeamLink.replay_lift src M.rows privateTape privateTape_injective id base (fun _ _ => rfl)
  have he := installStacks_eq privateTape_injective base (TeamPrivateInput.initial bs) (congrFun ready)
  rw [show bs.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at time
  exact ⟨_,time, by simpa only [id_eq, he] using lift⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamLocalClockFinish

/-!
# Emitting and checking the computed successor frame

A continuing handoff copies the architectural registers, the elapsed clock and
a binary word generated from the retained finite PC. An accepted halt copies
one canonical zero word into all instruction fields. Register contents in the
architectural bank are preserved in both cases. The computed stream is compared
with the actual successor-link bits; the last processor simply requires a halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Finish

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k : ℕ}

/-- Only these three extra bit stacks are needed outside the shared loop bank. -/
inductive Port (r k : ℕ) where
  | clock (u : TeamLocalClock.Port r k)
  | payload | candidate | tmp
  deriving DecidableEq, Fintype

/-- The terminal outcome or the retained program-counter label for a live handoff. -/
inductive Mode (p : ℕ) where
  | accepted | live (pc : Fin p)
  deriving Fintype

/-- The bit for the physical outgoing register frame. -/
def Mode.halted : Mode p → Bool
  | .accepted => true
  | .live _ => false

/-- Integer literal to be staged into the PC/zero word workspace. -/
def Mode.pcValue : Mode p → ℕ
  | .accepted => 0
  | .live pc => pc.val

/-- Exact typed frame read from the current architectural registers and cumulative time. -/
def frame (mode : Mode p) (regs : Fin r → Word w) (elapsed : Word w) : Frame w r :=
  match mode with
  | .accepted => .accepted elapsed
  | .live pc => .live (packed w pc.val) regs elapsed

/-- Fixed layout for arbitrary actual candidate bits and an in-progress encoded payload. -/
def bank (core : Stacks (TeamLocalClock.Port r k)) (payload candidate : List Bool) : Stacks (Port r k)
  | .clock u => core u
  | .payload => payload
  | .candidate => candidate
  | .tmp => []

private theorem install_clock (core core' : Stacks (TeamLocalClock.Port r k)) (payload raw : List Bool) :
    installStacks Port.clock (bank core payload raw) core' = bank core' payload raw := by
  funext p
  cases p with
  | clock i => exact installStacks_at (fun _ _ he => Port.clock.inj he) _ _ _
  | payload | candidate | tmp => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

private def sources (mode : Mode p) : List (TeamLocalClock.Port r k) :=
  .meter (.reg 5) :: (List.ofFn fun j : Fin r => if mode.halted then .meter (.reg 5) else .isa (.reg j)) ++
    [.meter (.reg 2)]

private def copyFields : List (TeamLocalClock.Port r k) → FiniteRoutine (Port r k)
  | [] => .ret
  | x :: xs => (copyFields xs).followedBy (SuccessorFields.prependCopy (.clock x) .payload .tmp)

private theorem copy_fields_run (fields : List (TeamLocalClock.Port r k))
    (core : Stacks (TeamLocalClock.Port r k)) (payload raw : List Bool) (width : ℕ)
    (hw : ∀ i ∈ fields, (core i).length = width) :
    (copyFields fields).Runs (fields.length*(5*width+2)+1) (bank core payload raw)
      (bank core (fields.flatMap core ++ payload) raw) := by
  induction fields with
  | nil => simp only [copyFields, List.length_nil, zero_mul, zero_add, List.flatMap_nil, List.nil_append]; exact Routine.runs_ret _
  | cons x xs ih =>
    have tail := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
    let mid := bank core (xs.flatMap core ++ payload) raw
    have hp := SuccessorFields.prependCopy_runs (Port.clock x) Port.payload Port.tmp
      (by simp) (by simp) (by simp) mid rfl
    have he : Function.update mid Port.payload (core x ++ (xs.flatMap core ++ payload)) =
        bank core ((x::xs).flatMap core ++ payload) raw := by
      funext i; cases i <;> simp [bank, mid, List.append_assoc]
    change (SuccessorFields.prependCopy (Port.clock x) Port.payload Port.tmp).Runs (5*(core x).length+2)
      mid (Function.update mid Port.payload (core x ++ (xs.flatMap core ++ payload))) at hp
    rw [he, hw x (List.mem_cons_self ..)] at hp
    rw [show (x::xs).length*(5*width+2)+1 = (xs.length*(5*width+2)+1)+(5*width+2) by simp only [List.length_cons, Nat.succ_mul]; omega]
    exact tail.followedBy hp

private def literal (n : ℕ) : FiniteRoutine (Port r k) :=
  ((ISA.loadLiteral n (5 : Fin 6)).onPorts TeamLocalClock.Port.meter).onPorts Port.clock

private theorem literal_run (n : ℕ) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (regs : Fin 6 → Word w) (max : Word w) (stamp payload raw : List Bool) :
    (literal n).Runs (8*w+3) (bank (banks pub s regs max stamp) payload raw)
      (bank (banks pub s (Function.update regs 5 (packed w n)) max stamp) payload raw) := by
  have hm := meter_runs pub s regs _ max stamp (ISA.loadLiteral_run n (5 : Fin 6) Fin.elim0 (0 : Word w) regs [])
  simpa only [literal, packed, install_clock] using ((ISA.loadLiteral n (5 : Fin 6)).onPorts TeamLocalClock.Port.meter).runs_onPorts
    (fun _ _ he => Port.clock.inj he) (bank (banks pub s regs max stamp) payload raw) hm

/-- The physical serializer stages the actual PC literal and clears its workspace before
return. For a halt its all-zero PC word also supplies every canonical zero register. -/
def serialize (mode : Mode p) : FiniteRoutine (Port r k) :=
  (((literal mode.pcValue).followedBy (copyFields (sources mode))).followedBy
    (.ofRoutine (Routine.push .payload mode.halted))).followedBy (literal 0)

private theorem source_data (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp : List Bool) :
    let reg := Function.update (chargeRegisters l g elapsed 0) 5 (packed w mode.pcValue)
    let core := banks pub s reg max stamp
    (sources (r := r) (k := k) mode).flatMap core = (frame mode s.reg elapsed).words.flatMap wordBits ∧
      ∀ i ∈ sources mode, (core i).length = w := by
  intro reg core
  cases mode with
  | live pc =>
    constructor
    · simp [sources, Mode.halted, Mode.pcValue, frame, Frame.words, core, banks, reg, ISA.bank,
        chargeRegisters]
      rw [List.flatMap_def, List.flatMap_def, List.map_ofFn, List.map_ofFn]; rfl
    · intro i hi
      simp [sources, Mode.halted] at hi
      rcases hi with h | ⟨j, h⟩ | h <;> subst i <;>
        simp [core, banks, reg, ISA.bank, ISA.configBank, chargeRegisters]
  | accepted =>
    constructor
    · simp [sources, Mode.halted, Mode.pcValue, frame, Frame.words, core, banks, reg, ISA.bank,
        chargeRegisters, List.ofFn_const]
      rw [List.flatMap_def, List.flatMap_def, List.map_replicate, List.map_replicate]; rfl
    · intro i hi
      simp [sources, Mode.halted] at hi
      rcases hi with h | ⟨j, h⟩ | h <;> subst i <;> simp [core, banks, reg, ISA.bank, chargeRegisters]

/-- Finish serialization yields precisely the typed frame and restores the original clock
and architectural bank. Its cost is linear in the physical word width. -/
theorem serialize_run (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    (serialize (r := r) (k := k) mode).Runs (2*(8*w+3)+(r+2)*(5*w+2)+2) (bank core [] raw)
      (bank core (frame mode s.reg elapsed).bits raw) := by
  intro core
  let regs := chargeRegisters l g elapsed 0
  let mid := Function.update regs 5 (packed w mode.pcValue)
  let arch := banks pub s mid max stamp
  let f := frame mode s.reg elapsed
  have load := literal_run mode.pcValue pub s regs max stamp [] raw
  obtain ⟨hbits, hwidth⟩ := source_data mode pub s l g elapsed max stamp
  have copy := copy_fields_run (sources mode) arch [] raw w hwidth
  have hcount : (sources (r := r) (k := k) mode).length = r+2 := by simp [sources]
  change (sources mode).flatMap arch = f.words.flatMap wordBits at hbits
  rw [hbits, List.append_nil, hcount] at copy
  have htag : (FiniteRoutine.ofRoutine (Routine.push (Port.payload : Port r k) mode.halted)).Runs 1
      (bank arch (f.words.flatMap wordBits) raw) (bank arch f.bits raw) := by
    have hp := Routine.runs_push (Port.payload : Port r k) mode.halted (bank arch (f.words.flatMap wordBits) raw)
    have eq : Function.update (bank arch (f.words.flatMap wordBits) raw) .payload
        (mode.halted :: (f.words.flatMap wordBits)) = bank arch f.bits raw := by
      funext z; cases z <;> cases mode <;> simp [f, frame, Frame.bits, Frame.halted, Mode.halted, bank]
    rw [← eq]; exact hp
  have clear := literal_run 0 pub s mid max stamp f.bits raw
  have he : Function.update mid 5 (packed w 0) = regs := by
    funext j; fin_cases j <;> rfl
  rw [he] at clear
  have total := ((load.followedBy copy).followedBy htag).followedBy clear
  rw [show 2*(8*w+3)+(r+2)*(5*w+2)+2 = (((8*w+3)+((r+2)*(5*w+2)+1))+1)+(8*w+3) by ring]
  exact total

/-- The fixed sender controller compares the computed physical frame against the
shared candidate, or directly tests the final halt on the last processor. -/
inductive Label (p r k : ℕ) where
  | enter (mode : Mode p) (last : Bool)
  | write (mode : Mode p) (q : (serialize (r := r) (k := k) mode).State)
  | compare (q : CompareState)
  | done (ok : Bool)
  deriving Fintype

private def cmpPorts : Bool → Port r k
  | false => .payload
  | true => .candidate

private def cmpLabel : CompareState → Label p r k
  | .done ok => .done ok
  | q => .compare q

/-- The sender and last-processor controls have no nondeterministic rows. -/
def rows : StackCode (Port r k) (Label p r k)
  | .enter mode last => .goto (if last then .done mode.halted else .write mode (serialize mode).body.entry)
  | .write mode q => ((serialize mode).body.code q).rename id (fun next => next.elim (.compare (.left true)) (.write mode))
  | .compare q => (compareCode q).rename cmpPorts cmpLabel
  | .done ok => .halt ok

/-- With no successor, a processor must have accepted. No guessed link or path choice
is introduced. -/
theorem last_run (mode : Mode p) (s : Stacks (Port r k)) :
    StackRuns rows 1 (.enter mode true) s (.done mode.halted) s :=
  .cons (.goto (by simp [rows])) (.nil ..)

/-- On a nonfinal processor exactly the computed frame passes the successor comparison.
The architecture, elapsed time, local probe stamp, and read cap are unaffected. -/
theorem successor_run (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    let f := frame mode s.reg elapsed
    ∃ out : Stacks (Port r k), StackRuns rows
      ((2*(8*w+3)+(r+2)*(5*w+2)+2) + (2*min (1+(r+2)*w) raw.length+2)+1)
      (.enter mode false) (bank core [] raw) (.done (decide (f.bits=raw))) out ∧
      ∀ j, out (.clock j) = core j := by
  intro core f
  let label (u : Option (serialize (r := r) (k := k) mode).State) : Label p r k :=
    u.elim (.compare (.left true)) (.write mode)
  have r₁ := (serialize_run mode pub s l g elapsed max stamp raw).lift id Function.injective_id label
    (bank core [] raw) (target := rows) (by
      rintro (_ | q) h
      · contradiction
      · rfl)
  have hi (u : Stacks (Port r k)) : installStacks id (bank core [] raw) u = u :=
    funext fun j => installStacks_at Function.injective_id _ _ j
  rw [hi, hi] at r₁
  obtain ⟨t, rt⟩ := outgoing_checked f raw
  have hinj : Function.Injective (cmpPorts (r := r) (k := k)) := by intro x y h; cases x <;> cases y <;> first | rfl | contradiction
  let b := bank core f.bits raw
  have r₂ := rt.lift cmpPorts hinj (cmpLabel (p := p)) b (target := rows (p := p)) (by
    intro q h; cases q <;> rfl)
  have hb : installStacks cmpPorts b (streams f.bits raw) = b :=
    installStacks_eq hinj _ _ (by intro j; cases j <;> rfl)
  rw [hb] at r₂
  refine ⟨_, .cons (.goto (by simp [rows, label])) (r₁.trans r₂), ?_⟩
  intro j
  rw [installStacks_outside (hl := fun a => by cases a <;> simp [cmpPorts])]
  rfl

/-- Acceptance of an arbitrary outgoing link by the actual finish routine
determines the exact canonical frame generated from the physical register bank. -/
theorem successor_accept_iff (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    (∃ t out, StackRuns rows t (.enter mode false) (bank core [] raw) (.done true) out) ↔
      (frame mode s.reg elapsed).bits = raw := by
  intro core
  obtain ⟨st, run, _⟩ := successor_run mode pub s l g elapsed max stamp raw
  constructor
  · rintro ⟨t, out, h⟩
    let bound := (2*(8*w+3)+(r+2)*(5*w+2)+2) + (2*min (1+(r+2)*w) raw.length+2)+1
    have a := h.paths (bound+1)
    have b := run.paths (t+1)
    rw [show bound+1+t = t+1+bound by omega, b] at a
    simpa [stackPaths, rows] using a
  · intro he
    exact ⟨_, _, by simpa only [he, decide_true] using run⟩

end TeamLocalClock.Finish

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATable

/-!
# The sparse physical scheduling program

Each transmission record is a seven-word interval. A first pass stores its
starting ordinal and accumulates a width for its unordered endpoint pair.
Three nested team loops tabulate all prefix offsets from lengths alone. The
code never visits individual wire bits while constructing the schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Reject when an unsigned loop counter is outside its declared interval. -/
def requireLt (x bound : Reg) : Code := .ifLt x bound .nop .reject

/-- Reject when the two unsigned operands differ. -/
def requireEq (x y : Reg) : Code := .ifEq x y .nop .reject

/-- Set register `out` to the lower of two team numbers, and `high` to the higher. -/
def orderPair (x y out high : Reg) : Code :=
  .ifLt x y (.block [.copy out x, .copy high y]) (.block [.copy out y, .copy high x])

/-- Common constants, sizes and the four writable tables for public scheduling. -/
def tableSetup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 12 7,
  readFrame 3 62 63 1, requireLt 2 3, .binary .mul 4 3 3, .binary .sub 5 3 2,
  readFrame 6 62 63 12, readFrame 7 62 63 13, readFrame 8 62 63 16,
  readFrame 9 62 63 17, readFrame 10 62 63 18, readFrame 11 62 63 20]

/-- Clear one word per unordered-pair table address, including the unused
lower triangle. -/
def clearPairWidths : Code := .block [
  .copy 13 0, .whileLt 13 4 (.block [.binary .add 14 8 13, .store 14 0, .binary .add 13 13 1])]

/-- Process one public interval, saving the prior pair width as its first
ordinal. A co-located interval needs no paired transmission positions. -/
def tabulateInterval : Code := .block [
  .binary .mul 14 13 12, .binary .add 14 14 6, .load 15 14, requireLt 15 2,
  .binary .add 14 14 1, .load 16 14, requireLt 16 3,
  .binary .add 14 14 1, .load 17 14, requireLt 17 3,
  .binary .add 14 14 1, .load 18 14, .binary .add 29 11 13,
  .ifEq 16 17 (.store 29 0) (.block [
    orderPair 16 17 26 27, pairAddress 19 26 27 3 8, .load 20 19, .store 29 20,
    .binary .add 28 20 18, .ifLt 28 20 .reject .nop, .store 19 28]),
  .binary .add 13 13 1]

/-- Prefix the lists in record order, retaining their whole widths as word
descriptors instead of expanding their contents. -/
def intervalPass : Code := .block [.copy 13 0, .whileLt 13 7 tabulateInterval]

/-- Evaluate the arithmetic length formula for one partner. Registers 21,
22, 23 name the endpoint, relay and partner; register 28 receives the length.
Register 5 stores the strictly positive period `R−2`. -/
def scheduledLengthWord : Code := .block [
  .copy 28 0, .ifEq 21 22 .nop (.ifEq 21 23 .nop (.ifEq 22 23 .nop (.block [
    orderPair 21 23 26 27, pairAddress 19 26 27 3 8, .load 18 19,
    .copy 29 22, .ifLt 26 22 (.binary .sub 29 29 1) .nop,
    .ifLt 27 22 (.binary .sub 29 29 1) .nop,
    .ifLt 29 18 (.block [.binary .sub 28 18 1, .binary .sub 28 28 29,
      .binary .div 28 28 5, .binary .add 28 28 1]) .nop])))]

/-- Store one prefix and update the running count by quotient arithmetic. -/
def tabulatePartner : Code := .block [
  tripleAddress 24 21 22 23 3 9, .store 24 20, scheduledLengthWord,
  .binary .add 29 20 28, .ifLt 29 20 .reject .nop, .copy 20 29, .binary .add 23 23 1]

/-- Tabulate all prefix offsets for one oriented physical block, then store
its total width so that the reverse use can be placed after it. -/
def tabulateLeg : Code := .block [
  .copy 20 0, .copy 23 0, .whileLt 23 3 tabulatePartner,
  pairAddress 25 21 22 3 10, .store 25 20, .binary .add 22 22 1]

/-- The whole public cubic table; all traversal counters are held in the
fixed register bank and the only large objects are addressable arrays. -/
def offsetPass : Code := .block [
  .copy 21 0, .whileLt 21 3 (.block [
    .copy 22 0, .whileLt 22 3 tabulateLeg, .binary .add 21 21 1])]

/-- Compute the actual public schedule from interval descriptors, using the
two possible orientations of each physical block. -/
def scheduleTable : Code := .block [tableSetup, clearPairWidths, intervalPass, offsetPass]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISANatural

/-! # Natural address arithmetic on read-only signed team instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Integer results of the five unsigned address arithmetic operations. -/
def addressOp : BinaryOp → ℕ → ℕ → ℕ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | _, _, _ => 0

/-- Arithmetic bounds ensuring that the actual operation has its ordinary
natural value, including a nonzero divisor for division and remainder. -/
def addressOpFits (w : ℕ) : BinaryOp → ℕ → ℕ → Prop
  | .add, x, y => x + y < 2^w
  | .sub, x, y => y ≤ x
  | .mul, x, y => x * y < 2^w
  | .div, _, y | .mod, _, y => 0 < y
  | _, _, _ => False

/-- Natural interpretation of a loop-free read-only fragment. Its bounds
are checked separately by `Code.safeReadOnly`. -/
def Code.evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) : Code → (Reg → ℕ) → Reg → ℕ
  | .nop, s => s
  | .constant d v, s => Function.update s d v.val
  | .publicWord d i, s => Function.update s d (pub i)
  | .copy d i, s => Function.update s d (s i)
  | .binary op d x y, s => Function.update s d (addressOp op (s x) (s y))
  | .load d a, s => Function.update s d (mem (s a))
  | .seq a b, s => b.evalNat pub mem (a.evalNat pub mem s)
  | .ifLt x y a b, s => if s x < s y then a.evalNat pub mem s else b.evalNat pub mem s
  | .ifEq x y a b, s => if s x = s y then a.evalNat pub mem s else b.evalNat pub mem s
  | _, s => s

/-- Every arithmetic instruction reached by this fragment fits its word, every
divisor is positive, and the fragment uses only the address-calculation opcodes. -/
def Code.safeReadOnly (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Code → (Reg → ℕ) → Prop
  | .nop, _ | .publicWord .., _ | .load .., _ | .copy .., _ => True
  | .constant _ v, _ => v.val < 2^w
  | .binary op _ x y, s => addressOpFits w op (s x) (s y)
  | .seq a b, s => a.safeReadOnly w pub mem s ∧ b.safeReadOnly w pub mem (a.evalNat pub mem s)
  | .ifLt x y a b, s => if s x < s y then a.safeReadOnly w pub mem s else b.safeReadOnly w pub mem s
  | .ifEq x y a b, s => if s x = s y then a.safeReadOnly w pub mem s else b.safeReadOnly w pub mem s
  | _, _ => False

/-- Numeric readings of a finite word array. -/
def readings {ι : Type*} {w : ℕ} (s : ι → Word w) (i : ι) : ℕ := (s i).val

private theorem readings_update {ι : Type*} [DecidableEq ι] {w : ℕ}
    (s : ι → Word w) (i : ι) (v : Word w) :
    readings (Function.update s i v) = Function.update (readings s) i v.val := by
  funext j
  by_cases h : j = i <;> simp [readings, h]

private theorem eval_addressOp {w : ℕ} {op : BinaryOp} (x y : Word w)
    (h : addressOpFits w op x.val y.val) :
    (op.eval x y).val = addressOp op x.val y.val ∧ ¬ ((op = .div ∨ op = .mod) ∧ y = 0) := by
  cases op <;> simp_all [addressOpFits, addressOp, BinaryOp.eval]
  · exact Nat.mod_eq_of_lt h
  · exact Fin.sub_val_of_le h
  · exact Nat.mod_eq_of_lt h
  · exact ⟨Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt), fun he => by simp [he] at h⟩
  · exact ⟨Nat.mod_eq_of_lt ((Nat.mod_lt _ h).trans y.isLt), fun he => by simp [he] at h⟩

/-- Cost at the actual burst accounting rate of the paper. -/
abbrev traceCost {w : ℕ} (es : List (TeamRAM.Event w)) : ℕ :=
  VPVNP.RAMBuckets.cost (fun e : TeamRAM.Event w ↦ e.action.extra) es

/-- The unsigned, read-only straight-line evaluator executes on the physical bank
and true memory with at most one tick per code slot. Its returned word values
are exactly those of the unbounded interpretation. -/
theorem Code.runReadOnly {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧
      readings t = c.evalNat (readings pub) (readings m) (readings s) := by
  induction c generalizing s with
  | nop =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,rfl⟩
  | constant d v =>
    refine ⟨_,_,Runs.localStep m rfl rfl,le_rfl,?_⟩
    rw [readings_update]
    simp only [evalNat, Fin.val_ofNat, Nat.mod_eq_of_lt safe]
  | publicWord d i | copy d i =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,readings_update ..⟩
  | load d a => exact ⟨_,_,Runs.load pub macros d a s m,le_rfl,readings_update ..⟩
  | binary op d x y =>
    obtain ⟨hv,hn⟩ := eval_addressOp (s x) (s y) safe
    refine ⟨_,Function.update s d (op.eval (s x) (s y)),Runs.localStep m (by rfl) (by simp [Code.atom, hn]),le_rfl,?_⟩
    rw [readings_update, hv]
    rfl
  | seq a b iha ihb =>
    obtain ⟨es,t,r,hc,hr⟩ := iha s safe.1
    obtain ⟨fs,u,r',hc',hu⟩ := ihb t (hr ▸ safe.2)
    refine ⟨_,u,r.seq r',?_,?_⟩
    · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hc hc')
    · simpa only [Code.evalNat, ← hr] using hu
  | ifLt x y a b iha ihb =>
    by_cases guard : s x < s y
    · have hg : readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : ¬ readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | ifEq x y a b iha ihb =>
    by_cases guard : s x = s y
    · have hg : readings s x = readings s y := congrArg Fin.val guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : readings s x ≠ readings s y := fun he => guard (Fin.ext he)
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | _ => exact safe.elim

/-- A read-only calculation changes none of the registers below a given boundary. -/
def Code.protects (lo : ℕ) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (lo ≤ d.val)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.protects lo && b.protects lo
  | _ => true

/-- Protected register values survive address evaluation, independently of all
the loaded words and the path of the conditionals. -/
theorem Code.evalNat_protected (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    {lo : ℕ} (hc : c.protects lo = true) (i : Reg) (hi : i.val < lo) :
    c.evalNat pub mem s i = s i := by
  induction c generalizing s with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha s ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.evalNat]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    have hd : lo ≤ d.val := of_decide_eq_true hc
    exact Function.update_of_ne (fun he => by subst i; omega) ..
  | _ => rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMFrame

/-! # Register and memory effects of the fixed residue-reader loop bodies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

variable {w : ℕ}

/-- All recorded signs are positive, with exactly the given sequence of
binary choices and the given number of ticks. -/
def TraceOK (es : List (TeamRAM.Event w)) (bits : List Bool) (ticks : ℕ) : Prop :=
  es.length = ticks ∧ es.flatMap TeamRAM.Event.choices = bits ∧ ∀ e ∈ es, e.sign = .plus

/-- Combining two fragments concatenates choices and adds ticks. -/
theorem TraceOK.append {es fs : List (TeamRAM.Event w)} {bs cs : List Bool} {k l : ℕ}
    (h : TraceOK es bs k) (j : TraceOK fs cs l) : TraceOK (es ++ fs) (bs ++ cs) (k+l) := by
  rcases h with ⟨he,hb,hs⟩
  rcases j with ⟨je,jb,js⟩
  exact ⟨by simp [he,je], by simp [hb,jb], fun e h => (List.mem_append.mp h).elim (hs e) (js e)⟩

/-- An ordinary branch test contributes one tick and no guess. -/
theorem TraceOK.cons_tick {es : List (TeamRAM.Event w)} {bs : List Bool} {k : ℕ}
    (h : TraceOK es bs k) : TraceOK (tick w :: es) bs (k+1) := by
  rcases h with ⟨he,hb,hs⟩
  exact ⟨by simp [he], by simp [tick, hb], by simp [tick]; exact hs⟩

/-- Embed a natural address or counter into the current machine width. -/
def word (w n : ℕ) : Word w := Fin.ofNat _ n

@[simp] theorem word_zero (w : ℕ) : word w 0 = 0 := rfl

@[simp] theorem word_one (w : ℕ) : word w 1 = 1 := rfl

@[simp] theorem word_two (w : ℕ) : word w 2 = 2 := rfl

@[simp] theorem word_add (w i j : ℕ) : word w (i+j) = word w i + word w j := Fin.ext (Nat.add_mod ..)

theorem word_val (w n : ℕ) (h : n < 2^w) : (word w n).val = n := Nat.mod_eq_of_lt h

/-- The six externally supplied registers of the reader. -/
structure Frame where
  /-- Number of Boolean gates. -/
  gates : ℕ
  /-- Number of private binary guesses. -/
  guesses : ℕ
  /-- Address of the first three-word gate record. -/
  advice : ℕ
  /-- Address of the constant zero, at the start of the valuation bank. -/
  base : ℕ
  /-- Absolute address selected as output. -/
  output : ℕ
  /-- Number of query bits before the private guesses. -/
  query : ℕ

/-- The input frame is installed in the agreed register bank. -/
def Frame.loaded (d : Frame) (s : Bank w) : Prop :=
  s 32 = word w d.gates ∧ s 33 = word w d.guesses ∧ s 34 = word w d.advice ∧ s 35 = word w d.base ∧ s 36 = word w d.output ∧
    s 37 = word w d.query

/-- The invariant common to both loops: operand registers and scratch constants. -/
def Frame.stable (d : Frame) (s : Bank w) : Prop := d.loaded s ∧ s 38 = 1 ∧ s 39 = 0

/-- The valuation bank precedes the advice bank, and the end sentinel for the
last three-word record fits in a word. -/
def Frame.fits (d : Frame) (w : ℕ) : Prop :=
  gateBase d.base d.query d.guesses + d.gates ≤ d.advice ∧ d.advice + 3 * d.gates < 2^w

/-- The six setup instructions put the first guess address and the zero
counter into their live registers. -/
theorem setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s) :
    let e := effect false s m setup
    d.stable e.bank ∧ e.bank 40 = word w (d.base + 2 + d.query) ∧ e.bank 41 = 0 ∧
      e.mem = m ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  simp [setup, Code.block, effect, Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
    TraceOK, tick, h₀,h₁,h₂,h₃,h₄,h₅]; rfl

/-- Guess body writes one raw bit at the current cursor and increments both
counters. Its branch takes five ticks for either bit value. -/
theorem guess_effect (d : Frame) (s : Bank w) (m : Memory w) (b : Bool) (hs : d.stable s)
    (cursor i : ℕ) (hc : s 40 = word w cursor) (hi : s 41 = word w i) (hfit : cursor < 2^w) :
    let e := effect b s m guessBody
    d.stable e.bank ∧ e.bank 40 = word w (cursor + 1) ∧ e.bank 41 = word w (i + 1) ∧
      e.mem = Function.update m cursor (wordBit w b) ∧ TraceOK e.trace [b] 5 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩, h₆, h₇⟩
  cases b <;>
    simp [guessBody, Code.block, effect, Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
      TraceOK, tick, choiceTick, wordBit, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,hi, word_val _ _ hfit]; rfl

/-- The three actual shared words at a gate's instruction pointer. -/
def Row.atAddress (r : Row) (m : Memory w) (ip : ℕ) : Prop :=
  m ip = word w r.left ∧ m (ip + 1) = word w r.right ∧ m (ip + 2) = wordBit w r.invert

/-- Word-level implementation of a row using its three advised operands and
the two indirectly addressed values. -/
theorem gate_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (cursor i ip : ℕ) (hc : s 40 = word w cursor) (hi : s 41 = word w i) (hp : s 42 = word w ip)
    (r : Row) (hr : r.atAddress m ip) (hl : r.left < 2^w) (hright : r.right < 2^w)
    (hfit : cursor < 2^w) (hip : ip + 2 < 2^w) :
    let e := effect false s m gateBody
    d.stable e.bank ∧ e.bank 40 = word w (cursor + 1) ∧ e.bank 41 = word w (i + 1) ∧
      e.bank 42 = word w (ip + 3) ∧ e.mem = Function.update m cursor (r.value m) ∧
      TraceOK e.trace [] 13 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩, h₆, h₇⟩
  rcases hr with ⟨hr₀,hr₁,hr₂⟩
  have ip₀ : ip < 2^w := by omega
  have ip₁ : ip+1 < 2^w := by omega
  have hstep (j : ℕ) : word w j + 1 = word w (j+1) := (word_add w j 1).symm
  simp only [gateBody, Code.block, effect]
  simp [Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
    TraceOK, tick, Row.value, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,hi,hp,
    hstep, -word_add, word_val _ _ hfit, word_val _ _ hip, word_val _ _ ip₀, word_val _ _ ip₁,
    word_val _ _ hl, word_val _ _ hright, hr₀,hr₁,hr₂, Nat.add_assoc]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionISA

/-!
# Physical transmissions and local wire guesses

For each seven-word range the evaluator skips unrelated teams before scanning its bits.
The origin of a remote delivery compares the physical link to its own data. The receiver
reads its corresponding endpoint. A local shared wire chooses a bit once and writes that
bit to both consumers. Registers 0 through 16 carry the persistent range state, and the
fixed endpoint-address routine occupies the upper register bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

namespace Transmission

/-- Initialization of the local team, constants, range and prefix-directory cursors. -/
def setup : Code := .block [
  readFrame 0 27 28 0, .constant 1 1, .constant 2 0, readFrame 3 27 28 12,
  readFrame 4 27 28 13, .copy 5 2, readFrame 6 27 28 20]

/-- Load a directory word and advance the cursor by one. -/
def popWord (dst cursor : Reg) : Code := .seq (.load dst cursor) (.binary .add cursor cursor 1)

/-- The seven directory fields are kind, both teams, length, source, and two destinations.
The eighth word in the separate directory is this range's ordinal within its team pair. -/
def loadRange : Code := .block [
  popWord 8 3, popWord 9 3, popWord 10 3, popWord 11 3,
  popWord 12 3, popWord 13 3, popWord 14 3, popWord 15 6, .copy 16 2]

/-- Place the current bit at the same offset in one of the cell input arrays. -/
def writeBit (dest : Reg) : Code := .seq (.binary .add 17 dest 16) (.store 17 19)

/-- Fetch the origin's actual literal or prepared substituted pin bit. -/
def sourceBit : Code := .seq (.binary .add 17 12 16) (.load 19 17)

/-- Locally shared variables are unconstrained by physical links. Guess once, then fill both
slots from the same register. -/
def localShared : Code := .block [
  .choose (.copy 19 1) (.copy 19 2), writeBit 13, writeBit 14]

/-- When the delivery's two teams coincide, read the source directly. -/
def localData : Code := .seq sourceBit (writeBit 14)

/-- Call the physical address calculation for this range's current bit. -/
def endpoint (peer : Reg) : Code := .block [
  .copy 30 peer, .binary .add 31 15 16, endpointAddress]

/-- Copy a bit of the actual physical endpoint to a local consumer. -/
def receive (peer dest : Reg) : Code := .block [endpoint peer, .load 19 48, writeBit dest]

/-- A remote origin checks its data against the value supplied on the actual link. -/
def send : Code := .block [endpoint 10, .load 20 48, sourceBit, .ifEq 19 20 .nop .reject]

/-- Scan a range once, terminating after its declared number of bits. -/
def scan (bit : Code) : Code :=
  .whileLt 16 11 (.seq bit (.binary .add 16 16 1))

/-- A shared range uses two local slots, or one slot at each of two remote endpoints. -/
def shared : Code :=
  .ifEq 0 9 (.ifEq 9 10 (scan localShared) (scan (receive 10 13)))
    (.ifEq 0 10 (scan (receive 9 14)) .nop)

/-- A data range uses a source bit on team A and a single destination on team B. -/
def delivery : Code :=
  .ifEq 0 9 (.ifEq 9 10 (scan localData) (scan send))
    (.ifEq 0 10 (scan (receive 9 14)) .nop)

/-- Dispatch one decoded range, rejecting a malformed type tag. -/
def dispatch : Code := .ifEq 8 2 shared (.ifEq 8 1 delivery .reject)

/-- Load, process, and advance one public range descriptor. -/
def step : Code := .block [loadRange, dispatch, .binary .add 5 5 1]

end Transmission

/-- The fixed ISA program which handles every data and shared-wire range on one team. -/
def transmitRanges : Code := .seq Transmission.setup (.whileLt 5 4 Transmission.step)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyRows

/-! # Chronology of the interleaved physical team rows

Each real sorter block starts with the local literal and exterior input, followed by
that processor's successive ordinary and burst probes. The complete rows are a
permutation of the logical chronology, with every physical phase and payload fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamEventRecords
open BurstRAM (Word Memory)
open TeamProbeEmit (widen widenRecord)
variable {w r : ℕ}

/-- Charged time offset of a real site's first instruction, before adding the initial tick. -/
def blockOffset (blocks : Fin r → List (Event w)) (j : Fin r) : ℕ :=
  RAMBuckets.cost (fun e => e.action.extra) ((List.ofFn blocks).take j.val).flatten

/-- Typed slots appended by the real instruction interpreter. -/
abbrev historySlots {w : ℕ} := @TeamEventRecords.historySlots w

/-- Local chronological four-word fields in the real buffer's interleaved order. -/
def rowFields (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) (j : Fin r) :
    List (TeamRecords.Record (Word (w+1))) :=
  TeamTapeInputEmit.probes (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    (historyFields (1+blockOffset blocks j) (blocks j)).map widenRecord

/-- Typed slots entering the real processor's final memory pass. -/
def realRows (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) (j : Fin r) :
    List (WordRecord (w+1)) :=
  TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    historySlots (1+blockOffset blocks j) (blocks j)

/-- Logical chronology, with all initializations preceding the whole block trace. -/
def chronology (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    List (TeamRecords.Record (Word (w+1))) :=
  TeamTapeInputEmit.probes (w+1) 0 (List.ofFn input).flatten ++
    (historyFields 1 (List.ofFn blocks).flatten).map widenRecord

private theorem probes_append (k a : ℕ) (xs ys : List Bool) :
    TeamTapeInputEmit.probes k a (xs++ys) = TeamTapeInputEmit.probes k a xs ++
      TeamTapeInputEmit.probes k (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [TeamTapeInputEmit.probes]
  | cons x xs ih =>
    simp only [List.cons_append,TeamTapeInputEmit.probes,ih,List.length_cons]
    rw [show a+1+xs.length = a+(xs.length+1) by omega]

private theorem flatten_input (k a : ℕ) (input : Fin r → List Bool) :
    (List.ofFn fun j => TeamTapeInputEmit.probes k (a+TeamTapeInputEmit.rowStart input j) (input j)).flatten =
      TeamTapeInputEmit.probes k a (List.ofFn input).flatten := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, probes_append]
    simp only [TeamTapeInputEmit.rowStart, Fin.val_zero, List.take_zero, List.flatten_nil, List.length_nil, Nat.add_zero]
    congr 1
    rw [← ih (a+(input 0).length) (fun i => input i.succ)]
    simp [TeamTapeInputEmit.rowStart,List.ofFn_succ,Nat.add_assoc]

private theorem flatten_blocks (t : ℕ) (blocks : Fin r → List (Event w)) :
    (List.ofFn fun j => historyFields (t+blockOffset blocks j) (blocks j)).flatten =
      historyFields t (List.ofFn blocks).flatten := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, history_append]
    simp only [blockOffset,Fin.val_zero,List.take_zero,List.flatten_nil,RAMBuckets.cost,Nat.add_zero]
    congr 1
    rw [← ih (t+RAMBuckets.cost (fun e => e.action.extra) (blocks 0)) (fun i => blocks i.succ)]
    simp [blockOffset,List.ofFn_succ,Nat.add_assoc]

private theorem interleave {α : Type*} (xs ys : Fin r → List α) :
    ((List.ofFn xs).flatten++(List.ofFn ys).flatten).Perm
      (List.ofFn fun j => xs j++ys j).flatten := by
  have h := List.flatMap_append_perm (List.ofFn (id : Fin r → Fin r)) xs ys
  simpa only [List.flatMap_def,List.map_ofFn,Function.comp_id,Function.comp_def,id_eq] using h

/-- Reading all real rows changes only the placement of the time-zero records. -/
theorem chronology_perm (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    (chronology input blocks).Perm (List.ofFn (rowFields input blocks)).flatten := by
  have init := flatten_input (w+1) 0 input
  simp only [Nat.zero_add] at init
  have events := congrArg (List.map (TeamProbeEmit.widenRecord (w := w))) (flatten_blocks 1 blocks)
  simp only [List.map_flatten,List.map_ofFn,Function.comp_def] at events
  unfold chronology
  rw [← init,←events]
  exact interleave _ _

private theorem physicalSlots_decode (t : ℕ) (e : Event w)
    (hf : ∀ z ∈ (eventFields t e).map widenRecord, TeamTapeSorting.ProbeFits z) :
    (physicalSlots t e).map WordRecord.record = physicalFields t e := by
  have he := TeamTapeSorting.packRow_decode ((eventFields t e).map widenRecord) hf
  rw [physicalSlots_of_decode t e _ he]
  exact he

/-- The actual bit-level block emission decodes to all and only its widened logical fields. -/
theorem historySlots_decode (t : ℕ) (es : List (Event w))
    (hf : ∀ z ∈ (historyFields t es).map widenRecord, TeamTapeSorting.ProbeFits z) :
    (historySlots t es).map WordRecord.record =
      ((historyFields t es).map widenRecord).flatMap TeamRecords.pair := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historySlots,TeamEventRecords.historySlots,historyFields,List.map_append,List.flatMap_append]
    have hs := physicalSlots_decode t e (fun z hz => hf z (by simpa [historyFields] using Or.inl hz))
    have ht := ih (t+(1+e.action.extra)) (fun z hz => hf z (by simpa [historyFields] using Or.inr hz))
    rw [hs,ht,physicalFields]

/-- Under the word bounds each real processor's typed buffer is exactly the canonical
pair encoding of its interleaved row. -/
theorem realRows_eq_packRow (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (size : 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ z ∈ rowFields input blocks j, TeamTapeSorting.ProbeFits z) :
    realRows input blocks j = TeamTapeSorting.packRow (rowFields input blocks j) hf := by
  apply (List.map_injective_iff.mpr WordRecord.record_injective)
  rw [TeamTapeSorting.packRow_decode,realRows,List.map_append,TeamTapeInputEmit.records_decode _ size,
    historySlots_decode _ _ (fun z hz => hf z (List.mem_append_right _ hz))]
  simp only [rowFields,List.flatMap_append]

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FinitePrivateCall

/-! # The finite-field private tape call in the team RAM

Use a single elementary bit-stack program for input loading, class selection,
native tape simulation and cleanup. The input words may have arbitrary contents.
The overhead for selecting a return class is bounded by the size of the fixed field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] {Q Γ : Type} {m g : ℕ}

/-- The ordinary private verifier of one numbered output class. -/
noncomputable def classCode (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (weight : Return Q Γ F m) (start : Q) (v : Fin (Fintype.card F)) :=
  TeamPrivateCompiler.code a digit i (selectTable P weight ((Fintype.equivFin F).symm v)) start

/-- The literal stack-level field-output call, including guessing the return class. -/
noncomputable def call (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (weight : Return Q Γ F m) (start : Q) :
    StackCode (TeamPrivateInput.NativePort m g) (State (Fintype.card F) (TeamPrivateCompiler.Control Q m g)) :=
  code (classCode a digit i P weight start) (.load .start)

/-- The selected field element multiplies the verified path weight at the terminal state. -/
noncomputable def callOutput : State (Fintype.card F) (TeamPrivateCompiler.Control Q m g) → F :=
  output (fun v q => if TeamPrivateCompiler.negative q then -(Fintype.equivFin F).symm v else (Fintype.equivFin F).symm v)

/-- At the concrete loading, simulation and selection budget, the compiled call returns
exactly the sum of the original field-valued multitape paths. -/
theorem call_value (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (weight : Return Q Γ F m) (start : Q) (bs : List Bool) (f ticks : ℕ)
    (stop : TapeStops P a.blank f start (input a.blank digit i bs))
    (fits : TeamPrivateInput.steps g bs + budget f (tracks a (input a.blank digit i bs)) +
      Fintype.card F ≤ ticks) :
    FieldStack.paths (call a digit i P weight start) callOutput ticks (.select (Fin.last _))
      (TeamPrivateInput.initial bs) = tapeValue P a.blank weight f start (input a.blank digit i bs) := by
  let bound := TeamPrivateInput.steps g bs + budget f (tracks a (input a.blank digit i bs))
  let val (j : Fin (Fintype.card F)) : F :=
    (tapePaths (selectTable P weight ((Fintype.equivFin F).symm j)) a.blank f start (input a.blank digit i bs) : F) *
      (Fintype.equivFin F).symm j
  have he (j) (t : ℕ) (ht : bound ≤ t) :
      FieldStack.paths (classCode a digit i P weight start j)
        (fun q => if TeamPrivateCompiler.negative q then -(Fintype.equivFin F).symm j else (Fintype.equivFin F).symm j)
        t (.load .start) (TeamPrivateInput.initial bs) = val j := by
    rw [signed_scalar]
    have hs := (stops_iff P a.blank weight f start (input a.blank digit i bs) ((Fintype.equivFin F).symm j)).mpr stop
    unfold classCode val
    rw [(input_value a digit i (selectTable P weight ((Fintype.equivFin F).symm j)) start bs f hs t ht).2]
  calc
    _ = ∑ j, val j := selection_value _ _ _ _ val bound he (Fintype.card F) le_rfl ticks fits
    _ = _ := by rw [tapeValue_eq_select]; exact (Fintype.equivFin F).symm.sum_comp (fun v => (tapePaths (selectTable P weight v) a.blank f start (input a.blank digit i bs) : F) * v)

end FieldSelect

end BorderVNP
end Computability
end OAI

end
