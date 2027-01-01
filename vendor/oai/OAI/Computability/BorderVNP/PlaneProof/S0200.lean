module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0191
public import OAI.Computability.BorderVNP.PlaneProof.S0182
public import OAI.Computability.BorderVNP.PlaneProof.S0192
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0183
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0117

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionSiteLiteral

/-! # The physical literal of the signed processor, including distributed RAM advice -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff
open Wires

variable {k reg w r : ℕ}

/-- Prefix consumed after the four startup fields. At the first real processor the
canonical initial frame is supplied by the literal itself. The routing metadata follows. -/
def sitePrefix (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) : List Bool :=
  TeamPublicWords.bytes (TeamSite.Layout.parameters pub H limit burst) ++
    [decide (j.val = 0), decide (j.val+1 = r)] ++
    (if j.val = 0 then start.bits else []) ++
    TeamTapeInputRoute.metadataBits n e (w+1) (primary j) (secondary j)

/-- A single public length suffices for all site prefixes, including the optional
initial frame and both possible virtual indices. -/
def prefixCapacity (r k reg w n : ℕ) : ℕ :=
  (k+8)*w + 2 + frameWidth reg w + (2*Nat.clog 2 (n+1)+1) + 2*(2*Nat.clog 2 r+1)+1

/-- The optional frame and optional secondary row each fit in their declared reservation. -/
theorem sitePrefix_length_le (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) :
    (sitePrefix pub H limit burst start j e n).length ≤ prefixCapacity r k reg w n := by
  cases h : secondary j <;> by_cases hj : j.val = 0 <;>
    simp [sitePrefix, prefixCapacity, TeamPublicWords.bytes_length, frameWidth,
      TeamTapeInputRoute.metadataBits, TeamTapeInputRoute.sizeBits, TeamTapeInputRoute.secondId,
      TeamTapeInput.digits, Evaluator.InputBank.length_fieldBits, h, hj, Frame.bits_length] <;> omega

/-- Every processor puts its independent advice bit at the same literal offset, after
all startup data. Remaining arbitrary literal bits follow this designated position. -/
def payload {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) : List Bool :=
  let pref := sitePrefix pub H limit burst start j e n
  pref ++ List.replicate (prefixCapacity r k reg w n - pref.length) false ++ [advice] ++ List.ofFn free

/-- The bit reservation and arbitrary free suffix give one common literal width. -/
theorem payload_length {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    (payload pub H limit burst start j e n advice free).length = prefixCapacity r k reg w n+1+a := by
  have h := sitePrefix_length_le pub H limit burst start j e n
  simp [payload]
  omega

/-- The fixed literal position contains the chosen advice bit even when the site
omits one or both of the optional metadata fields. -/
theorem payload_advice {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    (payload pub H limit burst start j e n advice free)[prefixCapacity r k reg w n]? = some advice := by
  let pref := sitePrefix pub H limit burst start j e n
  let cap := prefixCapacity r k reg w n
  have hl : (pref ++ List.replicate (cap-pref.length) false).length = cap := by
    have h := sitePrefix_length_le pub H limit burst start j e n
    simp [cap,pref]; omega
  change (((pref ++ List.replicate (cap-pref.length) false) ++ [advice]) ++ List.ofFn free)[cap]? = _
  rw [List.append_assoc, List.getElem?_append_right hl.le, hl, Nat.sub_self]
  rfl

/-- The exactly sized input to the four-field constructor `entryWiring`. -/
def payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    Fin (prefixCapacity r k reg w n+1+a) → Bool :=
  fun i => (payload pub H limit burst start j e n advice free)[i.val]'(by rw [payload_length]; exact i.isLt)

/-- Reading the pinned site-specific fields as one finite bit array recovers their original order. -/
theorem ofFn_payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    List.ofFn (payloadBits pub H limit burst start j e n advice free) =
      payload pub H limit burst start j e n advice free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, payload_length]
  · intros; simp [payloadBits]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyPaths

/-! # Weight-preserving bijection between genuine native paths and team histories

A raw history stores the individual physical interior bit assignment and the full
choice-labeled events at each processor. Its flattening is the original native path.
Genuine zero paths are included in the first bijection. Restricting both sides to
nonzero weight gives the indexing needed for the accepting-leaf contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamRAM TeamContraction TeamTapeHandoff
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- Fixed data and word bounds for the physical team implementing a particular RAM. -/
structure Setup (teams w p r k a e : ℕ) where
  /-- The signed instruction table. -/
  program : TeamOpcode.Program p r k a
  /-- Shared public input words. -/
  pub : Fin k → Word w
  /-- Native routines called at the private instructions. -/
  lib : TeamOpcode.Macros w a
  /-- Initial finite-PC control. -/
  start : TeamOpcode.State w p r
  /-- Per-processor charged tick bound. -/
  block : Word w
  /-- Whole-team charged tick bound. -/
  limit : Word w
  /-- Largest admitted consecutive read. -/
  cap : Word w
  /-- Maximum native choice bits at each instruction. -/
  privateClock : ℕ
  /-- Real local memory portions initialized by the processor input parser. -/
  input : Fin teams → List Bool
  /-- Positive processor count. -/
  positive : 0 < teams
  /-- Each finite PC is representable in the transmitted frame. -/
  pcs : p ≤ 2^w
  /-- Sufficient width for physical tags and phase bits. -/
  width : 2 ≤ w+1
  /-- Global sorter indices fit the physical width. -/
  sorter : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)
  /-- All header addresses fit the logical width. -/
  header : (List.ofFn input).flatten.length ≤ 2^w
  /-- Input prefix bound per real processor. -/
  localInput : ∀ j, (input j).length ≤ 3*block.val
  /-- Doubling each logical record fits the physical array. -/
  rowCapacity : 2*block.val ≤ 2^e
  /-- Global ticks fit after allowing idle suffixes at handoff. -/
  schedule : limit.val ≤ teams*(block.val-cap.val)

namespace Setup

variable (g : Setup teams w p r k a e)

/-- Native RAM and its complete initialized input on the same physical layout. -/
def machine : MachineInput w (TeamOpcode.State w p r) :=
  ⟨g.program.fetch g.pub g.lib,g.start,(List.ofFn g.input).flatten.length,
    TeamTapeInputEmit.headerWord w (List.ofFn g.input).flatten⟩

/-- Native accepting paths under the charged, burst and private path bounds. -/
abbrev Paths := NativePath g.machine g.limit.val g.cap.val g.privateClock

/-- The complete semantic histories with an actual interior assignment and all the
physically imposed native resource bounds. -/
abbrev Histories := {z : RawHistory teams r w e //
  let es := (List.ofFn z.blocks).flatten
  z.Valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.width g.sorter es (es.map Event.choices) ∧
    Within g.limit.val g.cap.val g.privateClock es}

private theorem unique_raw (path : g.Paths) : ∃! z : RawHistory teams r w e,
    z.Valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.width g.sorter path.val
      (path.val.map Event.choices) :=
  (execute_iff_unique_rawHistory g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.positive g.pcs
    g.width g.sorter g.header g.localInput g.rowCapacity _ _ path.property.2.length path.property.2.cost
    (path.property.2.cost.trans g.schedule)).mp path.property.1

private def recover (z : g.Histories) : g.Paths := by
  refine ⟨(List.ofFn z.val.blocks).flatten,?_,z.property.2⟩
  have ok := z.property.1
  have within := z.property.2
  exact (z.val.execute_of_valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.positive g.pcs g.width
    g.sorter g.header g.localInput g.rowCapacity _ _ within.length within.cost ok).1

private noncomputable def expand (path : g.Paths) : g.Histories := by
  let z := (g.unique_raw path).exists.choose
  have ok := (g.unique_raw path).exists.choose_spec
  have eq : (List.ofFn z.blocks).flatten = path.val := ok.1.1
  exact ⟨z,eq ▸ ⟨ok,path.property.2⟩⟩

/-- The native path and its unique bit-level shared history are mutually inverse.
The inverse reads the actual chronological list from the local blocks. -/
noncomputable def rawEquivNative : g.Histories ≃ g.Paths where
  toFun := g.recover
  invFun := g.expand
  left_inv z := by
    apply Subtype.ext
    exact (g.unique_raw (g.recover z)).unique (g.unique_raw (g.recover z)).exists.choose_spec z.property.1
  right_inv path := Subtype.ext (g.unique_raw path).exists.choose_spec.1.1

/-- The inverse's native event list is literally the processor-block flattening. -/
theorem rawEquivNative_events (z : g.Histories) : (g.rawEquivNative z).val = (List.ofFn z.val.blocks).flatten := rfl

/-- Signed products agree on every path, including a valid zero-weight history. -/
theorem rawEquivNative_weight (z : g.Histories) : z.val.weight = pathWeight (g.rawEquivNative z).val :=
  z.val.weight_eq

/-- Real raw histories corresponding to accepting nonzero leaves. -/
abbrev NonzeroHistories := { z : g.Histories // z.val.weight ≠ 0 }

/-- Restrict the complete path bijection to the nonzero leaves observed by the signed
universal machine. -/
noncomputable def nonzeroEquiv : g.NonzeroHistories ≃ NonzeroPath g.machine g.limit.val g.cap.val g.privateClock :=
  g.rawEquivNative.subtypeEquiv (fun z => by rw [g.rawEquivNative_weight z])

/-- Sum of weights over the actual native-equivalent finite set of interior assignments
and complete local event paths. -/
noncomputable def rawValue : ℤ :=
  letI : Fintype g.Paths := Fintype.ofFinite g.Paths
  letI : Fintype g.Histories := Fintype.ofEquiv g.Paths g.rawEquivNative.symm
  ∑ z : g.Histories, z.val.weight

/-- The finite sum over physical interior histories is exactly the paper's native
signed path value on the real initialized input. -/
theorem rawValue_eq_native : g.rawValue = nativeValue g.machine g.limit.val g.cap.val g.privateClock := by
  classical
  let : Fintype g.Paths := Fintype.ofFinite g.Paths
  let : Fintype g.Histories := Fintype.ofEquiv g.Paths g.rawEquivNative.symm
  unfold rawValue nativeValue
  exact Finset.sum_equiv g.rawEquivNative (by simp) (fun z _ => g.rawEquivNative_weight z)

end Setup
end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorWeightPrivate

/-! # Accumulated field products along native private paths

All choices of a bounded native path replay on the same input and at the
original elementary clock. Its sole field update occurs at the native halt,
before the private workspace is cleared.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP.RAMTape TeamSite TeamPrivateTape TeamPrivateFragment
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0078 (ambient)

variable {Q Γ : Type} {m g d : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Decode the arbitrary field value on the synchronized native bit tracks. -/
def trackReturn (T : Table Q d) (w : Q → (Fin d → Bool) → Bool → F) :
    ℕ → Q → (Fin d → Track) → List Bool → Option F
  | 0, _, _, _ => none
  | f+1, q, ts, bs => match T q (heads ts) with
    | .halt ok neg => if ok && bs.isEmpty then some (w q (heads ts) neg) else none
    | .one c => trackReturn T w f c.next (c.apply ts) bs
    | .two l h => match bs with
      | [] => none
      | b :: tail => let c := if b then h else l; trackReturn T w f c.next (c.apply ts) tail

omit [Field F] [Fintype F] in
/-- The field-valued native observation is the same on symbol tapes and their synchronized tracks. -/
theorem trackReturn_eq (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m)
    (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    trackReturn (trackTable M.alphabet M.table) (fun q h b => w q (symbols M.alphabet h) b)
      f q (tracks M.alphabet ts) bs =
      FieldSelect.nativeReturn M.table M.alphabet.blank w f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    have sym := symbols_tracks M.alphabet ts
    change (fun i : Fin m => M.alphabet.read (fun j => heads (tracks M.alphabet ts) (finProdFinEquiv (i,j)))) =
      (fun i => (ts i).head) at sym
    cases h : M.table q (fun i => (ts i).head) with
    | halt ok sg => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,symbols_tracks]
    | one c => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,tracks_apply]; exact ih ..
    | two l r =>
      cases bs with
      | nil => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h]
      | cons b bs =>
        cases b <;> simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,Bool.false_eq_true,
          ite_false,ite_true,tracks_apply] <;> exact ih ..

/-- The adjustment applied at the unique native terminal. A native rejection
keeps the field accumulator while the original signed validator records rejection. -/
def adjustment (out : Option Bool) (ret : Option F) : F :=
  match out,ret with
  | some sg, some v => signed sg v
  | _, _ => 1

theorem ready_run (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m)
    {n q t bs out u} (h : Run (trackTable M.alphabet M.table) n q t bs out u) (fuel : ℕ) (hf : n < fuel)
    (acc : F) (suffix : List Bool) :
    let ret := trackReturn (trackTable M.alphabet M.table) (fun q h b => w q (symbols M.alphabet h) b) fuel q t bs
    StackRuns (replay (privateCode M w)) (n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u))
      ((.run (.inl (.ready q (heads t))),Fintype.equivFin F acc),bs++suffix) (ambient t)
      ((.result out,Fintype.equivFin F (acc * adjustment out ret)),suffix) (fun _ => []) := by
  induction h generalizing fuel with
  | @stop q t ok sg op =>
    cases fuel with
    | zero => omega
    | succ f =>
      let out := if ok then some sg else none
      let delta := if ok then signed sg (w q (symbols M.alphabet (heads t)) sg) else 1
      have row : privateCode M w (.run (.inl (.ready q (heads t))),Fintype.equivFin F acc) =
          .goto (.run (.inr (out,(TeamPrivateCleanup.all (Port (m*g))).body.entry)),Fintype.equivFin F (acc*delta)) := by
        cases ok <;> simp [privateCode,FieldStack.productCode,privateFactor,TeamPrivateCompiler.code,
          TeamPrivateFragment.rows,TeamPrivateTape.code,TeamPrivateTape.negative,op,delta,out,StackOp.rename]
      have r := replay_segment (cleanup M w out t (acc*delta)) suffix
      have first := StackRuns.cons (StackStep.goto (q := ((.run (.inl (.ready q (heads t))),Fintype.equivFin F acc),suffix)) (by simp [replay,row])) r
      cases ok <;> simpa only [trackReturn,op,adjustment,Bool.false_and,Bool.true_and,List.isEmpty_nil,
        Bool.false_eq_true,ite_false,ite_true,Nat.zero_mul,Nat.zero_add,List.nil_append,Nat.add_comm 1,
        delta,out,mul_one] using first
  | @one q t c n bs out u op _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have row : privateCode M w (.run (.inl (.ready q (heads t))),Fintype.equivFin F acc) =
          .goto (.run (.inl (.sweep c 0 (heads t))),Fintype.equivFin F acc) := by
        simp [privateCode,FieldStack.productCode,privateFactor,TeamPrivateCompiler.code,TeamPrivateFragment.rows,
          TeamPrivateTape.code,op,StackOp.rename]
      have tail := (replay_segment (sweep M w c t acc) (bs++suffix)).trans (ih f (by omega))
      rw [show (n+1)*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u) =
        ((2*(m*g)+1)+(n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))+1 by ring]
      simpa only [trackReturn,op] using StackRuns.cons (StackStep.goto (by simp [replay,row])) tail
  | @two q t l r n bs out u b op _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      let c := if b then r else l
      have row : privateCode M w (.run (.inl (.ready q (heads t))),Fintype.equivFin F acc) =
          .choose (.run (.inl (.sweep l 0 (heads t))),Fintype.equivFin F acc)
            (.run (.inl (.sweep r 0 (heads t))),Fintype.equivFin F acc) := by
        simp [privateCode,FieldStack.productCode,privateFactor,TeamPrivateCompiler.code,TeamPrivateFragment.rows,
          TeamPrivateTape.code,op,StackOp.rename]
      have tail := (replay_segment (sweep M w c t acc) (bs++suffix)).trans (ih f (by omega))
      rw [show (n+1)*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u) =
        ((2*(m*g)+1)+(n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))+1 by ring]
      simp only [trackReturn,op]
      apply StackRuns.cons _ tail
      apply StackStep.goto
      cases b <;> simp [replay,row,c]

/-- The entire field-instrumented private execution starts at raw input and ends
with cleared stacks. It has the same clock and consumes precisely the same bits
as the native private path, with its real symbol-level value in the accumulator. -/
theorem private_run (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (raw : List Bool)
    {n choices out u} (h : Run (trackTable M.alphabet M.table) n M.start
      (tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape raw)) choices out u)
    (fuel : ℕ) (hf : n < fuel) (acc : F) (suffix : List Bool) :
    let ret := FieldSelect.nativeReturn M.table M.alphabet.blank w fuel M.start
      (input M.alphabet.blank M.digit M.inputTape raw) choices
    StackRuns (replay (privateCode M w))
      (TeamPrivateInput.steps g raw + (n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))
      ((.load .start,Fintype.equivFin F acc),choices++suffix) (TeamPrivateInput.initial raw)
      ((.result out,Fintype.equivFin F (acc * adjustment out ret)),suffix) (fun _ => []) := by
  have hrun := ready_run M w h fuel hf acc suffix
  dsimp only at hrun ⊢
  rw [trackReturn_eq] at hrun
  exact (replay_segment (load M w raw acc) (choices++suffix)).trans hrun

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorEntry

/-! # Running the input and parameter loaders on the full processor

The first phase reads the raw input stack and emits time-zero records into the shared
sort buffer. The next phase measures the retained address word and consumes the
contiguous RAM operands and clock parameters from the literal. Its return preserves
the input parser's other stacks and the entire incident stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor
open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g d w : ℕ}

private theorem entry_injective : Function.Injective (entry (r := r) (k := k) (d := d)) := by
  intro i j e
  cases e
  rfl

private theorem initial_installed (raw : List Bool) :
    installStacks (entry (r := r) (k := k) (d := d)) (fun _ => [])
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) = StackCompiler.labeledInput input raw := by
  funext p
  by_cases hi : ∃ i, entry i = p
  · obtain ⟨i,rfl⟩ := hi
    rw [installStacks_at entry_injective]
    change _ = (if entry i = entry (.inl (.cut .input)) then raw else [])
    simp only [entry_injective.eq_iff]
    rcases i with i | i
    · cases i with
      | cut p => cases p <;> rfl
      | _ => rfl
    · rfl
  · have hn : p ≠ input := fun h => hi ⟨.inl (.cut .input),h.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp hi)]
    simp only [StackCompiler.labeledInput,hn,↓reduceIte]

private theorem fromEntry_installed (small : Stacks TeamTapeInput.Entry.Port) :
    installStacks (entry (r := r) (k := k) (d := d)) (fun _ => []) small = Bank.fromEntry small := by
  funext j
  cases j with
  | route j =>
    rcases j with j | j
    · exact installStacks_outside _ _ (fun i h => by cases h)
    · cases j with
      | entry i => exact installStacks_at entry_injective _ _ i
      | _ => exact installStacks_outside _ _ (fun i h => by cases h)
  | _ => exact installStacks_outside _ _ (fun i h => by cases h)

/-- Every physical input initialization run lifts from the sole occupied raw input stack
to the corresponding full processor bank, retaining its exact cost. -/
theorem initialize_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (raw : List Bool) (small : Stacks TeamTapeInput.Entry.Port) {t : ℕ}
    (run : TeamTapeInput.Entry.program.Runs t
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) small) :
    StackRuns (code P lib) t start (StackCompiler.labeledInput input raw)
      (.parameters (TeamPublicStartup.program (k+8)).body.entry) (Bank.fromEntry small) := by
  have lifted := TeamLink.routine run (code P lib)
    entry entry_injective Label.initialize (.parameters (TeamPublicStartup.program (k+8)).body.entry)
    (fun _ => []) (fun _ => rfl)
  rwa [initial_installed,fromEntry_installed] at lifted

private abbrev blankPublic (s : Stacks TeamTapeInput.Entry.Port) : Stacks (TeamPublicStartup.Port (k+8)) :=
  Sum.elim s (fun _ => [])

private theorem public_before (s : Stacks TeamTapeInput.Entry.Port) (i : TeamPublicStartup.Port (k+8)) :
    Bank.fromEntry s (publicPort (r := r) (d := d) i) = blankPublic s i := by
  rcases i with i | i
  · rfl
  · cases i with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [publicPort,paramPort,Fin.append_left]
        rfl
      · simp only [publicPort,paramPort,Fin.append_right]
        fin_cases j <;> rfl
    | _ => rfl

private abbrev paramsLoaded (small : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) : Stacks (Layout.Port r k d) :=
  Bank.loaded small pub H limit max tail (small (.inl (.cut .incident))) [] [] []

private theorem public_after (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) (i : TeamPublicStartup.Port (k+8)) :
    paramsLoaded (r := r) (d := d) s pub H limit max tail (publicPort i) =
      TeamPublicStartup.loaded (blankPublic s) (parameters pub H limit max) tail i := by
  rcases i with i | i
  · rcases i with i | i
    · cases i with
      | cut u | peek u => cases u <;> rfl
      | _ => rfl
    · rfl
  · cases i with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [TeamPublicStartup.loaded,publicPort,paramPort,parameters,Fin.append_left]
        rfl
      · simp only [TeamPublicStartup.loaded,publicPort,paramPort,parameters,Fin.append_right]
        fin_cases j <;> rfl
    | _ => rfl

private theorem public_outside (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) (j : Layout.Port r k d)
    (hj : ∀ i, publicPort i ≠ j) :
    paramsLoaded s pub H limit max tail j = Bank.fromEntry s j := by
  have hp (i : Fin k) := hj (.inr (.pub (i.castAdd 8)))
  have hh (i : Fin 8) := hj (.inr (.pub (i.natAdd k)))
  simp only [publicPort,paramPort,Fin.append_left] at hp
  simp only [publicPort,paramPort,Fin.append_right] at hh
  cases j with
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry i => exact (hj (.inl i) rfl).elim
      | _ => rfl
  | width => exact (hj (.inr .width) rfl).elim
  | work j =>
    cases j with
    | clock u =>
      cases u with
      | isa v =>
        cases v with
        | pub i => exact (hp i rfl).elim
        | persistent => exact (hh 3 rfl).elim
        | _ => rfl
      | meter v =>
        cases v with
        | reg i =>
          fin_cases i <;> first | rfl | exact (hh 0 rfl).elim | exact (hh 1 rfl).elim |
            exact (hh 5 rfl).elim | exact (hh 6 rfl).elim | exact (hh 7 rfl).elim
        | persistent => exact (hh 4 rfl).elim
        | _ => rfl
      | maxBurst => exact (hh 2 rfl).elim
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- The common processor loads all RAM parameters and eight meter words, consumes
exactly their public bytes, and resumes at frame measurement on its original incident bits. -/
theorem parameters_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (small : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool)
    (width : (small (.inr .start)).length = w+1)
    (literal : small (.inl (.peek .input)) = TeamPublicWords.bytes (parameters pub H limit max) ++ tail) :
    StackRuns (code P lib) ((5*(w+1)+2+2) + ((k+8)*(6*w+2)+1))
      (.parameters (TeamPublicStartup.program (k+8)).body.entry) (Bank.fromEntry small)
      (.measure frameMarks.body.entry)
      (Bank.loaded small pub H limit max tail (small (.inl (.cut .incident))) [] [] []) := by
  let args := parameters pub H limit max
  let base : Stacks (Layout.Port r k (m*g)) := Bank.fromEntry small
  let out := TeamPublicStartup.loaded (blankPublic small) args tail
  have run := TeamPublicStartup.runs (blankPublic small) args tail width literal rfl rfl (fun _ => rfl)
  have before : installStacks publicPort base (blankPublic small) = base :=
    installStacks_eq publicPort_injective _ _ (public_before small)
  have after : installStacks publicPort base out = paramsLoaded small pub H limit max tail := by
    funext j
    by_cases hi : ∃ i, publicPort i = j
    · obtain ⟨i,rfl⟩ := hi
      exact (installStacks_at publicPort_injective base out i).trans (public_after ..).symm
    · exact (installStacks_outside _ _ (not_exists.mp hi)).trans
        (public_outside small pub H limit max tail j (not_exists.mp hi)).symm
  have lifted := TeamLink.routine run (code P lib) publicPort publicPort_injective Label.parameters
    (.measure frameMarks.body.entry) base (fun _ => rfl)
  rwa [before,show installStacks publicPort base (TeamPublicStartup.loaded (blankPublic small) args tail) =
    paramsLoaded small pub H limit max tail from after] at lifted

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedDispatch

/-! # The trusted native macro call inside the actual signed site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine TeamPrivateFragment TeamPrivateTape

variable {p reg k routines m g : ℕ} {Q Γ : Type}

/-- The ordinary site control and stack bank are widened by the timer's one symbol tape.
Its initial bits are installed only by the private call's trusted reset code. -/
noncomputable def extend (M : Macro Q Γ m g) (mark : Γ) : Macro Q Γ (m+1) g :=
  ⟨M.alphabet,M.digit,M.inputTape.succ,TeamPrivateTimeout.table M.alphabet.blank mark M.table,M.start⟩

/-- The outer site states and the private call's real finite control have distinct labels.
The return state remembers exactly the signed continuation and the post-probe program counter. -/
inductive Label (P : TeamOpcode.Program p reg k routines) (Q : Type) (m g : ℕ) where
  | site (q : Processor.Label P Q (m+1) g)
  | call (last : Bool) (sign : Option Bool) (routine : Fin routines) (pc : Fin p)
      (q : TeamPrivateMeterCall.Control Q m g)

noncomputable instance (P : TeamOpcode.Program p reg k routines) [Fintype Q] : Fintype (Label P Q m g) :=
  derive_fintype% _

variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (mark : Fin routines → Γ)

/-- Actual call-site program. The burst callback has already populated its physical input
stack when it reaches `.load .start`. All private returns pass through the original signed
resume code, including timeout and zero-weight results. -/
noncomputable def code : StackCode (TeamClocked.Port (Layout.Port reg k ((m+1)*g))) (Label P Q m g)
  | .site (.block (.loop last (.privateCall sg j pc (.load .start)))) =>
    .goto (.call last sg j pc (.load .start))
  | .site q => (Processor.code P (fun j => extend (lib j) (mark j)) q).rename TeamClocked.Port.user Label.site
  | .call last sg j pc (.result out) => .goto (.site (.block (.loop last (.privateCall sg j pc (.result out)))))
  | .call last sg j pc q => (TeamPrivateMeterCall.code (lib j) (mark j) q).rename
      (TeamPrivateMeterCall.wired reg k m g) (.call last sg j pc)

/-- The finite sign of a completed timed processor, inherited from its real sorter. -/
def negative : Label P Q m g → Bool
  | .site q => Processor.negative q
  | .call .. => false

/-- The fixed universal-machine description actually placed before the processor input.
Its clock preparation reads the word containing this very description. -/
noncomputable def machine [Fintype Q] : Program :=
  TrustedClock.machine Layout.input (code P lib mark) (negative P) (.site Processor.start)

/-- Every ordinary site instruction except entry to a private macro retains its original
continuations and stack actions in the larger physical bank. -/
theorem site_row (q : Processor.Label P Q (m+1) g)
    (ordinary : ∀ last sg j pc, q ≠ .block (.loop last (.privateCall sg j pc (.load .start)))) :
    code P lib mark (.site q) =
      (Processor.code P (fun j => extend (lib j) (mark j)) q).rename TeamClocked.Port.user Label.site := by
  cases q <;> try rfl
  rename_i q
  cases q <;> try rfl
  rename_i last q
  cases q <;> try rfl
  rename_i sg j pc q
  cases q <;> try rfl
  rename_i q
  cases q <;> first | rfl | exact False.elim (ordinary last sg j pc rfl)

/-- At the actual burst continuation the timed dispatcher, loader, native reset,
clocked symbol-table execution and signed return are one replay, including the
private choice suffix and restored unary template. -/
theorem run_call (last : Bool) (sg : Option Bool) (j : Fin routines) (pc : Fin p)
    (bs : List Bool) (N : ℕ) {steps choices out tracks}
    (native : Run (trackTable (lib j).alphabet (TeamPrivateTimeout.table (lib j).alphabet.blank (mark j) (lib j).table))
      steps (lib j).start (TeamPrivateMeterCall.timedInput (lib j) (mark j) bs N) choices out tracks)
    (suffix : List Bool) (base : Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g))))
    (ready : ∀ a, base (TeamPrivateMeterCall.wired reg k m g a) = TeamPrivateMeterCall.initial bs N a) :
    StackRuns (replay (code P lib mark)) (TeamPrivateMeterCall.steps bs N steps tracks + 2)
      (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),choices++suffix) base
      (.site (.block (.loop last (.privateCall sg j pc (.result out)))),suffix)
      (installStacks (TeamPrivateMeterCall.wired reg k m g) base (TeamPrivateMeterCall.finished N)) := by
  let label := Label.call (P := P) (Q := Q) (m := m) (g := g) last sg j pc
  have call := TeamPrivateMeterCall.run_wired (lib j) (mark j) bs N native suffix (code P lib mark) label base ready
    (fun q h => by cases q <;> first | rfl | simp [TeamPrivateMeterCall.code] at h)
  have enter : StackStep (replay (code P lib mark))
      (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),choices++suffix) base
      (label (.load .start),choices++suffix) base := .goto rfl
  let endBank := installStacks (TeamPrivateMeterCall.wired reg k m g) base (TeamPrivateMeterCall.finished N)
  have leave : StackStep (replay (code P lib mark)) (label (.result out),suffix) endBank
      (.site (.block (.loop last (.privateCall sg j pc (.result out)))),suffix) endBank := .goto rfl
  exact .cons enter (call.trans (.cons leave (.nil ..)))

/-- All pre-loop physical site steps can be replayed after the native n^25 startup.
The old stack bank is embedded without modifying the trusted template. -/
theorem prelude_run {t q bank} (raw : List Bool)
    (old : StackRuns (Processor.code P (fun j => extend (lib j) (mark j))) t Processor.start
      (StackCompiler.labeledInput Layout.input raw) q bank) (early : ¬ TrustedClock.afterStartup P q) :
    let installed := TrustedClock.installed (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw
    StackRuns (code P lib mark) t (.site Processor.start) installed (.site q)
      (installStacks TeamClocked.Port.user installed bank) := by
  intro installed
  have run := TrustedClock.lift_prelude P _ (code P lib mark) TeamClocked.Port.user
    (fun _ _ => TeamClocked.Port.user.inj) Label.site installed (fun z hz =>
      site_row P lib mark z fun last sg j pc eq => hz (eq ▸ (by trivial))) old early
  have init := (TrustedClock.installed_fields (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw).1
  have same := installStacks_eq (ports := TeamClocked.Port.user) (fun _ _ => TeamClocked.Port.user.inj) installed _ (congrFun init)
  rwa [same] at run

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchPrewireValue

/-! # Summation of the physical within-team variables before placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript
open scoped BigOperators Classical

variable {X Y I W J A : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype W] [Fintype J]
    [CommSemiring A] {s : ℕ} (f : X → (Y ⊕ I) ⊕ Bool) (c : BooleanTranscript.Circuit (X ⊕ W) s)
    (weighted : J → W) (weight : J → Bool → A)

/-- Free public slots, private team links and clamps assign each original query bit. -/
def readInput (y : Y → Bool) (privateBits : I → Bool) (x : X) : Bool :=
  (f x).elim (Sum.elim y privateBits) id

/-- The rewired physical network sums each interior wire assignment exactly once.
Repeated uses in the old query refer to the same bit of that assignment. -/
theorem rewire_value (y : Y → Bool) :
    let c' := circuit (projection f) c
    let w' : J → I ⊕ W := fun j => Sum.inr (weighted j)
    (BooleanLayout.layout c' w').network.value
      ((BooleanLayout.layout c' w').tables (BooleanLayout.factor c' weight)) (fun i _ => y i) =
    ∑ h : I → Bool, (BooleanLayout.layout c weighted).network.value
      ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight))
      (fun i _ => readInput f y h i) := by
  dsimp only
  rw [BooleanLayout.value_eq]
  simp_rw [BooleanLayout.value_eq]
  let term (p : (I → Bool) × (W → Bool)) :=
    if c.eval (Sum.elim (readInput f y p.1) p.2) then ∏ j, weight j (p.2 (weighted j)) else 0
  trans ∑ p, term p
  · apply Finset.sum_equiv (Equiv.sumArrowEquivProdArrow I W Bool) (fun _ => by simp)
    intro z _
    rw [circuit_eval]
    have he : (fun i : X ⊕ W => (projection f i).elim (Sum.elim y z) id) =
        Sum.elim (readInput f y (z ∘ Sum.inl)) (z ∘ Sum.inr) := by
      funext i
      rcases i with x | w
      · rcases h : f x with yi | b
        · rcases yi with y' | p <;> simp [projection,readInput,h]
        · simp [projection,readInput,h]
      · rfl
    rw [he]
    rfl
  · rw [Fintype.sum_prod_type]

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewPorts

/-! # The literal, exterior and pin slots of a physical public port

A bit of an unordered exterior cable has two ends. The team at either end
reads it in the row for the same processor, at the skipped rank of the other
team. Literal and pin slots retain their individual processor addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamContraction

/-- Each processor keeps two distinct fields of width `w`, for the literal
(left summand) and the additional pin input (right summand). -/
abbrev FreePort (R r w : ℕ) := Fin (R+1) × Fin r × (Fin w ⊕ Fin w)

/-- Team, processor and bit position of the physical public input. -/
abbrev PublicPort (R r w link : ℕ) := Fin (R+1) × Fin r × Fin (2*w+R*link)

private abbrev RowField (R w link : ℕ) := Fin w ⊕ ((Fin R × Fin link) ⊕ Fin w)

private def rowFieldEquiv (R w link : ℕ) : RowField R w link ≃ Fin (2*w+R*link) :=
  ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by omega))

private def portFields (R r w link : ℕ) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ Fin (R+1) × Fin r × RowField R w link where
  toFun
    | .inl (u,j,.inl a) => (u,j,.inl a)
    | .inl (u,j,.inr a) => (u,j,.inr (.inr a))
    | .inr (s,b,j,z) =>
      let ends := endpointEquiv R (s,b)
      (ends.1,j,.inr (.inl (ends.2,z)))
  invFun
    | (u,j,.inl a) => .inl (u,j,.inl a)
    | (u,j,.inr (.inr a)) => .inl (u,j,.inr a)
    | (u,j,.inr (.inl (k,z))) =>
      let ends := (endpointEquiv R).symm (u,k)
      .inr (ends.1,ends.2,j,z)
  left_inv := by
    rintro (⟨u,j,a | a⟩ | ⟨s,b,j,z⟩)
    · rfl
    · rfl
    · dsimp only
      simp
  right_inv := by
    rintro ⟨u,j,a | (⟨k,z⟩ | a)⟩
    · rfl
    · dsimp only
      simp
    · rfl

/-- Every public port is either a free literal/pin slot or one of the two
ordered ends of a bit of the original global exterior assignment. -/
def publicPortEquiv (R r w link : ℕ) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ PublicPort R r w link :=
  (portFields R r w link).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (rowFieldEquiv R w link)))

variable {R r w link : ℕ}

/-- Literal bits occupy the initial contiguous segment of a processor. -/
theorem publicPortEquiv_literal (u : Fin (R+1)) (j : Fin r) (a : Fin w) :
    publicPortEquiv R r w link (.inl (u,j,.inl a)) = (u,j,⟨a.val,by have := a.isLt; omega⟩) := rfl

/-- The additional pin field starts immediately after the partner fields. -/
theorem publicPortEquiv_pin (u : Fin (R+1)) (j : Fin r) (a : Fin w) :
    publicPortEquiv R r w link (.inl (u,j,.inr a)) =
      (u,j,⟨w+R*link+a.val,by have := a.isLt; omega⟩) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
  · rfl
  · rfl
  change w + (R*link+a.val) = w+R*link+a.val
  omega

/-- The two physical occurrences of an exterior bit share their processor
index and their offset within the partner field. -/
theorem publicPortEquiv_exterior (s : Bool) (b : Routing.Block (R+1)) (j : Fin r) (z : Fin link) :
    publicPortEquiv R r w link (.inr (s,b,j,z)) = (fieldTeam b s,j,
      ⟨w+((fieldRank b s).val*link+z.val),by
        have h := (finProdFinEquiv (fieldRank b s,z)).isLt
        change z.val + link*(fieldRank b s).val < R*link at h
        rw [Nat.mul_comm link, Nat.add_comm z.val] at h
        omega⟩) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
  · rfl
  · rfl
  change w + (z.val + link*(fieldRank b s).val) = w + ((fieldRank b s).val*link+z.val)
  rw [Nat.mul_comm link, Nat.add_comm z.val]

/-- Install the public bit partition in any stored presentation of the final
physical port set, preserving both the processor order and the exterior pairing. -/
def storedPortEquiv {P : Type} (physical : PublicPort R r w link ≃ P) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ P :=
  (publicPortEquiv R r w link).trans physical

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Read the literal or the live (possibly clamped) pin input before exterior sewing. -/
def freeBits (pin : Fin d → Bool) : FreePort R r (G.program.length+t) → Bool
  | (u,j,.inl a) => (G.program ++ List.ofFn (G.literal u j))[a.val]'(by simp)
  | (u,j,.inr a) => liveBit u pin (finProdFinEquiv (j,a)).val

/-- At every named end the prewired physical table reads the original
literal, pin or common exterior bit specified by the partition. -/
theorem publicBits_at (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (x : FreePort R r (G.program.length+t) ⊕ (Bool × Exterior R r link)) :
    let p := publicPortEquiv R r (G.program.length+t) link x
    ParseBatch.Prewire.publicBits G p.1 pin ext p.2 =
      Sum.elim (freeBits G pin) (fun e => ext e.2) x := by
  rcases x with ⟨u,j,a | a⟩ | ⟨s,b,j,z⟩
  · dsimp only
    rw [publicPortEquiv_literal]
    exact publicBits_literal G u pin ext j a
  · dsimp only
    rw [publicPortEquiv_pin]
    exact publicBits_pin G u pin ext j a
  · dsimp only
    rw [publicPortEquiv_exterior]
    calc
      _ = ext (Layout.blockOf (fieldTeam b s) ((fieldTeam b s).succAbove (fieldRank b s))
        ((fieldTeam b s).ne_succAbove (fieldRank b s)),j,z) :=
        publicBits_exterior G (fieldTeam b s) pin ext j (fieldRank b s) z
      _ = ext (b,j,z) := by simp only [succAbove_fieldRank, blockOf_fieldTeam]

/-- At every position in the whole physical row the inverse partition reads
the same bit as the processor's actual prewired input. -/
theorem publicBits_equiv (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (p : PublicPort R r (G.program.length+t) link) :
    ParseBatch.Prewire.publicBits G p.1 pin ext p.2 =
      Sum.elim (freeBits G pin) (fun e => ext e.2)
        ((publicPortEquiv R r (G.program.length+t) link).symm p) := by
  simpa only [Equiv.apply_symm_apply] using
    publicBits_at G pin ext ((publicPortEquiv R r (G.program.length+t) link).symm p)

/-- Reading through any saved numbering of the physical input ports preserves
the free fields and both occurrences of every globally shared exterior bit. -/
theorem publicBits_stored {P : Type} (physical : PublicPort R r (G.program.length+t) link ≃ P)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (p : P) :
    ParseBatch.Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2 =
      Sum.elim (freeBits G pin) (fun e => ext e.2) ((storedPortEquiv physical).symm p) :=
  publicBits_equiv G pin ext (physical.symm p)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyGather

/-!
# Reading report operands through a public address vector

The public vector names one bit address per digit, from high to low. Its elements can
refer to arbitrary words in the cell's report bank. Each instruction iteration reads
the next address, reads that bit, rejects a nonbinary value and doubles the accumulator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyGather

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- Public address vector and the verified Boolean digits it reaches. -/
def DigitsAt (m : Memory w) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b::bs => (m (m p).val).val = b.toNat ∧ DigitsAt m (p+1) bs

/-- Natural accumulation with the most significant digit first. -/
def readDigits (a : ℕ) (bs : List Bool) : ℕ := bs.foldl (fun x b => x+x+b.toNat) a

private theorem le_readDigits (a : ℕ) (bs : List Bool) : a ≤ readDigits a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    change a ≤ readDigits (a+a+b.toNat) bs
    exact Nat.le_trans (by omega) (ih _)

/-- Reversing an address vector for a little-endian field preserves its specified value. -/
theorem readDigits_reverse (bs : List Bool) : readDigits 0 bs.reverse = VPVNP.TapeWord.value bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [readDigits,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      VPVNP.TapeWord.value] at *
    omega

/-- Read one address and bit, and accumulate it only after checking that it is binary. -/
def digitBody : Code := .seq (.load 56 50) (.seq (.load 56 56) (.ifLt 63 56 .reject
  (.block [.binary .add 55 55 55, .binary .add 55 55 56, .binary .add 50 50 63])))

/-- Gather the bits whose addresses occupy the half-open interval in registers 50 and 52.
The value of register 55 is the accumulator. -/
def gather : Code := .whileLt 50 52 digitBody

private theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (p a : ℕ) (b : Bool)
    (hp : (s 50).val = p) (ha : (s 55).val = a) (h1 : (s 63).val = 1)
    (hb : (m (m p).val).val = b.toNat) (hval : a+a+b.toNat < 2^w) (hptr : p+1 < 2^w) :
    ∃ es t, Runs pub mac digitBody s m es t m ∧ traceCost es ≤ digitBody.slots ∧
      (t 50).val = p+1 ∧ (t 55).val = a+a+b.toNat ∧
      ∀ i : Reg, i ≠ 50 → i ≠ 55 → i ≠ 56 → t i = s i := by
  have hn : ¬ 1 < b.toNat := by cases b <;> decide
  have safe : digitBody.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [digitBody,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOpFits,addressOp,readings,hp,ha,h1,hb,hn,hptr,hval]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly digitBody pub mac m s safe
  have hm : readings t 50 = p+1 ∧ readings t 55 = a+a+b.toNat := by
    rw [ht]
    simp [digitBody,Code.block,Code.evalNat,Function.update,addressOp,readings,hp,ha,h1,hb,hn]
  refine ⟨es,t,r,hc,hm.1,hm.2,?_⟩
  intro i h50 h55 h56
  apply Fin.ext
  change readings t i = readings s i
  rw [ht]
  simp [digitBody,Code.block,Code.evalNat,Function.update,readings,hp,hb,h1,hn,h50,h55,h56]

/-- Genuine execution through an arbitrary address vector. It costs at most eight ticks per
bit and preserves every register outside the pointer, accumulator and bit scratch. -/
theorem gather_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) (p a stop : ℕ)
    (hp : (s 50).val = p) (ha : (s 55).val = a) (hstop : (s 52).val = stop)
    (h1 : (s 63).val = 1) (hlen : p+bs.length = stop)
    (hbits : DigitsAt m p bs) (hval : readDigits a bs < 2^w) :
    ∃ es t, Runs pub mac gather s m es t m ∧ traceCost es ≤ 8*bs.length+1 ∧
      (t 50).val = stop ∧ (t 55).val = readDigits a bs ∧
      ∀ i : Reg, i ≠ 50 → i ≠ 55 → i ≠ 56 → t i = s i := by
  induction bs generalizing s p a with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hlen
    refine ⟨_,s,.whileDone (by change ¬(s 50).val < (s 52).val; omega), ?_,hp.trans hlen,ha,
      fun _ _ _ _ => rfl⟩
    simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
  | cons b bs ih =>
    change readDigits (a+a+b.toNat) bs < 2^w at hval
    simp only [List.length_cons] at hlen
    have hlimit : stop < 2^w := hstop ▸ (s 52).isLt
    obtain ⟨a₁,t,r,hc,htp,hta,preserve⟩ := body_runs pub mac s m p a b hp ha h1 hbits.1
      ((le_readDigits _ _).trans_lt hval) (by omega)
    obtain ⟨a₂,z,r₂,hc₂,hzp,hza,preserve₂⟩ := ih t (p+1) (a+a+b.toNat) htp hta
      (by rw [preserve 52 (by decide) (by decide) (by decide),hstop])
      (by rw [preserve 63 (by decide) (by decide) (by decide),h1])
      (by omega) hbits.2 hval
    refine ⟨_,z,.whileStep (by change (s 50).val < (s 52).val; omega) r r₂,?_,hzp,hza,
      fun i h50 h55 h56 => (preserve₂ i h50 h55 h56).trans (preserve i h50 h55 h56)⟩
    change 1+traceCost (a₁++a₂) ≤ _
    rw [show traceCost (a₁++a₂) = traceCost a₁+traceCost a₂ from VPVNP.RAMBuckets.cost_append ..]
    have hslots : digitBody.slots = 7 := by decide
    simp only [List.length_cons]; omega

end DiagonalTallyGather

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionMultiplicity

/-! # Multiplicity of the physical transmission program

An assignment consists of exactly one bit for each locally shared slot. Every
permitted assignment gives one returning native history, and every such history
has a permitted assignment. Remote sends are checked against the actual source
word along the memory trajectory of that assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Two chronological streams agree exactly when their assignments agree at every
locally shared slot. There are no spurious choices from padding or other teams. -/
theorem tableChoiceBits_eq_iff_slot_eq (rows : ℕ → Range w) (self : Word w) (a b : ℕ → ℕ → Bool) (k : ℕ) :
    tableChoiceBits rows self a k = tableChoiceBits rows self b k ↔
      ∀ i < k, (rows i).selected self = some (some .sharedHere) →
        ∀ j < (rows i).width.val, a i j = b i j := by
  simp only [tableChoiceBits_eq_iff, Range.choiceBits_eq_iff]

/-- Admitted words have one position per locally shared slot and pass every physical
role check on the actual successive memories. -/
def PermittedWords (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w) :=
  {b : Fin (choiceOffset rows (directoryFrame pub m 0) (directoryFrame pub m 13).val) → Bool //
    ∃ bits : ℕ → ℕ → Bool,
      (∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) ∧
      tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val = List.ofFn b}

/-- A native return, retaining the complete chronological trace, final registers and memory. -/
def TableReturn (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros transmitRanges s m z.1 z.2.1 z.2.2}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Every opcode of the entire transmit-ranges traversal is native. -/
theorem transmitRanges_native : ∀ pc, transmitRanges.program.tag pc = .native := by decide

/-- Replaying any admitted representative of a returned choice word gives the actual
final memory, the incident-only cost bound and positive sign at every transmission event. -/
theorem table_return_effects (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
      (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i))
    (r : TableReturn pub macros s m)
    (word : r.val.1.flatMap TeamRAM.Event.choices = tableChoiceBits rows
      (directoryFrame pub m 0) bits (directoryFrame pub m 13).val) :
    r.val.2.2 = tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val ∧
      traceCost r.val.1 ≤ setup.slots + (20 + decision.depth)*(directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 ∧
      ∀ e ∈ r.val.1, e.sign = .plus := by
  obtain ⟨fs,u,canon,cb,cost⟩ := table_runs_bits rows pub macros m s bits table allowed
  have he : fs.flatMap TeamRAM.Event.choices ++ [] = r.val.1.flatMap TeamRAM.Event.choices ++ [] :=
    congrArg (· ++ []) (cb.trans word.symm)
  obtain ⟨et,_,em⟩ := DiagonalResidueRAM.unique_returns transmitRanges_native canon r.property he
  exact ⟨em.symm,et ▸ cost,r.property.positive (by decide)⟩

/-- A guess-preserving bijection between the finite permitted slot assignments and the
actual returning execution histories of the sparse transmission program. -/
theorem table_return_equiv (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (safe : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      (rows i).arithmeticSafe (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i)) :
    ∃ e : PermittedWords rows pub m ≃ TableReturn pub macros s m,
      ∀ b, (e b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val := by
  classical
  have make (b : PermittedWords rows pub m) : ∃ r : TableReturn pub macros s m,
      r.val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val := by
    obtain ⟨bits,ok,h⟩ := b.property
    obtain ⟨es,t,run,stream,_⟩ := table_runs_bits rows pub macros m s bits (table bits) ok
    exact ⟨⟨⟨es,t,_⟩,run⟩,stream.trans h⟩
  choose f hf using make
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, hf⟩
  · intro a b he
    apply Subtype.ext
    exact List.ofFn_injective ((hf a).symm.trans (he ▸ hf b))
  · intro r
    obtain ⟨bits,ok,_,he⟩ := table_sound rows pub macros m s table safe r.property
    let xs := tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val
    let k := choiceOffset rows (directoryFrame pub m 0) (directoryFrame pub m 13).val
    have hk : xs.length = k := tableChoiceBits_length ..
    let b (j : Fin k) := xs[j.val]'(j.isLt.trans_eq hk.symm)
    have hx : List.ofFn b = xs := by
      apply List.ext_getElem (by simp [hk])
      intro i _ _
      simp [b]
    let a : PermittedWords rows pub m := ⟨b,bits,ok,hx.symm⟩
    refine ⟨a, ?_⟩
    have hstream : (f a).val.1.flatMap TeamRAM.Event.choices ++ [] =
        r.val.1.flatMap TeamRAM.Event.choices ++ [] := by rw [hf, he]; exact congrArg (· ++ []) hx
    obtain ⟨het,heb,hem⟩ := DiagonalResidueRAM.unique_returns transmitRanges_native (f a).property r.property hstream
    exact Subtype.ext (Prod.ext het (Prod.ext heb hem))

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end
