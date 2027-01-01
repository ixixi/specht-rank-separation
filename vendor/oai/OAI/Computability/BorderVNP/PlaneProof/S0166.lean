module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0054
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.BorderVNP.PlaneProof.S0157
public import OAI.Computability.BorderVNP.PlaneProof.S0147
public import OAI.Computability.BorderVNP.PlaneProof.S0031
public import OAI.Computability.BorderVNP.PlaneProof.S0112
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0148

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyExits

/-!
# Independent physical end modes force the greedy schedule

Each site can decide only its own guarded exit. Its local certificate below
does not refer to any future instruction or even whether later blocks contain
events. A final accepted frame, together with the shared state and clock, forces
these independent exits to agree with the globally recovered accepting path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a teams : ℕ}

/-- The semantic certificate of one actual physical endpoint, reading only the incident
input/output state and its own charged signed events. -/
def EndpointRow (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) (input : Frame w r) (es : List (TeamRAM.Event w)) (output : Frame w r) : Prop :=
  match input with
  | .accepted elapsed => es = [] ∧ elapsed ≤ limit ∧ output = .accepted elapsed
  | .live word regs elapsed =>
    elapsed ≤ limit ∧ ∃ (pc : Fin p) (z : TeamOpcode.State w p r) (fin : Window w),
      word = packed w pc.val ∧ Chunk (P.fetch pub lib) ⟨pc,regs⟩ (blockWindow H limit elapsed cap) es z fin ∧
      ((TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
          (.accepted,fin.bank pub z) ∧ output = .accepted fin.elapsed) ∨
        (TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
          (.handoff z.pc,fin.bank pub z) ∧ output = .live (packed w z.pc.val) z.reg fin.elapsed))

/-- Consecutive physical rows identify only their adjacent frames. -/
def EndpointRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) : Frame w r → List (List (TeamRAM.Event w)) → List (Frame w r) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, es::rows, next::fs => EndpointRow P pub lib H limit cap f es next ∧ EndpointRows P pub lib H limit cap next rows fs

/-- The charged schedule supplies a certificate for each independent physical exit. -/
theorem ChargedRows.endpoints {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)} (hs : ChargedRows P pub lib H limit cap f rows fs) :
    EndpointRows P pub lib H limit cap f rows fs := by
  induction rows generalizing f fs with
  | nil => exact hs
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim hs
    | cons out tail =>
      refine ⟨?_, ih hs.2⟩
      cases f with
      | accepted => exact hs.1
      | live word regs elapsed =>
        obtain ⟨ht,pc,z,fin,hw,run,exit,hframe⟩ := hs.1
        refine ⟨ht,pc,z,fin,hw,run,?_⟩
        cases hh : rest.flatten with
        | nil => exact Or.inl (by simpa [chunkExit, chunkMode, hh, Finish.frame] using And.intro exit hframe)
        | cons => exact Or.inr (by simpa [chunkExit, chunkMode, hh, Finish.frame] using And.intro exit hframe)

/-- Independent physical endpoints plus the final accepted-halt requirement recover the
charged schedule. In particular a live handoff cannot precede a completely empty suffix
of accepted processors: that would require the exact same PC to be both accepting and
denied by the clock guard. -/
theorem EndpointRows.charged {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)}
    (physical : EndpointRows P pub lib H limit cap f rows fs) (fits : p ≤ 2^w)
    (last : ∀ out, fs.getLast? = some out → out.halted = true) :
    ChargedRows P pub lib H limit cap f rows fs := by
  induction rows generalizing f fs with
  | nil => exact physical
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim physical
    | cons out tail =>
      have lastTail (x) (hx : tail.getLast? = some x) : x.halted = true := by
        apply last x
        cases tail with
        | nil => simp at hx
        | cons y ys => simpa only [List.getLast?_cons_cons] using hx
      have checked := ih physical.2 lastTail
      refine ⟨?_,checked⟩
      cases f with
      | accepted => exact physical.1
      | live word regs elapsed =>
        obtain ⟨ht,pc,z,fin,hw,run,hend⟩ := physical.1
        refine ⟨ht,pc,z,fin,hw,run,?_⟩
        rcases hend with ⟨exit,rfl⟩ | ⟨exit,rfl⟩
        · simp [chunkExit, chunkMode, checked.empty_halted, Finish.frame, exit]
        · have future : rest.flatten ≠ [] := by
            by_cases hr : rest = []
            · subst rest
              have ht0 : tail = [] := checked
              subst tail
              have := last (.live (packed w z.pc.val) z.reg fin.elapsed) rfl
              contradiction
            · intro flat
              have h := checked.local_live fits hr
              rw [flat] at h
              have halt := (accept_iff P pub lib z).mp h
              simp [TeamLocalClock.Loop.result, halt] at exit
          cases hh : rest.flatten with
          | nil => contradiction
          | cons => simp [chunkExit, chunkMode, Finish.frame, exit]

/-- A physically checked complete array starting at the prescribed registers recovers
the native locally accepting sequence without any assumed validity of a future path. -/
theorem EndpointRows.local_initial {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {s : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)}
    (physical : EndpointRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) rows fs)
    (fits : p ≤ 2^w) (ne : rows ≠ []) (last : ∀ f, fs.getLast? = some f → f.halted = true) :
    TeamRAM.Local (P.fetch pub lib) s rows.flatten :=
  (physical.charged fits last).local_initial fits ne

/-- Unique finite array of genuine independent endpoints, with no lookahead and an
explicit final accepted frame at the cumulative charged time. -/
theorem existsUnique_endpointSchedule (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fits : p ≤ 2^w) (hr : 0 < teams)
    (start : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (path : TeamRAM.Local (P.fetch pub lib) start es) (bound : ∀ e ∈ es, e.action.extra ≤ cap.val)
    (time : cost es ≤ limit.val) (capacity : cost es ≤ teams*(H.val-cap.val)) :
    ∃! rows : (Fin teams → List (TeamRAM.Event w)) × (Fin teams → Frame w r),
      (List.ofFn rows.1).flatten = es ∧
      EndpointRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) (List.ofFn rows.1) (List.ofFn rows.2) ∧
      (List.ofFn rows.2).getLast? = some (.accepted (packed w (cost es))) := by
  apply (existsUnique_congr (q := fun rows : (Fin teams → List (TeamRAM.Event w)) × (Fin teams → Frame w r) =>
    (List.ofFn rows.1).flatten = es ∧ ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg)
      (List.ofFn rows.1) (List.ofFn rows.2) ∧ (List.ofFn rows.2).getLast? = some (.accepted (packed w (cost es)))) ?_).mpr
  · exact existsUnique_schedule P pub lib H limit cap fits hr start es path bound time capacity
  · intro rows
    refine ⟨fun ⟨flat,h,last⟩ => ⟨flat,h.charged fits ?_,last⟩,
      fun ⟨flat,h,last⟩ => ⟨flat,h.endpoints,last⟩⟩
    intro f hf
    rw [last, Option.some.injEq] at hf
    subst f; rfl

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateMeterReset

/-! # Restoring the physical private clock at the beginning of each call

The caller retains one trusted unary template. The routine copies it into an empty
loader, restores the template, and spreads the encoded clock symbol across the
right stacks of the added native tape. The first clock symbol remains in finite control.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterReset

open VPVNP RAMTape
variable {g : ℕ}

/-- The two copy ports and the existing first-symbol loader's ports. -/
inductive Port (g : ℕ) where
  | template
  | copyScratch
  | loader (p : TeamPrivateInput.Port g)
  deriving DecidableEq, Fintype

/-- Copy the number of trusted remaining steps and restore the original template. -/
def copy (g : ℕ) : FiniteRoutine (Port g) :=
  FiniteRoutine.ofRoutine (Tally.copyAdd .template (.loader .raw) .copyScratch)

private def source (g N : ℕ) : Tally.State (Port g)
  | .template => N
  | _ => 0

/-- The initial physical port image for a fresh call, with all clock-private scratch empty. -/
def initial (g N : ℕ) : Stacks (Port g) := Tally.encode (source g N)

private def copied (g N : ℕ) : Stacks (Port g) :=
  Tally.encode (Function.update (source g N) (.loader .raw) N)

/-- The terminal physical stacks: the original template, empty scratch, and the encoded
right neighbors of the unary timer. The left timer stacks are outside this port set. -/
def filled (markBits : Fin g → Bool) (N : ℕ) : Stacks (Port g)
  | .template => List.replicate N true
  | .loader (.lane j) => List.replicate (N-1) (markBits j)
  | _ => []

/-- Fixed finite control that performs the copy followed by loading the unary symbols. -/
abbrev State (g : ℕ) := (copy g).State ⊕ TeamPrivateInput.State g

/-- On completion of the unary copy, the original clock-symbol input loader takes
control and records the first symbol in its finite state. -/
def code (markBits : Fin g → Bool) : StackCode (Port g) (State g)
  | .inl q => ((copy g).body.code q).rename id (Option.elim · (.inr .start) Sum.inl)
  | .inr q => (TeamPrivateInput.code (fun _ => markBits) q).rename Port.loader Sum.inr

/-- Entry to the native clock reset fragment. -/
def entry (g : ℕ) : State g := .inl (copy g).body.entry

/-- Exact physical reset steps, independent of the macro input and choices. -/
def steps (g N : ℕ) := (5*N+2) + ((g+4)*(N-1)+3)

private theorem copy_runs (g N : ℕ) : (copy g).Runs (5*N+2) (initial g N) (copied g N) := by
  have run := Tally.copyAdd_runs (.template : Port g) (.loader .raw) .copyScratch
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (source g N) rfl
  change (copy g).Runs (5*N+2) (initial g N) (Tally.encode (Function.update (source g N) (.loader .raw) (0+N))) at run
  simpa only [Nat.zero_add,copied] using run

/-- An elementary finite reset preserving the original trusted template, with a
correct initial head marker on both empty and positive budgets. -/
theorem runs (markBits : Fin g → Bool) (N : ℕ) :
    StackRuns (code markBits) (steps g N) (entry g) (initial g N)
      (.inr (.done (List.replicate N true).head?)) (filled markBits N) := by
  let label (z : Option (copy g).State) : State g := z.elim (.inr .start) Sum.inl
  have row (q) (hc : ((copy g).body.standalone q).returns = false) :
      code markBits (label q) = ((copy g).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  have first := (copy_runs g N).lift id Function.injective_id label (initial g N) row
  have ident (s : Stacks (Port g)) : installStacks id (initial g N) s = s := by
    funext i; exact installStacks_at Function.injective_id ..
  rw [ident,ident] at first
  have inj : Function.Injective (@Port.loader g) := fun _ _ => Port.loader.inj
  let word := List.replicate N true
  have body := (TeamPrivateInput.runs (fun _ => markBits) word).lift Port.loader inj
    (target := code markBits) Sum.inr (copied g N) (fun _ _ => rfl)
  have before (i : TeamPrivateInput.Port g) : copied g N (.loader i) =
      TeamPrivateInput.store word [] (fun _ => []) i := by
    cases i <;> simp [copied,source,Tally.encode,TeamPrivateInput.store,word]
  have after (i : TeamPrivateInput.Port g) : filled markBits N (.loader i) =
      TeamPrivateInput.store [] [] (fun j => word.tail.map fun _ => markBits j) i := by
    cases i with
    | raw | scratch => rfl
    | lane j => cases N <;> simp [filled,TeamPrivateInput.store,word,List.replicate_succ]
  have outside (p : Port g) (hp : ∀ i, Port.loader i ≠ p) : filled markBits N p = copied g N p := by
    cases p with
    | template | copyScratch => rfl
    | loader i => exact (hp i rfl).elim
  rw [installStacks_eq inj _ _ before,installStacks_frame inj after outside] at body
  have size : TeamPrivateInput.steps g word = (g+4)*(N-1)+3 := by cases N <;> simp [TeamPrivateInput.steps,word,List.replicate_succ]
  rw [size] at body
  exact first.trans body

/-- Embed the reset in the true clock-wrapped site. Its three temporary stacks
are disjoint from the real burst input and from every original private tape. -/
def wired (reg k m g : ℕ) : Port g → TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))
  | .template => .tally .fuel
  | .copyScratch => .reader .tmp
  | .loader .raw => .reader .input
  | .loader .scratch => .reader .size
  | .loader (.lane j) => .user (TeamSite.Layout.site (.track (finProdFinEquiv ((0 : Fin (m+1)),j),true)))

/-- Distinct reset ports are distinct actual site stacks. -/
theorem wired_injective (reg k m g : ℕ) : Function.Injective (wired reg k m g) := by
  rintro (_ | _ | (_ | _ | i)) (_ | _ | (_ | _ | j)) eq <;> simp_all [wired,TeamSite.Layout.site]

/-- A linked reset on the physical processor leaves all unrelated processor stacks
untouched and replaces exactly the timer lane values. -/
theorem runs_wired {reg k m : ℕ} {Q : Type} (markBits : Fin g → Bool) (N : ℕ)
    (target : StackCode (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))) Q) (label : State g → Q)
    (s : Stacks (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))))
    (ready : ∀ i, s (wired reg k m g i) = initial g N i)
    (rows : ∀ q, (code markBits q).returns = false →
      target (label q) = (code markBits q).rename (wired reg k m g) label) :
    StackRuns target (steps g N) (label (entry g)) s (label (.inr (.done (List.replicate N true).head?)))
      (installStacks (wired reg k m g) s (filled markBits N)) := by
  have run := (runs markBits N).lift _ (wired_injective reg k m g) label s rows
  rwa [installStacks_eq (wired_injective reg k m g) _ _ ready] at run

end TeamPrivateMeterReset

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewPortIndex

/-! # The two physical ends of each exterior field

At each processor the partner fields skip the local team. Sorting the two team
names gives the unordered cable, and the comparison retains which end was read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

variable {R : ℕ}

/-- The low team occupies the false end and the high team occupies the true end. -/
def fieldTeam (b : Routing.Block (R+1)) : Bool → Fin (R+1)
  | false => b.val.1
  | true => b.val.2

/-- Each end is distinct from its partner. -/
theorem fieldTeam_ne (b : Routing.Block (R+1)) (s : Bool) :
    fieldTeam b s ≠ fieldTeam b (!s) := by
  cases s
  · exact b.property.ne
  · exact b.property.ne.symm

/-- The partner's local field rank, skipping the current team. -/
def fieldRank (b : Routing.Block (R+1)) (s : Bool) : Fin R :=
  Layout.partnerRank (fieldTeam b s) (fieldTeam b (!s)) (fieldTeam_ne b s)

/-- Decoding the rank reads the opposite end of the same physical field. -/
theorem succAbove_fieldRank (b : Routing.Block (R+1)) (s : Bool) :
    (fieldTeam b s).succAbove (fieldRank b s) = fieldTeam b (!s) :=
  Layout.succAbove_partnerRank ..

/-- Sorting the teams named by a field end recovers the original unordered block. -/
theorem blockOf_fieldTeam (b : Routing.Block (R+1)) (s : Bool) :
    Layout.blockOf (fieldTeam b s) (fieldTeam b (!s)) (fieldTeam_ne b s) = b := by
  cases s <;> apply Subtype.ext <;> simp [Layout.blockOf,fieldTeam,b.property,not_lt_of_gt b.property]

/-- Ordered cable ends are exactly the fields in the team-local partner order. -/
def endpointEquiv (R : ℕ) : Bool × Routing.Block (R+1) ≃ Fin (R+1) × Fin R where
  toFun x := (fieldTeam x.2 x.1, fieldRank x.2 x.1)
  invFun x :=
    let u := x.1
    let v := u.succAbove x.2
    (decide (v < u), Layout.blockOf u v (u.ne_succAbove x.2))
  left_inv := by
    rintro ⟨s,b⟩
    dsimp only
    simp only [succAbove_fieldRank]
    apply Prod.ext
    · cases s <;> simp [fieldTeam,b.property,not_lt_of_gt b.property]
    · exact blockOf_fieldTeam b s
  right_inv := by
    rintro ⟨u,k⟩
    let v := u.succAbove k
    have hne : u ≠ v := u.ne_succAbove k
    have hr : Layout.partnerRank u v hne = k := by
      apply Fin.succAbove_right_injective
      exact Layout.succAbove_partnerRank ..
    change (fieldTeam (Layout.blockOf u v hne) (decide (v < u)),
      fieldRank (Layout.blockOf u v hne) (decide (v < u))) = (u,k)
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [Layout.blockOf,h,not_lt_of_gt h,fieldTeam,fieldRank] using hr
    · simpa [Layout.blockOf,h,not_lt_of_gt h,fieldTeam,fieldRank] using hr

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMSerialize

/-! # Passing the computed subtotals to the Fourier query

The instruction table reads the result bank, bit destination and common word width
from frame slots 41–43. The serialized coordinate-major buffer is the input to
the index and scalar assembly, which can extend each word by zero bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Load the word array and requested bit width, then compute the flat bit count. -/
def serializeSetup : Code := .block [
  readFrame 48 60 61 41, readFrame 49 60 61 43, readFrame 50 60 61 42,
  readFrame 51 60 61 33, .binary .mul 51 51 49, .constant 52 0, .constant 63 1]

/-- Read every global word and write its low-to-high bits for the residue entry. -/
def serialize : Code := .seq serializeSetup DiagonalTallyUnpack.unpack

/-- The complete local routine for subtotals, global sums, and the Boolean input layout. -/
def complete : Code := .seq stage serialize

variable {w : ℕ}

/-- Contents of the four directory words used by the bit output stage. -/
def serializeFrame (pub : Arg → Word w) (m : Memory w)
    (f : DiagonalTallyUnpack.Frame) (dim : ℕ) : Prop :=
  let a := (pub 0).val
  (m (a+41)).val = f.src ∧ (m (a+42)).val = f.dst ∧ (m (a+43)).val = f.width ∧
    (m (a+33)).val = dim ∧ f.total = dim*f.width

set_option maxRecDepth 3000 in
private theorem serializeSetup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyUnpack.Frame) (dim : ℕ)
    (hframe : serializeFrame pub m f dim) (hf : f.fits w) (hdir : (pub 0).val+43 < 2^w) :
    ∃ es t, Runs pub mac serializeSetup s m es t m ∧ traceCost es ≤ serializeSetup.slots ∧
      f.loaded t ∧ (t 52).val = 0 := by
  obtain ⟨src,dst,width,hDim,hCount⟩ := hframe
  have hspace := hf.2.2.2.1
  have hw : w ≠ 0 := by intro he; subst w; simp at hdir
  have hsafe : serializeSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [serializeSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,readings,
      addressOp,addressOpFits,Function.update,width,hDim]; omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly serializeSetup pub mac m s hsafe
  refine ⟨es,t,r,hc,?_⟩
  change (readings t 48 = _ ∧ readings t 49 = _ ∧ readings t 50 = _ ∧ readings t 51 = _ ∧
    readings t 63 = _) ∧ readings t 52 = _
  rw [ht]
  simp [serializeSetup,readFrame,Code.block,Code.evalNat,readings,addressOp,Function.update,
    src,dst,width,hDim,hCount]

/-- The serialized image of the total words is obtained by genuine instructions.
Bit `j` of word `c` is placed at `dst+c*width+j`. -/
theorem serialize_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyUnpack.Frame) (dim : ℕ)
    (hframe : serializeFrame pub m f dim) (hf : f.fits w) (hdir : (pub 0).val+43 < 2^w) :
    ∃ es t m', Runs pub mac serialize s m es t m' ∧
      traceCost es ≤ serializeSetup.slots+10*f.total+1 ∧
      ∀ c < dim, ∀ j < f.width,
        m' (f.dst+(c*f.width+j)) = word w ((m (f.src+c)).val.testBit j).toNat := by
  obtain ⟨a,u,ra,ha,hload,hi⟩ := serializeSetup_runs pub mac s m f dim hframe hf hdir
  obtain ⟨b,t,rb,hb,_,_⟩ :=
    DiagonalTallyUnpack.unpack_runs pub mac f u m 0 f.total hf hload hi (Nat.zero_add _)
  refine ⟨a++b,t,_,.seq ra rb,?_,?_⟩
  · rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro c hc j hj
    have hbound : c*f.width+j < f.total := by
      have hh := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt hc)
      rw [Nat.succ_mul] at hh
      rw [hframe.2.2.2.2]; omega
    rw [DiagonalTallyUnpack.writeSlice_at _ _ _ _ _ _ (Nat.zero_le _) (by omega),
      DiagonalTallyUnpack.digit_at f m hj]

/-- The final serialized stage is deterministic through every private and public word probe. -/
theorem complete_unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub mac complete s m es t mt) (b : Runs pub mac complete s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATickBudget

/-! # Tick allowance for the actual public routing passes

The common-prefix reader scans all incident copies, and the padding reader can
scan to the ends of all physical links. Their charge is bounded by the total
exterior capacity. The relay scan charges only occupied quotients plus the
upper triangle of endpoint pairs, while table construction charges records
and the cubic prefix directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- With the rounded processor link, the total capacity of all incident block
scans is at most the exterior budget, even when the division has a remainder. -/
theorem BroadcastFrame.total_capacity_le (f : BroadcastFrame) (ξ : ℝ) (n : ℕ)
    (link : f.link = TeamScales.link ξ f.teams n) :
    f.teams*f.capacity ≤ TeamScales.exterior ξ f.processors n := by
  let bits := TeamScales.width n (1-ξ)
  change f.link = bits/f.teams at link
  change f.teams*(f.link*f.processors) ≤ f.processors*bits
  rw [link]
  calc
    _ = f.processors*(bits/f.teams*f.teams) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- True budget of the fixed native reference copy and comparison with every
incident physical header, uniformly in the processor count. -/
theorem BroadcastFrame.readTicks_le_exterior (f : BroadcastFrame) {w base : ℕ}
    (fit : f.Fits w base) (ξ : ℝ) (n : ℕ) (link : f.link = TeamScales.link ξ f.teams n) :
    f.readTicks ≤ 90*(TeamScales.exterior ξ f.processors n+f.teams+1) := by
  have total := f.total_capacity_le ξ n link
  have many : f.teams*f.header ≤ TeamScales.exterior ξ f.processors n :=
    (Nat.mul_le_mul_left _ fit.cap).trans total
  have one : f.header ≤ TeamScales.exterior ξ f.processors n :=
    (Nat.le_mul_of_pos_left _ (by have := fit.three; omega)).trans many
  have eq : f.readTicks = 53+42*f.header+6*f.teams+42*(f.teams*f.header) := by
    unfold readTicks
    change 49 + ((2+f.header*(41+1))+(2+f.teams*(6+f.header*(41+1)))) = _
    ring
  rw [eq]
  omega

/-- Sum of the four native time bounds consumed by broadcast, public schedule,
zero padding, and the actual occupied relay comparisons. -/
def routingCheckTicks (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow) : ℕ :=
  f.readTicks + 256*((l.teams+1)^3+l.count+1) +
    f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
    relayCheckCost l.teams (fun u j ↦ l.partnerLength row u f.team j)

/-- The compiled physical route validators use O(X₀+R³+#rows) ticks per team,
with the actual double rounding and numerical ISA constants. -/
theorem routingCheckTicks_le (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    {w base : ℕ} (fit : f.Fits w base) (same : f.teams = l.teams)
    (ξ : ℝ) (n : ℕ) (link : f.link = TeamScales.link ξ f.teams n)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ TeamScales.exterior ξ f.processors n/64) :
    routingCheckTicks f l row ≤ 768*(TeamScales.exterior ξ f.processors n+(l.teams+1)^3+l.count+1) := by
  let X := TeamScales.exterior ξ f.processors n
  have b := f.readTicks_le_exterior fit ξ n link
  have p := f.linkCheckTicks_le_exterior ξ n
    (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots link
  change f.readTicks ≤ 90*(X+f.teams+1) at b
  change f.linkCheckTicks _ _ ≤ 120*(X+f.teams+1) at p
  let v : Fin l.teams := ⟨f.team,fit.own.trans_eq same⟩
  have r := relayCheckCost_le l row (fit.three.trans_eq same) v X budget
  change relayCheckCost l.teams (fun u j ↦ l.partnerLength row u f.team j) ≤
    37+6+l.teams*4+l.teams^2*(29+4)+(X+l.teams^2)*(157+1) at r
  have sq : l.teams^2 ≤ (l.teams+1)^3 := by nlinarith only [Nat.zero_le (l.teams^3)]
  have team : l.teams ≤ (l.teams+1)^3 := by nlinarith only [Nat.zero_le (l.teams^3),Nat.zero_le (l.teams^2)]
  rw [same] at b p
  unfold routingCheckTicks
  change _ ≤ 768*(X+(l.teams+1)^3+l.count+1)
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionRowSafety

/-! # Endpoint arithmetic and physical sender agreement at a directory row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Address safety for each potentially selected role on every actual prefix memory.
A malformed row need not select a role, and sender equality is established by the
returning comparison. -/
def Range.arithmeticSafe (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) : Prop :=
  ∀ mode, row.selected self = some (some mode) → ∀ bits : ℕ → Bool, ∀ j < row.width.val,
    ∀ t : Bank w, rangeBank t = row → t 0 = self → t 1 = 1 → t 2 = 0 → t 16 = Fin.ofNat _ j →
      mode.addressSafe pub t (rangeMemory mode pub (row.bank self) m bits j)

private theorem bank_atCursor (s : Bank w) (j : ℕ) (t : Bank w)
    (ht : sameRange (Function.update s 16 (Fin.ofNat _ j)) t) :
    rangeBank t = rangeBank s ∧ t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = s 2 ∧ t 16 = Fin.ofNat _ j := by
  have h (i : Reg) (hi : i.val < 16) : t i = s i :=
    (ht i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  refine ⟨?_, h 0 (by decide), h 1 (by decide), h 2 (by decide), (ht 16 (by decide)).trans (Function.update_self ..)⟩
  simp only [rangeBank, h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
    h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]

/-- The frame-level bound supplies the address-safety contract used to invert a scan. -/
theorem Range.safeScan {row : Range w} {self : Word w} {pub : Arg → Word w} {m : Memory w} {s : Bank w}
    (safe : row.arithmeticSafe self pub m) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) (mode : Role)
    (sel : decision.role s = some (some mode)) : SafeScan mode pub s m := by
  intro bits j hj t ht
  obtain ⟨hb,ha,hone,hzero,hcursor⟩ := bank_atCursor s j t ht
  have width : s 11 = row.width := congrArg Range.width hr
  rw [Range.memory_eq hr hself h1 h0]
  exact safe mode ((Range.role_eq hr hself h1 h0).symm.trans sel) bits j (width ▸ hj) t
    (hb.trans hr) (ha.trans hself) (hone.trans h1) (hzero.trans h0) hcursor

/-- A returned scan verifies the sender's equality for the descriptor, independently of
the scratch registers chosen to read that descriptor. -/
theorem Range.allowed_of_ready {row : Range w} {self : Word w} {pub : Arg → Word w} {m : Memory w}
    {s : Bank w} {bits : ℕ → Bool} {role : Option Role}
    (safe : row.arithmeticSafe self pub m) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (sel : row.selected self = some role) (ok : Ready role pub s m bits) :
    row.allowed self pub m bits := by
  refine ⟨role,sel, ?_⟩
  intro mode he j hj t ht hteam hone hzero hoff
  subst role
  have hs := safe mode sel bits j hj t ht hteam hone hzero hoff
  cases mode with
  | sharedHere | dataHere | receiveA | receiveB => exact hs
  | sendData =>
    refine ⟨hs, ?_⟩
    let v := Function.update s 16 (Fin.ofNat _ j)
    have width : s 11 = row.width := congrArg Range.width hr
    have hcheck := (ok .sendData rfl j (width ▸ hj) v (fun _ _ => rfl)).2
    have hv : rangeBank v = row := (bank_atCursor s j v (fun _ _ => rfl)).1.trans hr
    have heq := ht.trans hv.symm
    have h10 : t 10 = v 10 := congrArg Range.teamB heq
    have h12 : t 12 = v 12 := congrArg Range.source heq
    have h15 : t 15 = v 15 := congrArg Range.ordinal heq
    have h16 : t 16 = v 16 := by simpa [v] using hoff
    rw [Range.memory_eq hr hself h1 h0] at hcheck
    simpa only [endpointNat_eq, h10, h12, h15, h16] using hcheck

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionTableChoices

/-! # Chronological guesses in a public transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- A local shared wire contributes one free bit per slot. A remote wire or a
data-delivery interval contributes no guesses. -/
def Range.choiceBits (row : Range w) (self : Word w) (bits : ℕ → Bool) : List Bool :=
  if row.selected self = some (some .sharedHere) then List.ofFn (fun j : Fin row.width.val => bits j.val) else []

/-- Chronological list of the free shared-wire guesses in a directory prefix. -/
def tableChoiceBits (rows : ℕ → Range w) (self : Word w) (bits : ℕ → ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | i+1 => tableChoiceBits rows self bits i ++ (rows i).choiceBits self (bits i)

/-- Future row assignments do not change a completed memory prefix. -/
theorem tableMemory_congr (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → ℕ → Bool} {i : ℕ} (h : ∀ j < i, a j = b j) :
    tableMemory rows self pub m a i = tableMemory rows self pub m b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tableMemory, tableMemory, h i (by omega), ih (fun j hj => h j (by omega))]

/-- Future row assignments do not change a completed choice prefix. -/
theorem tableChoiceBits_congr (rows : ℕ → Range w) (self : Word w) {a b : ℕ → ℕ → Bool}
    {i : ℕ} (h : ∀ j < i, a j = b j) :
    tableChoiceBits rows self a i = tableChoiceBits rows self b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tableChoiceBits, tableChoiceBits, h i (by omega), ih (fun j hj => h j (by omega))]

/-- The size of the private choice stream is the sum of precisely the locally shared widths. -/
theorem tableChoiceBits_length (rows : ℕ → Range w) (self : Word w) (bits : ℕ → ℕ → Bool) (k : ℕ) :
    (tableChoiceBits rows self bits k).length = ∑ i ∈ Finset.range k,
      if (rows i).selected self = some (some .sharedHere) then (rows i).width.val else 0 := by
  induction k with
  | zero => simp [tableChoiceBits]
  | succ k ih =>
    by_cases h : (rows k).selected self = some (some .sharedHere) <;>
      simp [tableChoiceBits, ih, Finset.sum_range_succ, Range.choiceBits, h]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionChoiceScan

/-! # Prescribed chronological choices in a returning native transmission scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0126 (output_sameRange)

variable {w : ℕ}

/-- One more bit appends precisely its possible private choice to the role's stream. -/
theorem Role.prefixBits_succ (mode : Role) (k : ℕ) (bits : ℕ → Bool) :
    mode.prefixBits (k+1) bits = mode.prefixBits k bits ++ mode.bits (bits k) := by
  by_cases h : mode = .sharedHere
  · simp only [Role.prefixBits, Role.bits, h, ite_true, List.ofFn_succ', List.concat_eq_append,
      Fin.val_last, Fin.val_castSucc]
  · simp [Role.prefixBits, Role.bits, h]

/-- For each permitted assignment, there is an actual returning scan with precisely
the assigned chronological choices, final memory, and endpoint cursor. -/
theorem scan_runs_bits (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready (some mode) pub s m bits) :
    ∃ es t, Runs pub macros (scan mode.bitCode) s m es t (rangeMemory mode pub s m bits (s 11).val) ∧
      es.flatMap TeamRAM.Event.choices = mode.prefixBits (s 11).val bits ∧
      sameRange (Function.update s 16 (s 11)) t ∧
      traceCost es ≤ (s 11).val*(mode.bitCode.slots+2)+1 := by
  let N := (s 11).val
  let bank (i : ℕ) := Function.update s 16 (Fin.ofNat _ i)
  let M := rangeMemory mode pub s m bits
  have go (k i : ℕ) (hi : i+k=N) (v : Bank w) (hv : sameRange (bank i) v) :
      ∃ es t, Runs pub macros (scan mode.bitCode) v (M i) es t (M N) ∧
        mode.prefixBits i bits ++ es.flatMap TeamRAM.Event.choices = mode.prefixBits N bits ∧
        sameRange (bank N) t ∧ traceCost es ≤ k*(mode.bitCode.slots+2)+1 := by
    induction k generalizing i v with
    | zero =>
      have e : i = N := by omega
      subst i
      have guard : ¬v 16 < v 11 := by
        change ¬(v 16).val < (v 11).val
        simp [hv 16 (by decide), hv 11 (by decide), bank, N]
      exact ⟨_,v,.whileDone guard,by simp [tick],hv,by simp only [Nat.zero_mul, Nat.zero_add]; exact le_rfl⟩
    | succ k ih =>
      have hlt : i<N := by omega
      have guard : v 16 < v 11 := by
        change (v 16).val < (v 11).val
        simpa only [hv 16 (by decide), hv 11 (by decide), bank, Function.update_self,
          Function.update_of_ne (by decide : (11 : Reg) ≠ 16), Fin.val_ofNat,
          Nat.mod_eq_of_lt (hlt.trans (s 11).isLt)] using hlt
      obtain ⟨es,u,r,bs,hu,ct⟩ := role_runs_bits mode pub macros v (M i) (bits i)
        (ok mode rfl i hlt v hv)
      let z := Function.update u 16 (u 16 + u 1)
      have hm : mode.output pub v (M i) (bits i) = M (i+1) := output_sameRange _ _ _ _ hv
      rw [hm] at r
      have inc : Runs pub macros (.binary .add 16 16 1) u (M (i+1)) [tick w] z (M (i+1)) :=
        Runs.localStep _ rfl rfl
      have hz : sameRange (bank (i+1)) z := by
        intro j hj
        by_cases he : j=16
        · subst j
          simp only [z, bank, Function.update_self, hu 16 (by decide), hu 1 (by decide),
            hv 16 (by decide), hv 1 (by decide), Function.update_of_ne (by decide : (1 : Reg) ≠ 16), h1]
          exact Fin.ext (Nat.add_mod ..).symm
        · simp only [z, bank, Function.update_of_ne he, hu j hj, hv j hj]
      obtain ⟨fs,t,rr,bf,ht,cf⟩ := ih (i+1) (by omega) z hz
      refine ⟨_, t, Runs.whileStep guard (r.seq inc) rr, ?_, ht, ?_⟩
      · simpa only [tick, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append,
          List.append_nil, bs, Role.prefixBits_succ, List.append_assoc] using bf
      · change 1+traceCost ((es++[tick w])++fs) ≤ _
        rw [cost_append, cost_append, Nat.succ_mul]
        change 1+(traceCost es+1+traceCost fs) ≤ _
        omega
  have init : sameRange (bank 0) s := fun j _ => by by_cases he : j=16 <;> simp [bank, he, h0]
  obtain ⟨es,t,rr,bs,ht,ct⟩ := go N 0 (by omega) s init
  refine ⟨es,t,rr, ?_, ?_,ct⟩
  · have e : mode.prefixBits 0 bits = [] := by simp [Role.prefixBits]
    simpa only [e, List.nil_append] using bs
  · simpa only [bank,N,Fin.ofNat_val_eq_self] using ht

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionLegRoom

/-! # Word-space bounds for the physical transmission legs

The offset and total tables give the exact rank in each oriented leg. Both
orientations, after the common header, fit in the physical link block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem rowMajor_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) :
    a*n+b < m*n := by
  calc
    a*n+b < (a+1)*n := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ ha

/-- A routed hop on an incident physical link fits the triple and pair tables,
the assigned two-direction block, and the initialized processor address space.
The caller can be either the endpoint or its relay. -/
theorem hopLegRoom (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w) {u v : Fin f.teams}
    (caller : f.team = u.val ∨ f.team = v.val) (distinct : u ≠ v)
    (block : f.header + Routing.legLoad fit.three width u v +
      Routing.legLoad fit.three width v u ≤ f.capacity) (bit : Routing.Hop fit.three width u v) :
    LegRoom w pub mem u v bit.1 (bit.2.val / (f.teams-2)) := by
  obtain ⟨h0, h1, _, h3, h4, h5, _⟩ := im
  have hbase : pub 0 + 18 < 2^w := by have := fit.frame; have := fit.out; omega
  have hinput := fit.input
  have hstride : f.stride < 2^w :=
    (Nat.le_mul_of_pos_left _ fit.procs).trans_lt (by omega : f.processors*f.stride < 2^w)
  have hlink : f.link ≤ f.stride :=
    (Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)).trans
      (Nat.le_add_left ..)
  have hcap : f.capacity < 2^w := by
    rw [BroadcastFrame.capacity, Nat.mul_comm]
    exact (Nat.mul_le_mul_left f.processors hlink).trans_lt (by omega)
  have hteam : u.val ≠ v.val := fun e => distinct (Fin.ext e)
  let partner := if f.team = u.val then v.val else u.val
  have hp : partner < f.teams := by unfold partner; split <;> exact Fin.isLt _
  have hd : partner ≠ f.team := by
    unfold partner
    rcases caller with h | h <;> simp [h, hteam, Ne.symm hteam]
  let pos := legPosition pub mem u v bit.1 (bit.2.val / (f.teams-2))
  have hpos : pos < f.capacity := by
    dsimp only [pos]
    rw [tab.legPosition_eq, h5]
    have hr := (Routing.legEquiv fit.three width u v bit).isLt
    split <;> omega
  have ht : (u.val*f.teams+v.val)*f.teams+bit.1.val < f.teams^3 := by
    simpa only [pow_succ, pow_zero, one_mul] using
      rowMajor_lt (rowMajor_lt u.isLt v.isLt) bit.1.isLt
  have hpidx : v.val*f.teams+u.val < f.teams^2 := by
    simpa only [pow_two] using rowMajor_lt v.isLt u.isLt
  refine ⟨hbase, by rw [h1]; have := fit.three; omega, h4 ▸ fit.width, ?_, ?_, ?_, ?_,
    hpos.trans hcap, ?_⟩
  · simpa only [h0] using hd
  · simpa only [h1, h3, h4, BroadcastFrame.stride] using hstride
  · simp only [tripleIndex, h1]
    omega
  · intro _
    simp only [pairIndex, h1]
    omega
  · have ha := f.addr_lt_input fit hp hd hpos
    simpa only [routedAddress, h0, h1, h3, h4, BroadcastFrame.addr, partner, pos] using
      ha.trans_le (hinput.trans (by omega : pub 0 ≤ 2^w))

/-- The endpoint's actual cyclic relay and floor quotient select an in-range
hop for every ordinal of its demand. -/
theorem endpointLegRoom (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w)
    (capacity : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity)
    (peer : Fin f.teams) (hd : f.team ≠ peer.val) (j : ℕ)
    (hj : j < Routing.demand width ⟨f.team,fit.own⟩ peer) :
    LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) peer j)
      peer (j/(frameField pub mem 1-2)) := by
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  have ends : u ≠ peer := fun e => hd (congrArg Fin.val e)
  let v := Routing.relay fit.three ends j
  have relay_ne : v ≠ u := (Routing.relay_ne_endpoints fit.three ends j).1
  have bit : j ∈ Routing.pairBits fit.three u peer v (Routing.demand width u peer) := by
    simpa only [Routing.pairBits, dite_eq_left ends, Finset.mem_filter, Finset.mem_range, v, and_true] using hj
  let hop : Routing.Hop fit.three width u v := ⟨peer,⟨j,bit⟩⟩
  have room := hopLegRoom f im fit tab tripleFit pairFit (Or.inl rfl) relay_ne.symm
    (capacity v (fun e => relay_ne (Fin.ext e))) hop
  rw [im.1, im.2.1, endpointRelay_eq fit.three ends]
  exact room

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSafeTables

/-!
# Immutable words of the physical endpoint schedule

The address program reads the frame, the cubic partner-prefix array and the square oriented
totals array. The following lemmas carry their *actual* values through each selected scan,
allowing writable input slots elsewhere in memory to change.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- Words read to locate scheduled physical endpoint bits in a team of `R` peers. -/
def scheduleRead (pub : Arg → ℕ) (m : ℕ → ℕ) (R a : ℕ) : Prop :=
  (∃ i ≤ 25, a = pub 0+i) ∨
    (∃ u v j : Fin R, a = tripleIndex (frameField pub m 17) R u v j) ∨
    ∃ u v : Fin R, a = pairIndex (frameField pub m 18) R u v

/-- Equality of all addressed immutable words required by a physical routing lookup. -/
def KeepsSchedule (pub : Arg → ℕ) (R : ℕ) (m m' : ℕ → ℕ) : Prop :=
  ∀ a, scheduleRead pub m R a → m' a = m a

/-- The stored base address and dimension words survive any writes outside the table. -/
theorem KeepsSchedule.field {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {i : ℕ} (hi : i ≤ 25) :
    frameField pub m' i = frameField pub m i := keep _ (Or.inl ⟨_,hi,rfl⟩)

/-- A scan with separated destination slots preserves the complete broadcast frame. -/
theorem KeepsSchedule.broadcast {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {f : BroadcastFrame} (h : f.At pub m) : f.At pub m' := by
  simpa only [BroadcastFrame.At, keep.field (by decide : 0 ≤ 25), keep.field (by decide : 1 ≤ 25),
    keep.field (by decide : 2 ≤ 25), keep.field (by decide : 3 ≤ 25),
    keep.field (by decide : 4 ≤ 25), keep.field (by decide : 5 ≤ 25), keep.field le_rfl] using h

/-- All oriented prefix and load words still agree with the same mathematical hop bijections. -/
theorem KeepsSchedule.addressTables {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {hR : 2<R} {width : Fin R → Fin R → ℕ}
    (tab : AddressTables hR width pub m) : AddressTables hR width pub m' := by
  refine ⟨(keep.field (by decide)).trans tab.teams, ?_, ?_⟩
  · intro u v j
    rw [keep.field (by decide : 17 ≤ 25)]
    exact (keep _ (.inr (.inl ⟨u,v,j,rfl⟩))).trans (tab.front u v j)
  · intro u v
    rw [keep.field (by decide : 18 ≤ 25)]
    exact (keep _ (.inr (.inr ⟨u,v,rfl⟩))).trans (tab.total u v)

/-- Every prefix of a valid destination range preserves the routing data if its actual
writable intervals fit in memory and are disjoint from the relevant read words. -/
theorem rangeMemory_keepsSchedule {w R : ℕ} (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k : ℕ) (hk : k ≤ (s 11).val)
    (fit : ∀ d ∈ mode.destinations, (s d).val+(s 11).val ≤ 2^w)
    (apart : ∀ a, scheduleRead (readings pub) (readings m) R a →
      ∀ d ∈ mode.destinations, a < (s d).val ∨ (s d).val+(s 11).val ≤ a) :
    KeepsSchedule (readings pub) R (readings m) (readings (rangeMemory mode pub s m bits k)) := by
  intro a ha
  exact congrArg Fin.val (rangeMemory_eq_of_outside mode pub s m bits k a
    (fun d hd => by have := fit d hd; omega)
    (fun d hd => by have := apart a ha d hd; omega))

/-- The sender does not write to either destination array. Its memory remains the memory
at the beginning of the range at every offset. -/
theorem rangeMemory_send {w : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w) (bits : ℕ → Bool)
    (k : ℕ) : rangeMemory .sendData pub s m bits k = m := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReaderInputs

/-! # A common numerical bound for the inputs to the residue reader

The count of terms in a batch may be stretched-exponential. The reader
works with its binary length and with the polynomial-size table parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

/-- Sum of the degrees of the actual chosen deformation equations. -/
noncomputable def AdvisedBranch.degreeSum (chart : AdvisedBranch R) : ℕ :=
  ∑ i, (signedEquations chart.E k s ord chart.advice i).totalDegree

theorem AdvisedBranch.degreeSum_le (chart : AdvisedBranch R) :
    chart.degreeSum ≤ pairedTableParameters (k+1) s * (2*k+3) := by
  apply (Finset.sum_le_sum (fun i _ => chart.degree i)).trans_eq
  simp

private theorem clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- A ceiling for each input of the uniform finite-field matrix reader. -/
structure ReaderInputs [Fintype ι] (chart : AdvisedBranch R) (teams r multBits T : ℕ) : Prop where
  parameters : pairedTableParameters (k+1) s ≤ T
  degrees : Nat.clog 2 (chart.degreeSum + 1) ≤ T
  monomials : Nat.clog 2 (batchDegree teams (pairedTableParameters (k+1) s) r k + 1) ≤ T
  fieldBits : Nat.clog 2 (Nat.card chart.E) ≤ T
  gates : adviceGateBudget (2*(k+1)) k s ≤ T
  labels : Fintype.card (G.Entry ⊕ ι) ≤ T
  multiplicities : multBits ≤ T

/-- All seven reader inputs are bounded by one polynomial. The ceiling on the
batch count is logarithmic. The number of teams and the binary width of each
expanded multiplicity are separate parameters of the physical construction. -/
theorem common_reader_inputs [Fintype ι] (q : ℕ) [CharP K q] (G : PaidIdentity K D m)
    (aux : ι → K) :
    ∃ A C : ℕ, ∀ (k s teams r multBits M : ℕ), 2*(k+1)+s+1 ≤ M → teams ≤ M →
      Nat.clog 2 (r+1) ≤ M → multBits ≤ M →
      ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
          ReaderInputs chart teams r multBits (A*(M+1)^C) := by
  obtain ⟨A,C,chooseChart⟩ := joint_advice_of_borderApprox.{u,v} q G aux
  let u := Fintype.card (G.Entry ⊕ ι)
  let h (M : ℕ) := M*M + M^2*M^3
  let budget (M : ℕ) := h M + (h M*(M+3)+1) + (3*M+h M+4) + A*(M+1)^C + 64*(M+1)^5 + u + M
  have hi := PolynomiallyBounded.id
  have hh : PolynomiallyBounded h := (hi.mul hi).add ((hi.pow 2).mul (hi.pow 3))
  have degreeCost := (hh.mul (hi.add (.const 3))).add (.const 1)
  have bitCost := (((PolynomiallyBounded.const 3).mul hi).add hh).add (.const 4)
  have adviceCost := (PolynomiallyBounded.const A).mul ((hi.add (.const 1)).pow C)
  have gateCost := (PolynomiallyBounded.const 64).mul ((hi.add (.const 1)).pow 5)
  have hbudget : PolynomiallyBounded budget :=
    ((((((hh.add degreeCost).add bitCost).add adviceCost).add gateCost).add (.const u)).add hi)
  obtain ⟨A',C',uniform⟩ := hbudget.exists_global_bound
  refine ⟨A',C',?_⟩
  intro k s teams r mb M hM hteams hr hmb ord F _ _ hp
  obtain ⟨R,chart,hdata⟩ := chooseChart k s ord F hp
  have hn : k+1 ≤ M := by omega
  have hv : 2*(k+1) ≤ M := by omega
  let count := pairedTableParameters (k+1) s
  have hcount : count ≤ h M := by
    refine (pairedTableParameters_le ..).trans ?_
    change (2*(k+1)+s+1)*(2*(k+1)) + (k+1)^2*(2*(k+1)+s+1)^3 ≤ M*M+M^2*M^3
    gcongr
  have hsum := (clog_two_le (chart.degreeSum+1)).trans
    (Nat.succ_le_succ (chart.degreeSum_le.trans (Nat.mul_le_mul hcount (show 2*k+3 ≤ M+3 by omega))))
  have hdeg := batchDegree_bits teams count r k
  have hmono : Nat.clog 2 (batchDegree teams count r k + 1) ≤ 3*M+h M+4 := by
    have ht := clog_two_le (teams+1)
    have hh := clog_two_le (count+1)
    have hk := clog_two_le (2*k+2)
    omega
  let f := Nat.clog 2 (Nat.card chart.E)
  have hfield : f ≤ A*(M+1)^C := by
    have hf : f ≤ chartBitBudget u count f (Nat.clog 2 R.p) := by
      unfold chartBitBudget
      nlinarith [Nat.zero_le ((u+count*(count+3))*f)]
    exact (hf.trans hdata).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _))
  have hg := adviceGateBudget_le hv (show k ≤ M by omega) (show s ≤ M by omega)
  have hu := uniform M
  dsimp only [budget] at hu
  refine ⟨R,chart,⟨hcount.trans ?_,hsum.trans ?_,hmono.trans ?_,hfield.trans ?_,hg.trans ?_,?_,?_⟩⟩
  all_goals omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionLastWrite

/-! # Final consumer words after all transmission rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The bank at a bit offset of the selected row, with its cursor in register 16. -/
def Range.bitBank (r : Range w) (team : Word w) (j : ℕ) : Bank w :=
  Function.update (r.bank team) 16 (Fin.ofNat _ j)

/-- Memory just before the bit handler reads its source, after all preceding rows
and the already processed slots of the current row. -/
def bitMemory (rows : ℕ → Range w) (team : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → ℕ → Bool) (i : ℕ) (mode : Role) (j : ℕ) : Memory w :=
  rangeMemory mode pub ((rows i).bank team) (tableMemory rows team pub m bits i) (bits i) j

/-- A bit is the last physical writer of one consumer address in a table prefix. -/
structure LastWrite (rows : ℕ → Range w) (team : Word w) (count i : ℕ)
    (mode : Role) (j a : ℕ) : Prop where
  /-- The nominated writer belongs to the executed prefix. -/
  row_lt : i < count
  /-- The nominated offset is processed by its row. -/
  slot_lt : j < (rows i).width.val
  /-- The nominated role is the one selected on the executing team. -/
  selected : (rows i).selected team = some (some mode)
  /-- The nominated handler writes this address. -/
  hit : mode.writes ((rows i).bitBank team j) a
  /-- Later offsets of this row leave the address alone. -/
  laterBits : ∀ k, j < k → k < (rows i).width.val → ¬mode.writes ((rows i).bitBank team k) a
  /-- No selected role in any remaining row writes the address. -/
  laterRows : ∀ later, i < later → later < count → ∀ nextMode,
    (rows later).selected team = some (some nextMode) → ∀ k < (rows later).width.val,
      ¬nextMode.writes ((rows later).bitBank team k) a

private theorem row_preserves (r : Range w) (team : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → Bool) (a : ℕ)
    (apart : ∀ mode, r.selected team = some (some mode) → ∀ j < r.width.val,
      ¬mode.writes (r.bitBank team j) a) : r.apply team pub m bits a = m a := by
  unfold Range.apply
  cases sel : r.selected team with
  | none => rfl
  | some role =>
    cases role with
    | none => rfl
    | some mode =>
      have keep (k : ℕ) (hk : k ≤ r.width.val) : rangeMemory mode pub (r.bank team) m bits k a = m a := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have miss := apart mode sel k hk
          unfold Range.bitBank at miss
          rw [rangeMemory,Role.output_at,ite_eq_right miss]
          exact ih (Nat.le_of_succ_le hk)
      exact keep r.width.val le_rfl

/-- The final consumer word equals the payload read by its last writer from the
true intermediate memory of that physical row and bit. -/
theorem LastWrite.readback {rows : ℕ → Range w} {team : Word w} {count i : ℕ}
    {mode : Role} {j a : ℕ} (h : LastWrite rows team count i mode j a) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) :
    tableMemory rows team pub m bits count a =
      mode.payload pub ((rows i).bitBank team j) (bitMemory rows team pub m bits i mode j) (bits i j) := by
  have after (t : ℕ) (ht : i < t) (endAt : t ≤ count) :
      tableMemory rows team pub m bits t a =
        mode.payload pub ((rows i).bitBank team j) (bitMemory rows team pub m bits i mode j) (bits i j) := by
    induction t with
    | zero => omega
    | succ k ih =>
      rw [tableMemory]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with earlier | rfl
      · rw [row_preserves (rows k) team pub _ (bits k) a (h.laterRows k earlier endAt)]
        exact ih earlier (Nat.le_of_succ_le endAt)
      · exact (rows i).readback team pub _ _ h.selected h.slot_lt h.hit h.laterBits
  exact after count h.row_lt le_rfl

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end
