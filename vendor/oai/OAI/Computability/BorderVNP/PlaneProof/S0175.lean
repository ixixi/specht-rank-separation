module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0165
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0030
public import OAI.Computability.BorderVNP.PlaneProof.S0157
public import Mathlib.Data.List.OfFn
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0147
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0087
public import OAI.Computability.BorderVNP.PlaneProof.S0148

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTraversal

/-! # Reading arbitrary proposed register links in physical processor order

Only the public initial frame is known in advance. For a tuple of locally accepted
physical leaves, the first sender checks a canonical output word, and the next
receiver sees exactly that word. Induction gives a decoded frame at every site
without imposing canonicality on the externally supplied assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency

variable {r k w : ℕ} {A : Type*}

/-- The first site uses the public frame, all others see its predecessor's exact bits. -/
def Reads (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k) (j : Fin r) (f : Frame w k) : Prop :=
  if j.val = 0 then f = first else f.bits = frameInput raw true j

/-- A nonfinal sender checks its outgoing bits; the final site instead checks acceptance. -/
def Writes (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (j : Fin r) (f : Frame w k) : Prop :=
  if j.val+1 < r then f.bits = frameInput raw false j else f.halted = true

private noncomputable def readCanonical (xs : List Bool) : Frame w k := by
  classical
  exact if h : ∃ f : Frame w k, f.bits = xs then h.choose else .accepted 0

private theorem readCanonical_bits (f : Frame w k) : readCanonical f.bits = f := by
  classical
  unfold readCanonical
  have h : ∃ g : Frame w k, g.bits = f.bits := ⟨f,rfl⟩
  rw [dite_eq_left h]
  exact Frame.bits_injective h.choose_spec

private noncomputable def inputFrame (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (j : Fin r) : Frame w k := if j.val=0 then first else readCanonical (frameInput raw true j)

private theorem adjacent_bits (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (i j : Fin r) (h : j.val=i.val+1) :
    frameInput raw false i = frameInput raw true j := by
  have hi : i.val+1 < r := h ▸ j.isLt
  have eq : frameIndex false i = frameIndex true j := by
    simp [frameIndex,hi,h]
  simp only [frameInput, eq]

/-- Traversing accepted rows constructs all native chunks and typed outputs in order,
as well as the exact physical frame checks and final accepted status. The row predicate
may also retain its emitted records, local sorting verdict, choice bits and sign. -/
theorem collect (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (R : Fin r → Frame w k → A → Frame w k → Prop)
    (row : ∀ j f, Reads raw first j f → ∃ a g, R j f a g ∧ Writes raw j g) :
    ∃ payload : Fin r → A, ∃ input output : Fin r → Frame w k,
      FrameChecks raw first input output ∧
      (∀ j, R j (input j) (payload j) (output j)) ∧ ∀ j, j.val+1=r → (output j).halted=true := by
  let input := inputFrame raw first
  have validN (n : ℕ) : ∀ h : n < r, Reads raw first ⟨n,h⟩ (input ⟨n,h⟩) := by
    induction n with
    | zero => intro h; simp [Reads,input,inputFrame]
    | succ n ih =>
      intro h
      let i : Fin r := ⟨n,by omega⟩
      let j : Fin r := ⟨n+1,h⟩
      obtain ⟨a,g,_,sent⟩ := row i _ (ih i.isLt)
      have hs : g.bits = frameInput raw false i := by simpa only [Writes,show i.val+1<r from h,ite_true] using sent
      have incoming := hs.trans (adjacent_bits raw i j rfl)
      change Reads raw first j (input j)
      simp only [Reads,input,inputFrame,show j.val≠0 from Nat.succ_ne_zero n,ite_false,← incoming,readCanonical_bits]
  choose dat output certified sent using fun j => row j (input j) (validN j.val j.isLt)
  refine ⟨dat,input,output,⟨?_,?_,?_⟩,certified,?_⟩
  · intro j h; simp [input,inputFrame,h]
  · intro j h; simpa [Reads,Nat.ne_of_gt h] using validN j.val j.isLt
  · intro j h; simpa [Writes,h] using sent j
  · intro j h; simpa [Writes,h] using sent j

/-- An already validated array passes the same per-site predecessor and output tests. -/
theorem frame_conditions (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (ins outs : Fin r → Frame w k) (frames : FrameChecks raw first ins outs)
    (final : ∀ j, j.val+1=r → (outs j).halted=true) (j : Fin r) :
    Reads raw first j (ins j) ∧ Writes raw j (outs j) := by
  constructor
  · by_cases hj : j.val=0
    · simpa [Reads,hj] using frames.initial j hj
    · simpa [Reads,hj] using frames.received j (Nat.pos_of_ne_zero hj)
  · by_cases hj : j.val+1<r
    · simpa [Writes,hj] using frames.sent j hj
    · simpa [Writes,hj] using final j (by have := j.isLt; omega)

/-- For one physical assignment the canonical incoming frames agree regardless of the
path witnesses used to reconstruct them. -/
theorem same_inputs {raw : Fin (r-1) → Fin (frameWidth k w) → Bool} {first : Frame w k}
    {i₁ o₁ i₂ o₂ : Fin r → Frame w k} (a : FrameChecks raw first i₁ o₁) (b : FrameChecks raw first i₂ o₂) :
    i₁ = i₂ := by
  funext j
  by_cases h : j.val=0
  · exact (a.initial j h).trans (b.initial j h).symm
  · exact Frame.bits_injective ((a.received j (Nat.pos_of_ne_zero h)).trans (b.received j (Nat.pos_of_ne_zero h)).symm)

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateMeterCallBanks

/-! # Physical banks of a private call with a trusted time budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open VPVNP.RAMTape TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

/-- The caller's template, three reset stacks, and the entire private data bank. -/
inductive Port (m g : ℕ) where
  | template | copyScratch | meterRaw | meterScratch
  | native (p : TeamPrivateInput.NativePort (m+1) g)
  deriving DecidableEq, Fintype

/-- The physical data tape is shifted by one position to leave tape zero for the timer. -/
def dataPorts (i : Fin m) (p : TeamPrivateInput.Port g) : Port m g :=
  .native (TeamPrivateInput.ports i.succ p)

/-- The private track bank including the additional clock tape. -/
def trackPort (p : TeamPrivateTape.Port ((m+1)*g)) : Port m g := .native (.inr p)

/-- The reset routine writes the right neighbors of the first tape. -/
def meterPorts : TeamPrivateMeterReset.Port g → Port m g
  | .template => .template
  | .copyScratch => .copyScratch
  | .loader .raw => .meterRaw
  | .loader .scratch => .meterScratch
  | .loader (.lane j) => trackPort (finProdFinEquiv ((0 : Fin (m+1)),j),true)

/-- Independent input loader ports. -/
theorem dataPorts_injective (i : Fin m) : Function.Injective (dataPorts (g := g) i) :=
  fun _ _ h => TeamPrivateInput.ports_injective i.succ (Port.native.inj h)

/-- Independent private tape ports. -/
theorem trackPort_injective : Function.Injective (trackPort (m := m) (g := g)) :=
  fun _ _ h => Sum.inr_injective (Port.native.inj h)

/-- Independent meter reset ports. -/
theorem meterPorts_injective : Function.Injective (meterPorts (m := m) (g := g)) := by
  rintro (_ | _ | (_ | _ | i)) (_ | _ | (_ | _ | j)) h <;> simp_all [meterPorts,trackPort]

/-- Install the call in the processor containing the startup-generated template. -/
def wired (reg k m g : ℕ) : Port m g → TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))
  | .template => .tally .fuel
  | .copyScratch => .reader .tmp
  | .meterRaw => .reader .input
  | .meterScratch => .reader .size
  | .native p => .user (TeamSite.Layout.site (TeamSite.privateTape p))

/-- Every private port has its own physical stack. -/
theorem wired_injective (reg k m g : ℕ) : Function.Injective (wired reg k m g) := by
  rintro (_ | _ | _ | _ | i) (_ | _ | _ | _ | j) h <;> simp_all [wired]
  exact TeamSite.privateTape_injective (TeamSite.Layout.site_injective h)

/-- Before loading, the true burst and the trusted template are on disjoint stacks. -/
def initial (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native p => TeamPrivateInput.initial bs p
  | _ => []

/-- Input has been loaded, the timer tape is still blank. -/
def loaded (M : TeamSite.Macro Q Γ m g) (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native p => TeamPrivateInput.loaded M.alphabet M.digit M.inputTape.succ bs p
  | _ => []

/-- The actual binary tracks of the loaded data and the separate clock tape. -/
def timedInput (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :=
  tracks M.alphabet (TeamPrivateTimeout.timedTapes M.alphabet.blank mark [] N
    (input M.alphabet.blank M.digit M.inputTape bs))

/-- The physical bank immediately before entering the bounded native simulator. -/
def clocked (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native (.inr p) => bank (timedInput M mark bs N) p
  | _ => []

/-- After a return the persistent clock template is ready for the next call. -/
def finished (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | _ => []

/-- Initial scanned bits are computed from the first pop of each loader. -/
def timedHeads (M : TeamSite.Macro Q Γ m g) (mark : Γ) (data timer : Option Bool) :
    Fin ((m+1)*g) → Bool := fun i =>
  let (t,j) := finProdFinEquiv.symm i
  Fin.cases (M.alphabet.bits (timer.elim M.alphabet.blank (fun _ => mark)) j)
    (fun v => TeamPrivateInput.headBits M.alphabet M.digit M.inputTape data (finProdFinEquiv (v,j))) t

/-- The two returned loader heads are the actual scanned symbols of the timed machine. -/
theorem timedHeads_eq (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    timedHeads M mark bs.head? (List.replicate N true).head? = heads (timedInput M mark bs N) := by
  funext i
  obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  refine Fin.cases ?_ (fun v => ?_) t
  · cases N <;> simp [timedHeads,timedInput,heads,tracks,TeamPrivateTimeout.timedTapes,
      TeamPrivateTimeout.meter,SymbolTape.track,List.replicate_succ]
  · simp [timedHeads,TeamPrivateInput.headBits_eq,heads,timedInput,tracks,TeamPrivateTimeout.timedTapes]

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0054 (loaded_at loaded_outside)

/-- Installing the small loader's terminal image gives the full loaded bank. -/
theorem install_data (M : TeamSite.Macro Q Γ m g) (bs : List Bool) (N : ℕ) :
    installStacks (dataPorts M.inputTape) (initial bs N)
      (TeamPrivateInput.store [] [] (fun j => bs.tail.map (fun b => M.alphabet.bits (M.digit b) j))) =
      loaded M bs N := by
  apply installStacks_frame (dataPorts_injective M.inputTape)
  · exact loaded_at M.alphabet M.digit M.inputTape.succ bs
  · intro p outside
    cases p with
    | native p =>
      exact loaded_outside M.alphabet M.digit M.inputTape.succ bs p
        (fun j h => outside j (congrArg Port.native h))
    | _ => rfl

/-- The clock reset encounters the saved true template and empty private reset scratch. -/
theorem loaded_meter (M : TeamSite.Macro Q Γ m g) (bs : List Bool) (N : ℕ)
    (p : TeamPrivateMeterReset.Port g) :
    loaded M bs N (meterPorts p) = TeamPrivateMeterReset.initial g N p := by
  cases p with
  | template | copyScratch => rfl
  | loader p =>
    cases p with
    | raw | scratch => rfl
    | lane j => simp [loaded,meterPorts,trackPort,TeamPrivateInput.loaded,bank,tracks,input,SymbolTape.track]
                rfl

/-- Installing the restored meter preserves the burst tape and produces the timed bank. -/
theorem install_meter (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    installStacks meterPorts (loaded M bs N) (TeamPrivateMeterReset.filled (M.alphabet.bits mark) N) =
      clocked M mark bs N := by
  apply installStacks_frame meterPorts_injective
  · rintro (_ | _ | (_ | _ | j)) <;> try rfl
    cases N <;> simp [clocked,meterPorts,trackPort,timedInput,bank,tracks,SymbolTape.track,
      TeamPrivateTimeout.timedTapes,TeamPrivateTimeout.meter,TeamPrivateMeterReset.filled]
  · rintro (_ | _ | _ | _ | (b | ⟨i,side⟩)) outside <;> try rfl
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    revert outside
    refine Fin.cases ?_ (fun v => ?_) t
    · intro outside
      cases side with
      | true => exact (outside (.loader (.lane j)) rfl).elim
      | false => cases N <;> simp [clocked,loaded,TeamPrivateInput.loaded,timedInput,bank,tracks,
          SymbolTape.track,input,TeamPrivateTimeout.timedTapes,TeamPrivateTimeout.meter,Ne.symm (Fin.succ_ne_zero M.inputTape)]
    · intro _
      cases side <;> simp [clocked,loaded,TeamPrivateInput.loaded,timedInput,bank,tracks,
        input,TeamPrivateTimeout.timedTapes]

/-- Cleaning all simulated tracks leaves only the trusted caller template. -/
theorem install_empty (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    installStacks trackPort (clocked M mark bs N) (fun _ => []) = finished N := by
  apply installStacks_frame trackPort_injective
  · intro _; rfl
  rintro (_ | _ | _ | _ | (b | p)) outside <;> try rfl
  exact (outside p rfl).elim

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewBlockAddress

/-! # Public addresses of occupied intervals in the actual skipped-partner fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

/-- Both named ends of a processor's physical direct link, in the local field order. -/
def physicalEnds (R r : ℕ) : Bool × (Routing.Block (R+1) × Fin r) ↪ Fin (R+1) × (Fin r × Fin R) where
  toFun x := (fieldTeam x.2.1 x.1, x.2.2, fieldRank x.2.1 x.1)
  inj' := by
    rintro ⟨s,b,i⟩ ⟨t,c,j⟩ h
    have hr := congrArg (fun x : Fin (R+1) × (Fin r × Fin R) => (x.1,x.2.2)) h
    have hp := congrArg (fun x : Fin (R+1) × (Fin r × Fin R) => x.2.1) h
    have hs : (s,b) = (t,c) := (endpointEquiv R).injective hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact congrArg (fun k => (s,b,k)) hp

variable {R r : ℕ}

/-- The address of offset zero of the field for the other team. -/
abbrev fieldStart (literal stride link : ℕ) :=
  endStart (physicalEnds R r) literal stride link

/-- The initial team and block hosting the indicated end of an occupied interval. -/
abbrev fieldBlock (literal stride link g : ℕ) :=
  endBlock (physicalEnds R r) literal stride link g

variable (literal stride link g : ℕ)

/-- Both original addresses use the same ordered offset within the physical field. -/
theorem fieldBlock_bit (c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link) (s : Bool)
    (j : Fin (pieceWidth _ _ c)) :
    fieldBlock literal stride link g c s =
      (fieldTeam c.1.1 s, (c.1.2.val*stride + literal + (fieldRank c.1.1 s).val*link +
        (pieceOffset _ _ c j).val)/g) := by
  have h := pieceOffset_blocks _ _ c j
  cases s
  · exact Prod.ext rfl (congrArg Prod.fst h).symm
  · exact Prod.ext rfl (congrArg Prod.snd h).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMResult

/-! # The compiled distributed tally table and its literal output bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- Result bank obtained before bit serialization. -/
def resultBank (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool)) (m : Memory w) :
    Memory w :=
  let packed := DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs
  writeTotals f.toTotalsFrame (fun j => ∑ i : Fin f.teams, claimWord f xs i.val j) packed 0 f.dim

/-- The linked native program checks the current team's common row, sums *every* team
on each coordinate, and returns the literal bits of the resulting word totals. -/
theorem complete_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (g : DiagonalTallyUnpack.Frame)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool)) (hi : Input f pub m rs xs)
    (hm : ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j)
    (hf : g.fits w) (hdir : (pub 0).val+43 < 2^w) (hs : g.src = f.totals)
    (hg : serializeFrame pub (resultBank f rs xs m) g f.dim) :
    ∃ es t m', Runs pub mac complete s m es t m' ∧
      traceCost es ≤ costBound f + serializeSetup.slots+10*g.total+1 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      ∀ c < f.dim, ∀ j < g.width, m' (g.dst+(c*g.width+j)) =
        word w (((∑ i : Fin f.teams, claimWord (w := w) f xs i.val c).val.testBit j).toNat) := by
  obtain ⟨a,u,ra,ha,_⟩ := stage_runs pub mac s m f rs xs hi hm
  obtain ⟨b,t,mt,rb,hb,bits⟩ := serialize_runs pub mac u (resultBank f rs xs m) g f.dim hg hf hdir
  have run : Runs pub mac complete s m (a++b) t mt := ra.seq rb
  refine ⟨a++b,t,mt,run,?_,ordinary_run (by decide) run,?_⟩
  · unfold traceCost
    rw [VPVNP.RAMBuckets.cost_append]; change traceCost a+traceCost b ≤ _; omega
  · intro c hc j hj
    rw [bits c hc j hj, hs, resultBank, writeTotals_at _ _ _ _ _ _ (Nat.zero_le _) (by omega)]

/-- In every accepting execution, including executions of the subsequent bit encoder,
each claim of the current team agrees with the actual subtotal. -/
theorem complete_sound (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (hi : Input f pub m rs xs) {es t mt} (r : Runs pub mac complete s m es t mt) :
    ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j := by
  cases r with
  | atom h _ _ => cases h
  | seq check _ => exact stage_sound pub mac s m f rs xs hi check

/-- Under the machine-word bound the produced bit is the corresponding bit of the
natural sum, even when the final index offset uses many more bits. -/
theorem claimSum_val (f : Frame) (xs : List (List Bool)) (c : ℕ)
    (a : Fin f.teams → ℕ) (h : ∀ i, claimWord (w := w) f xs i.val c = word w (a i))
    (hfit : ∑ i, a i < 2^w) :
    (∑ i : Fin f.teams, claimWord (w := w) f xs i.val c).val = ∑ i, a i := by
  simp_rw [h]
  exact congrArg Fin.val (word_sum a) |>.trans (word_val _ _ hfit)

/-- The complete compiled table admits exactly its chronological tape of empty
choice lists. Every instruction event on a constructed run has positive sign. -/
theorem complete_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es} (r : Runs pub mac complete s m es t mt)
    (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (complete.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := complete) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := complete_unique r run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,r⟩,rfl⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionInverseDispatch

/-! # Exact effects and chronological choices of a sparse transmission dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- A skipped payload emits no guesses. An active payload emits its role's choice word. -/
def optionBits (role : Option Role) (k : ℕ) (bits : ℕ → Bool) : List Bool :=
  role.elim [] fun mode => mode.prefixBits k bits

/-- Exact choices in the forward dispatch of a permitted role. -/
theorem Decision.run_bits {D : Decision} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) {role : Option Role}
    (hrole : D.role s = some role) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready role pub s m bits) :
    ∃ es t, Runs pub macros D.code s m es t (finishedMemory role pub s m bits) ∧
      es.flatMap TeamRAM.Event.choices = optionBits role (s 11).val bits ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D with
  | invalid => cases hrole
  | skip => cases hrole; exact ⟨_,_,Runs.localStep _ rfl rfl,rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    cases hrole
    obtain ⟨es,t,r,hb,hl,hc⟩ := scan_runs_bits mode pub macros s m bits h1 h0 ok
    exact ⟨es,t,r,hb,fun i hi => (hl i hi.le).trans
      (Function.update_of_ne (fun he => by subst i; omega) ..),by simpa [Decision.depth,payloadCost] using hc⟩
  | test x y a b iha ihb =>
    by_cases eq : s x = s y
    · obtain ⟨es,t,r,bs,hl,hc⟩ := iha (by simpa [Decision.role,eq] using hrole)
      refine ⟨_,t,.ifEq (by rw [ite_eq_left eq]; exact r), by simpa [tick] using bs, hl, ?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega
    · obtain ⟨es,t,r,bs,hl,hc⟩ := ihb (by simpa [Decision.role,eq] using hrole)
      refine ⟨_,t,.ifEq (by rw [ite_eq_right eq]; exact r), by simpa [tick] using bs, hl, ?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega

/-- Every returning dispatch selected a valid role. Its chronological choice word gives
the local assignment, and each source comparison in its actual scan succeeded. -/
theorem Decision.sound (D : Decision) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (safe : ∀ mode, D.role s = some (some mode) → SafeScan mode pub s m)
    {es t mt} (r : Runs pub macros D.code s m es t mt) :
    ∃ role : Option Role, ∃ bits : ℕ → Bool, D.role s = some role ∧
      Ready role pub s m bits ∧ mt = finishedMemory role pub s m bits ∧
      es.flatMap TeamRAM.Event.choices = optionBits role (s 11).val bits ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D generalizing es t mt with
  | invalid => cases r with | atom ha => cases ha
  | skip =>
    have canon : Runs pub macros .nop s m [tick w] s m := Runs.localStep _ rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := canon.unique_of_deterministic (by decide) r
    exact ⟨none,fun _ => false,rfl,(fun _ h => by cases h),rfl,rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    obtain ⟨bits,hb,hm,hl,ok⟩ := scan_sound mode pub macros s m h1 h0 (safe mode rfl) r
    obtain ⟨fs,u,forward,fb,_,ct⟩ := scan_runs_bits mode pub macros s m bits h1 h0 ok
    have hb' : fs.flatMap TeamRAM.Event.choices ++ [] = es.flatMap TeamRAM.Event.choices ++ [] := by rw [hb,fb]
    have tag : ∀ i, (scan mode.bitCode).program.tag i = .native := by cases mode <;> decide
    have eq := (DiagonalResidueRAM.unique_returns tag forward r hb').1
    refine ⟨some mode,bits,rfl,ok,hm,hb,fun i hi => ?_,by simpa [Decision.depth,payloadCost,← eq] using ct⟩
    exact (hl i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  | test x y a b iha ihb =>
    change Runs _ _ (.ifEq x y a.code b.code) _ _ _ _ _ at r
    cases r with
    | atom ha => cases ha
    | @ifEq _ _ _ _ _ _ fs _ _ hr =>
      by_cases he : s x = s y
      · rw [ite_eq_left he] at hr
        obtain ⟨role,bits,sel,ok,hm,bs,hl,ct⟩ := iha
          (fun mode h => safe mode (by simpa [Decision.role,he] using h)) hr
        refine ⟨role,bits,by simpa [Decision.role,he] using sel,ok,hm,by simpa [tick] using bs,hl,?_⟩
        change 1+traceCost fs ≤ 1+max a.depth b.depth+_+1
        omega
      · rw [ite_eq_right he] at hr
        obtain ⟨role,bits,sel,ok,hm,bs,hl,ct⟩ := ihb
          (fun mode h => safe mode (by simpa [Decision.role,he] using h)) hr
        refine ⟨role,bits,by simpa [Decision.role,he] using sel,ok,hm,by simpa [tick] using bs,hl,?_⟩
        change 1+traceCost fs ≤ 1+max a.depth b.depth+_+1
        omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionChoiceMemory

/-! # Dependence of physical transmission memory on the chronological choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Only locally shared rows read the private assignment, exactly at their listed offsets. -/
theorem Range.choiceBits_eq_iff (row : Range w) (self : Word w) (a b : ℕ → Bool) :
    row.choiceBits self a = row.choiceBits self b ↔
      (row.selected self = some (some .sharedHere) → ∀ j < row.width.val, a j = b j) := by
  by_cases sel : row.selected self = some (some .sharedHere)
  · simp only [Range.choiceBits, sel, ite_true, true_implies, List.ofFn_inj]
    exact ⟨fun h j hj => congrFun h ⟨j,hj⟩, fun h => funext fun j => h j j.isLt⟩
  · simp [Range.choiceBits, sel]

/-- Equal chronological choices imply identical partial memory scans of the selected
role. The ignored choice tape of a data row can be arbitrary. -/
theorem Range.rangeMemory_congr_choices {row : Range w} {self : Word w} {mode : Role}
    (sel : row.selected self = some (some mode)) (pub : Arg → Word w) (m : Memory w)
    {a b : ℕ → Bool} (h : row.choiceBits self a = row.choiceBits self b) (k : ℕ)
    (hk : k ≤ row.width.val) :
    rangeMemory mode pub (row.bank self) m a k = rangeMemory mode pub (row.bank self) m b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, ih (Nat.le_of_succ_le hk)]
    cases mode with
    | sharedHere => rw [(row.choiceBits_eq_iff self a b).mp h sel k hk]
    | dataHere | sendData | receiveA | receiveB => rfl

/-- The row memory transformation factors through its finite list of actual choices. -/
theorem Range.apply_congr_choices (row : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → Bool} (h : row.choiceBits self a = row.choiceBits self b) :
    row.apply self pub m a = row.apply self pub m b := by
  unfold Range.apply
  cases sel : row.selected self with
  | none => rfl
  | some role =>
    cases role with
    | none => rfl
    | some mode => exact row.rangeMemory_congr_choices sel pub m h _ le_rfl

/-- The address and data-delivery checks also factor through the finite choice list. -/
theorem Range.allowed_congr_choices (row : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → Bool} (h : row.choiceBits self a = row.choiceBits self b) :
    row.allowed self pub m a ↔ row.allowed self pub m b := by
  suffices forward : ∀ x y : ℕ → Bool, row.choiceBits self x = row.choiceBits self y →
      row.allowed self pub m x → row.allowed self pub m y from ⟨forward a b h, forward b a h.symm⟩
  rintro x y eq ⟨role,sel,ok⟩
  refine ⟨role,sel,?_⟩
  intro mode hm j hj t hr ht h1 h0 hj'
  rw [← row.rangeMemory_congr_choices (hm ▸ sel) pub m eq j hj.le]
  exact ok mode hm j hj t hr ht h1 h0 hj'

/-- The fixed row lengths permit the chronological stream to be split uniquely, even
when it contains adjacent rows of length zero. -/
theorem tableChoiceBits_eq_iff (rows : ℕ → Range w) (self : Word w) (a b : ℕ → ℕ → Bool) (k : ℕ) :
    tableChoiceBits rows self a k = tableChoiceBits rows self b k ↔
      ∀ i < k, (rows i).choiceBits self (a i) = (rows i).choiceBits self (b i) := by
  induction k with
  | zero => simp [tableChoiceBits]
  | succ k ih =>
    have len : (tableChoiceBits rows self a k).length = (tableChoiceBits rows self b k).length := by
      rw [tableChoiceBits_length,tableChoiceBits_length]
    constructor
    · intro h i hi
      obtain ⟨earlier,last⟩ := List.append_inj (show
        tableChoiceBits rows self a k ++ (rows k).choiceBits self (a k) =
        tableChoiceBits rows self b k ++ (rows k).choiceBits self (b k) from h) len
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih.mp earlier i hi
      · exact last
    · intro h
      rw [tableChoiceBits, tableChoiceBits, ih.mpr (fun i hi => h i (hi.trans k.lt_succ_self)),
        h k k.lt_succ_self]

/-- Equal chronological streams of the entire directory determine every earlier memory
state, with no hypothesis on unused offsets in the two assignments. -/
theorem tableMemory_eq_of_choices (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → ℕ → Bool} {k : ℕ}
    (h : tableChoiceBits rows self a k = tableChoiceBits rows self b k) (i : ℕ) (hi : i ≤ k) :
    tableMemory rows self pub m a i = tableMemory rows self pub m b i := by
  have agree := (tableChoiceBits_eq_iff rows self a b k).mp h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tableMemory,tableMemory,ih (Nat.le_of_succ_le hi)]
    exact (rows i).apply_congr_choices self pub _ (agree i hi)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAEvaluator

/-! # Linking the signed diagonal evaluator's word instructions

The header reader leaves the saved branch bit at the address in register 9.
The unit branch tests all exterior words and the advised distinguished pin.
The evaluation branch performs the public placement, delivery and routing
passes before preparing owned-cell arguments and tallying their exponents.
The residue entry circuit is invoked once by team zero.

The assembler takes static finite instruction fragments for the description
transforms. Each one is inserted into the single instruction table. The
lemmas in this file concern this linkage and its native branch semantics.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM

/-- Only the team holding the matrix pins evaluates the final entry. -/
def leadEntry : Code := .block [
  readFrame 59 62 63 0, .constant 58 0, .ifEq 59 58 DiagonalResidueRAM.stagedReader .nop]

/-- The unit has no private choices. The whole exterior assignment is zero
and the distinguished team's column pin must equal the advised column. -/
def unit : Code := .seq unitLinks checkIdentityPins

/-- Public intervals become physical table entries; each team checks its
unused positions and both relay legs before receiving its local bit inputs. -/
def route : Code := .block [scheduleTable, checkPadding, checkRelays, transmitRanges]

/-- The evaluation path, in order of the concrete read and write dependencies.
The instruction fragments compute epoch placements, cube groups and transmission
intervals, local packet and cell arguments, and the verified occurrence records. -/
def evaluate (epochs groups arguments occurrences : Code) : Code := .block [
  preparePins, epochs, Packing.Directory.ISA.program, groups, route, arguments,
  callOwnedCells, occurrences, DiagonalTallyRAM.complete, leadEntry]

/-- Load the branch word saved by the broadcast scan, then take its unique
branch. The preceding reference scan has already checked the word is Boolean. -/
def select (eval : Code) : Code := .seq (.load 10 9) (.ifEq 10 0 unit eval)

/-- Assemble all fixed code and the public initialization into one word program. -/
def assemble (frame epochs groups arguments occurrences : Code) : Code := .block [
  bootFrame, readLiteralAdvice, frame, readBroadcast, select (evaluate epochs groups arguments occurrences)]

/-- The one physical memory read preceding the branch, including its actual value. -/
def branchRead {w : ℕ} (addr : ℕ) (m : Memory w) : TeamRAM.Event w :=
  ⟨.ordinary (some (addr,none)), [m addr], [], .plus⟩

/-- On the saved broadcast, running the selector amounts to two fixed unsigned
ticks followed by precisely the selected branch. This preserves the full trace,
including every private choice made in the evaluation branch. -/
theorem select_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) (eval : Code) (s : Bank w) (m : Memory w)
    (stable : f.Stable (readings s)) {es t mt} :
    Runs pub macros (select eval) s m es t mt ↔
      ∃ rest, es = branchRead f.dst m :: tick w :: rest ∧
        Runs pub macros (if (m f.dst).val = 0 then unit else eval)
          (Function.update s 10 (m f.dst)) m rest t mt := by
  have dst : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have zero : (s 0).val = 0 := stable.1
  have first := Runs.load pub macros 10 9 s m
  rw [dst] at first
  let z := Function.update s 10 (m f.dst)
  have guard : z 10 = z 0 ↔ (m f.dst).val = 0 := by
    simp only [z,Function.update_self,Function.update_of_ne (by decide : (0 : Reg) ≠ 10)]
    rw [←Fin.val_inj,zero]
  constructor
  · intro run
    obtain ⟨u,mu,fs,gs,rfl,load,branch⟩ := Runs.seq_iff.mp run
    obtain ⟨rfl,rfl,rfl⟩ := load.unique_of_deterministic rfl first
    obtain ⟨rest,rfl,body⟩ := CellDispatch.eq_split branch
    exact ⟨rest,rfl,by simpa only [←guard] using body⟩
  · rintro ⟨rest,rfl,run⟩
    exact first.seq (Runs.ifEq (by simpa only [←guard] using run))

/-- The linked table has no early accept instruction if all its static
description-transform fragments return normally. -/
theorem assemble_withoutAccept {frame epochs groups arguments occurrences : Code}
    (hf : frame.withoutAccept = true) (he : epochs.withoutAccept = true)
    (hg : groups.withoutAccept = true) (ha : arguments.withoutAccept = true)
    (ho : occurrences.withoutAccept = true) :
    (assemble frame epochs groups arguments occurrences).withoutAccept = true := by
  have boot : bootFrame.withoutAccept = true := by decide
  have advice : readLiteralAdvice.withoutAccept = true := by decide
  have broadcast : readBroadcast.withoutAccept = true := by decide
  have pin : preparePins.withoutAccept = true := by decide
  have dirs : Packing.Directory.ISA.program.withoutAccept = true := by decide
  have routed : route.withoutAccept = true := by decide
  have cells : callOwnedCells.withoutAccept = true := by decide
  have tally : DiagonalTallyRAM.complete.withoutAccept = true := by decide
  have lead : leadEntry.withoutAccept = true := by decide
  have one : unit.withoutAccept = true := by decide
  simp only [assemble, select, evaluate, Code.block, Code.withoutAccept,
    boot,advice,broadcast,pin,dirs,routed,cells,tally,lead,one,hf,he,hg,ha,ho,Bool.and_self]

/-- Every accepting execution of the assembled fixed opcode table follows its
prescribed stages from program counter zero, with its exact choice tape. -/
theorem execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {frame epochs groups arguments occurrences : Code}
    (hf : frame.withoutAccept = true) (he : epochs.withoutAccept = true)
    (hg : groups.withoutAccept = true) (ha : arguments.withoutAccept = true)
    (ho : occurrences.withoutAccept = true) {s : Bank w} {m bits es} :
    let c := assemble frame epochs groups arguments occurrences
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits :=
  Code.execute_iff_runs (assemble_withoutAccept hf he hg ha ho)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinIndex

/-! # The live and substituted columns in the physical evaluator

The identity branch compares the processor-tape index to the advised column. The
evaluation branch keeps the actual live index in H, while a separate binary guess
supplies I. All inactive substitution slots contain the encoded zero bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

private theorem word_bit_inj {b c : Bool} (hw : 1 < 2^w) (e : TeamTapeInputEmit.word w b.toNat = TeamTapeInputEmit.word w c.toNat) :
    b = c := by
  have hv := congrArg Fin.val e
  simp only [TeamTapeInputEmit.word, Fin.val_ofNat, Nat.mod_eq_of_lt ((Bool.toNat_le b).trans_lt hw),
    Nat.mod_eq_of_lt ((Bool.toNat_le c).trans_lt hw)] at hv
  cases b <;> cases c <;> simp_all

/-- With the actual initialized processor words and advised H* in RAM, the memory
criterion for the identity branch is exactly equality of the two finite bit functions
on team zero. Other teams perform no index comparison. -/
theorem Wiring.identityMatches_iff (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (hw : 1 < 2^w) (room : d ≤ r*(G.program.length+t)) :
    IdentityMatches (G.pinLayout u ibase hbase starbase) m ↔ (u = 0 → pin = advised) := by
  constructor
  · intro matched hu
    subst u
    funext i
    have e := matched rfl i.val i.isLt
    change m (livePinAddress (R+1) (G.program.length+t) link i.val) = m (starbase+i.val) at e
    rw [G.read_liveBit _ pin ext ibase hbase starbase m physical _ (i.isLt.trans_le room),
      reference i] at e
    apply word_bit_inj hw
    simpa [liveBit, i.isLt] using e
  · intro eqIndex hu x hx
    have hu' : u = 0 := Fin.ext hu
    have eq := congrFun (eqIndex hu') (⟨x,hx⟩ : Fin d)
    change m (livePinAddress (R+1) (G.program.length+t) link x) = m (starbase+x)
    rw [G.read_liveBit u pin ext ibase hbase starbase m physical _ (hx.trans_le room),
      reference ⟨x,hx⟩]
    have hx' : x < d := hx
    simpa only [liveBit, hu', ite_true, dite_eq_left hx'] using congrArg (fun b : Bool => TeamTapeInputEmit.word w b.toNat) eq

/-- The returning paths of the actual native identity branch exist precisely when the
live column equals the advised H* on its owner, with the formal width allowed to be zero. -/
theorem Wiring.identityPinIndex_iff (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (frame : Frame (G.pinLayout u ibase hbase starbase) (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w)
    (hs : (G.pinLayout u ibase hbase starbase).stride < 2^w)
    (hc : r*(G.program.length+t) < 2^w) (room : d ≤ r*(G.program.length+t))
    (fit : u = 0 → IdentityFits (G.pinLayout u ibase hbase starbase) w) :
    (∃ es z mz, Runs pub macros checkIdentityPins s m es z mz) ↔ (u = 0 → pin = advised) :=
  (checkIdentityPins_iff _ pub macros m s frame hframe (Nat.zero_lt_succ _) hs hc
    (fun hu ↦ fit (Fin.ext hu))).trans
    (G.identityMatches_iff u pin advised ext ibase hbase starbase m physical reference (by omega) room)

/-- Every independently selected column gives an actual native preparation. H receives
the genuine input on every active position, and I receives the chosen bit or a clamped
zero on every physical position. The trace records exactly the real guesses. -/
theorem Wiring.preparePinIndices (u : Fin (R+1)) (pin guess : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (frame : Frame (G.pinLayout u ibase hbase starbase) (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w)
    (hs : (G.pinLayout u ibase hbase starbase).stride < 2^w)
    (hc : r*(G.program.length+t) < 2^w) (room : d ≤ r*(G.program.length+t))
    (fit : LoopFits w (G.pinLayout u ibase hbase starbase))
    (sep : Separated (G.pinLayout u ibase hbase starbase)) :
    ∃ es z mz, Runs pub macros preparePins s m es z mz ∧
      traceCost es ≤ pinSetup.slots + 17*(r*(G.program.length+t)) + 1 ∧
      es.flatMap TeamRAM.Event.choices = (if u=0 then List.ofFn guess else []) ∧
      (∀ x < r*(G.program.length+t), mz (ibase+x) = TeamTapeInputEmit.word w (liveBit u guess x).toNat) ∧
      (u = 0 → ∀ i : Fin d, mz (hbase+i.val) = TeamTapeInputEmit.word w (pin i).toNat) := by
  let L := G.pinLayout u ibase hbase starbase
  let b := liveBit u guess
  obtain ⟨es,z,run,cost,choices,_⟩ := preparePins_run L pub macros m s b frame hframe
    (Nat.zero_lt_succ _) hs hc room fit
  refine ⟨es,z,_,run,cost,?_,?_,?_⟩
  · rw [choices]
    by_cases hu : u = 0
    · subst u
      simp [L,Wiring.pinLayout,b,liveBit]
    · have hv : u.val ≠ 0 := fun he ↦ hu (Fin.ext he)
      simp [L,Wiring.pinLayout,hu,hv]
  · intro x hx
    change preparedMemory L b m L.count (L.ibase+x) = _
    rw [preparedMemory_substitute L b m sep le_rfl hx]
    by_cases ha : L.active x
    · simp [ha,b]
    · have hb : liveBit u guess x = false := by
        by_cases hu : u = 0
        · have hn : ¬ x < d := fun h ↦ ha ⟨congrArg Fin.val hu,h⟩
          simp [liveBit,hu,hn]
        · simp [liveBit,hu]
      simp [ha,hb,TeamTapeInputEmit.word]
  · intro hu i
    have ha : L.active i.val := ⟨congrArg Fin.val hu,i.isLt⟩
    have hi := i.isLt.trans_le room
    change preparedMemory L b m L.count (L.hbase+i.val) = _
    rw [preparedMemory_liveCopy L b m sep le_rfl hi ha]
    change m (livePinAddress (R+1) (G.program.length+t) link i.val) = _
    rw [G.read_liveBit u pin ext ibase hbase starbase m physical i.val hi]
    simp [liveBit,hu,i.isLt]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionExteriorWire

/-! # Physical link reads of the wired signed contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- A surviving processor input in the true RAM image reads exactly the common
summation variable at the queried partner and flat link position. -/
theorem Wiring.read_exterior (u v : Fin (R + 1)) (hd : u ≠ v) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (pos : Fin (r * link)) :
    m (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      TeamTapeInputEmit.word w (ext (blockOf u v hd, pos.divNat, pos.modNat)).toNat := by
  have hn : v.val ≠ u.val := fun h => hd (Fin.ext h.symm)
  exact (physical.exterior v.val pos.val u.isLt v.isLt hn pos.isLt).trans
    (exteriorRows_word w u v hd pos.divNat pos.modNat (assignments ext (fun _ (_ : Edge) => false)))

/-- At every positive machine word width the bit read by the routing ISA is its
ordinary Boolean value, with no modular truncation. -/
theorem Wiring.read_exterior_val (hw : 0 < w) (u v : Fin (R + 1)) (hd : u ≠ v)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (m : Memory w) (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (pos : Fin (r * link)) :
    readings m (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      (ext (blockOf u v hd, pos.divNat, pos.modNat)).toNat := by
  rw [readings, G.read_exterior u v hd pin ext ibase hbase starbase m physical pos]
  change _ % 2 ^ w = _
  apply Nat.mod_eq_of_lt
  have htwo : 1 < 2 ^ w := Nat.one_lt_pow hw.ne' (by decide)
  cases ext (blockOf u v hd, pos.divNat, pos.modNat) with
  | false => exact Nat.two_pow_pos w
  | true => exact htwo

/-- Opposite team memories at the two ends of the same physical link contain
equal words, even with different scratch bases and subsequent scratch states. -/
theorem Wiring.read_exterior_swap (u v : Fin (R + 1)) (hd : u ≠ v) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (iu hu su iv hv sv : ℕ) (mu mv : Memory w)
    (pu : (G.processorFields u pin ext iu hu su).ContainsInput mu)
    (pv : (G.processorFields v pin ext iv hv sv).ContainsInput mv)
    (pos : Fin (r * link)) :
    mu (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      mv (physicalBitAddress v.val (R + 1) (G.program.length + t) link u.val pos.val) := by
  rw [G.read_exterior u v hd pin ext iu hu su mu pu pos,
    G.read_exterior v u hd.symm pin ext iv hv sv mv pv pos, blockOf_swap u v hd]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSafe

/-!
# Address safety for the transmitted bits of a range

The peer and the ordinal are the ones loaded from the directory. The actual address
program reads the frame and offset arrays in the current memory. Destination separation
preserves these arrays throughout the scan. A data sender still performs its explicit
bit comparison on the real source and the computed physical endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The initial physical routing arrays and their publicly allocated address bounds. -/
structure Schedule (f : BroadcastFrame) (width : Fin f.teams → Fin f.teams → ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- Values at the actual addresses of the seven frame fields. -/
  frame : f.At (readings pub) (readings m)
  /-- Physical input, frame and header-copy allocations fit the word width. -/
  fit : f.Fits w (readings pub 0)
  /-- The ordered prefix and oriented load tables encode the round-robin schedule. -/
  table : AddressTables fit.three width (readings pub) (readings m)
  /-- Allocated end of the cubic prefix array. -/
  triple : frameField (readings pub) (readings m) 17 + f.teams^3 ≤ 2^w
  /-- Allocated end of the square oriented-load array. -/
  pair : frameField (readings pub) (readings m) 18 + f.teams^2 ≤ 2^w
  /-- Both oriented lists and the broadcast fit into each incident physical block. -/
  capacity : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity

/-- Retaining the addressed routing cells preserves every numerical and table fact. -/
theorem Schedule.of_keeps {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m m' : Memory w} (a : Schedule f width pub m)
    (keep : KeepsSchedule (readings pub) f.teams (readings m) (readings m')) :
    Schedule f width pub m' :=
  ⟨keep.broadcast a.frame, a.fit, keep.addressTables a.table,
    (keep.field (by decide : 17 ≤ 25)) ▸ a.triple, (keep.field (by decide : 18 ≤ 25)) ▸ a.pair, a.capacity⟩

/-- The finite directory range occupies consecutive in-range ordinals in the appropriate
unordered demand list. -/
structure ScheduledRange (f : BroadcastFrame) (width : Fin f.teams → Fin f.teams → ℕ)
    (r : Range w) : Prop where
  /-- First team is within the physical cluster. -/
  first : r.teamA.val < f.teams
  /-- Second team is within the physical cluster. -/
  second : r.teamB.val < f.teams
  /-- Nonlocal ordinals fit in the endpoint pair's whole demand list. -/
  demand : r.teamA ≠ r.teamB → r.ordinal.val+r.width.val ≤
    Routing.demand width ⟨r.teamA.val, first⟩ ⟨r.teamB.val, second⟩
  /-- Forming an ordinal for any transmitted bit fits in its native word. -/
  word : r.teamA ≠ r.teamB → r.ordinal.val+r.width.val ≤ 2^w

/-- Forming the peer and ordinal registers and then running the complete endpoint-address
routine is safe for any actual bit in the mathematical demand list. -/
theorem endpoint_safe_of_schedule {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} (a : Schedule f width pub m) (s : Bank w)
    (peer : Reg) (v : Fin f.teams) (hv : (s peer).val = v.val)
    (hd : f.team ≠ v.val) (hword : (s 15).val+(s 16).val < 2^w)
    (hj : (s 15).val+(s 16).val < Routing.demand width ⟨f.team,a.fit.own⟩ v) :
    (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s) := by
  let state := Function.update (Function.update (readings s) (30 : Reg) (readings s peer))
    (31 : Reg) (readings s 15+readings s 16)
  have hs30 : state 30 = v.val := by simpa only [state, Function.update_of_ne (by decide : (30 : Reg) ≠ 31),
    Function.update_self] using (show readings s peer = v.val from hv)
  have hs31 : state 31 = (s 15).val+(s 16).val := Function.update_self ..
  have room := endpointLegRoom f a.frame a.fit a.table a.triple a.pair a.capacity v hd _ hj
  have teams := a.frame.2.1
  have endSafe := endpointAddress_safe (readings pub) (readings m) state
    (teams ▸ a.fit.three) ((m ((pub 0).val+1)).isLt) (by rw [hs30,hs31]; exact room)
  change True ∧ addressOpFits w .add (readings s 15) (readings s 16) ∧ _
  exact ⟨trivial, hword, endSafe⟩

private def remote : Role → Prop
  | .sendData | .receiveA | .receiveB => True
  | _ => False

private def peerReg : Role → Reg
  | .receiveB => 9
  | _ => 10

private def peerWord (r : Range w) : Role → Word w
  | .receiveB => r.teamA
  | _ => r.teamB

/-- The real decision tree chooses the opposite endpoint whenever it dispatches a
nonlocal role, including on the data sender and on both orientations of a shared bit. -/
private theorem selected_remote {r : Range w} {self : Word w} {mode : Role}
    (sel : r.selected self = some (some mode)) (hr : remote mode) :
    r.teamA ≠ r.teamB ∧
      ((self = r.teamA ∧ peerWord r mode = r.teamB) ∨ (self = r.teamB ∧ peerWord r mode = r.teamA)) := by
  change (if r.kind = 0 then
    (if self = r.teamA then (if r.teamA = r.teamB then some (some .sharedHere) else some (some .receiveA))
     else (if self = r.teamB then some (some .receiveB) else some none))
    else if r.kind = 1 then
      (if self = r.teamA then (if r.teamA = r.teamB then some (some .dataHere) else some (some .sendData))
       else (if self = r.teamB then some (some .receiveB) else some none))
    else none) = some (some mode) at sel
  split_ifs at sel <;> simp_all [peerWord, remote]
  all_goals (subst mode; simp_all <;> grind)

private theorem peerReg_eq (r : Range w) (mode : Role) (t : Bank w) (hr : rangeBank t = r) :
    t (peerReg mode) = peerWord r mode := by
  cases mode <;> first | exact congrArg Range.teamA hr | exact congrArg Range.teamB hr

/-- Address safety for the bit in register 16 after loading a well-formed descriptor.
No arithmetic or endpoint acceptance premise appears here. -/
theorem Role.addressSafe_of_schedule {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} (a : Schedule f width pub m) {r : Range w}
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team) (mode : Role)
    (sel : r.selected self = some (some mode)) (t : Bank w) (hrow : rangeBank t = r)
    (hj : (t 16).val < r.width.val) : mode.addressSafe pub t m := by
  by_cases rem : remote mode
  · obtain ⟨hne, hends⟩ := selected_remote sel rem
    have hp := peerReg_eq r mode t hrow
    have ho : (t 15).val = r.ordinal.val := congrArg (fun (q : Range w) => q.ordinal.val) hrow
    have hw : (t 15).val+(t 16).val < 2^w := by have := span.word hne; omega
    have sd := span.demand hne
    have ep : (endpoint (peerReg mode)).safeReadOnly w (readings pub) (readings m) (readings t) := by
      rcases hends with ⟨rfl,e⟩ | ⟨rfl,e⟩
      · have hf : (⟨f.team, a.fit.own⟩ : Fin f.teams) = ⟨r.teamA.val, span.first⟩ := Fin.ext hs.symm
        apply endpoint_safe_of_schedule a t (peerReg mode) ⟨r.teamB.val, span.second⟩
          (congrArg Fin.val (hp.trans e)) (hs ▸ Fin.val_ne_of_ne hne) hw
        rw [hf, ho]
        omega
      · have hf : (⟨f.team, a.fit.own⟩ : Fin f.teams) = ⟨r.teamB.val, span.second⟩ := Fin.ext hs.symm
        apply endpoint_safe_of_schedule a t (peerReg mode) ⟨r.teamA.val, span.first⟩
          (congrArg Fin.val (hp.trans e)) (hs ▸ Fin.val_ne_of_ne hne.symm) hw
        rw [hf, ho]
        have symm (u v : Fin f.teams) : Routing.demand width u v = Routing.demand width v u := by
          by_cases he : u = v
          · subst v; rfl
          · simp [Routing.demand, he, Ne.symm he, min_comm u v, max_comm u v]
        rw [symm]
        omega
    cases mode <;> first | exact ep | trivial
  · cases mode <;> simp_all [remote,Role.addressSafe]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end
