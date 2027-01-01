module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0182
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0147
public import OAI.Computability.BorderVNP.PlaneProof.S0101

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionInputEntry

/-! # Pinned processor startup from the signed contraction word and empty workspace -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput

/-- Bit count of the tagged row address and bucket capacity. -/
def setupWidth (w n : ℕ) : ℕ := (2*w+1) + (2*Nat.clog 2 (n+1)+1)

/-- Each processor's setup fields have equal length regardless of their encoded values. -/
theorem length_setupBits (w n start H : ℕ) : (Entry.setupBits w n start H).length = setupWidth w n := by
  simp [Entry.setupBits, TeamTapeInput.digits, Evaluator.InputBank.length_fieldBits, setupWidth]

/-- Public record cursor and buffer parameters followed by the remaining arbitrary bits. -/
def entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) : Fin (setupWidth w n+a) → Bool :=
  let bits := Entry.setupBits w n start H ++ List.ofFn free
  fun j => bits[j.val]'(by simp [bits, length_setupBits])

/-- Enumerating a site's startup tail gives the precise public parameters and advice bytes. -/
theorem ofFn_entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) :
    List.ofFn (entryTail w n start H free) = Entry.setupBits w n start H ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,length_setupBits,List.length_ofFn]
  · intros; simp [entryTail]

/-- Literal width including the program, both input cuts, record parameters and free bits. -/
def entryLiteral (p : UniversalMachine.Program) (w n a : ℕ) : ℕ :=
  (programPrefix p).length + (cutWidth n+(setupWidth w n+a))

/-- The actual distance between starts of adjacent RAM initialization rows. -/
def entryStride (p : UniversalMachine.Program) (w n a R link : ℕ) : ℕ :=
  2*entryLiteral p w n a + R*link

variable {R r a inner : ℕ} {Edge : Type}

/-- Wiring from which the real signed processor reads all four initialization parameters,
including its globally addressed row start. -/
def entryWiring (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ)
    (fit : entryStride p w n a R link + inner ≤ n) :
    Wiring R r (cutWidth n + (setupWidth w n + a)) d link inner n Edge :=
  tapeWiring p (fun u j => entryTail w n (j.val*entryStride p w n a R link) H (free u j))
    interior d link n fit

/-- With every workspace stack empty, the real fixed entry table turns the site's
signed input word into its globally addressed record buffer and retains its actual
interior link bits and remaining literal advice. -/
theorem entryWiring_start_full (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ) (hw : 2 ≤ w) (hH : H ≤ n)
    (fit : entryStride p w n a R link + inner ≤ n) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (ibase hbase starbase : ℕ) :
    let G := entryWiring p free interior d link n w H fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let data := fields.row j
    let route := List.ofFn (fun i => (interior j i).elim false int)
    let start := j.val * entryStride p w n a R link
    let pad := List.replicate (n-(entryStride p w n a R link+inner)) false
    2*(start+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
      ∃ k out, k ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
          (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
        Entry.program.Runs k (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
        TeamTapeInputEmit.Ready hw H (start+data.length) [] (TeamTapeInputEmit.records w start data)
          (out ∘ Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out (.inl (.cut .incident)) = route ∧
        out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w start) ∧
        out (.inl (.peek .input)) = List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad ∧
        out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
        out (.inr .bucket) = List.replicate H true := by
  intro G fields data route start pad room cap
  let width := entryLiteral p w n a
  have he : (fields.exterior j).flatten.length = R*link := by
    simpa only [fields,G,entryWiring,Wiring.pinLayout,tapeWiring,Nat.add_sub_cancel] using fields.exterior_length j
  have hp : (fields.pins j).length = width := fields.pins_length j
  have hr : route.length = inner := List.length_ofFn
  have hs : width+(fields.exterior j).flatten.length+(fields.pins j).length+route.length ≤ n := by
    rw [he,hp,hr]
    change 2*width+R*link+inner ≤ n at fit
    omega
  have hc : (programPrefix p).length+4*Nat.clog 2 (n+1)+2+(Entry.setupBits w n start H ++ List.ofFn (free u j)).length = width := by
    simp [width,entryLiteral,cutWidth,length_setupBits,Nat.add_assoc]
  have run := Entry.runs hw p n width start H (List.ofFn (free u j)) (fields.pins j) route (fields.exterior j) hH hc hs
  have hdata : data = TeamTapeInput.inputData
      (programPrefix p ++ parameters (digits n (2*width+R*link)) (digits n inner) ++
        (Entry.setupBits w n start H ++ List.ofFn (free u j))) (fields.exterior j) (fields.pins j) := by
    change TeamTapeInput.inputData (programPrefix p ++ List.ofFn (cutTail _ _ _ _)) _ _ = _
    rw [ofFn_cutTail, ofFn_entryTail, List.append_assoc]
    rfl
  dsimp only at run
  rw [he,hp,hr,show width+R*link+width = 2*width+R*link by omega,←hdata] at run
  obtain ⟨k,out,hk,read,ready,hroute,hstart,hpeek,hbits,hhigh,hscratch,hbucket⟩ := run room cap
  have raw := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = data ++ route ++ pad at raw
  exact ⟨k,out,hk,raw ▸ read,ready,hroute,hstart,hpeek,hbits,hhigh,hscratch,hbucket⟩

/-- The record buffer and two remaining input streams after physical startup. -/
theorem entryWiring_start (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ) (hw : 2 ≤ w) (hH : H ≤ n)
    (fit : entryStride p w n a R link + inner ≤ n) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (ibase hbase starbase : ℕ) :
    let G := entryWiring p free interior d link n w H fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let data := fields.row j
    let route := List.ofFn (fun i => (interior j i).elim false int)
    let start := j.val * entryStride p w n a R link
    let pad := List.replicate (n-(entryStride p w n a R link+inner)) false
    2*(start+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
      ∃ k out, k ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
          (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
        Entry.program.Runs k (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
        TeamTapeInputEmit.Ready hw H (start+data.length) [] (TeamTapeInputEmit.records w start data)
          (out ∘ Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out (.inl (.cut .incident)) = route ∧
        out (.inl (.peek .input)) = List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad := by
  intro G fields data route start pad room cap
  obtain ⟨k,out,hk,read,ready,hroute,_,hpeek,_⟩ :=
    entryWiring_start_full p free interior d link n w H hw hH fit u j pin ext int
      ibase hbase starbase room cap
  exact ⟨k,out,hk,read,ready,hroute,hpeek⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistency

/-! # Unique physical team histories of native signed-RAM paths

The charged per-processor executions fix the greedy blocks and all register frames.
The actual input/output rows fix all interior sorter and boundary bits. Together these
checks establish both directions of native path correctness and preserve the signed
path contribution, including a legitimate zero weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamContraction.Wires
open TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- The locally charged events and real shared bits validating a specified finite path.
The trace specifies its entire choice list, including the internal native choices of
each private call. The old-word and record correctness is decided by the physical sorter. -/
def RawHistory.Valid (z : RawHistory teams r w e) (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) (es : List (Event w)) (bits : List (List Bool)) : Prop :=
  Scheduled P pub lib start H limit cap es z.blocks z.frames ∧ es.map Event.choices = bits ∧
    z.WireChecks (initial (packed w start.pc.val) start.reg) input hw hc

private theorem valid_block_cost {α : Type*} {f : α → ℕ} {H : ℕ} {bs : List (List α)}
    (h : Team.ValidBlocks f H bs) : ∀ b ∈ bs, RAMBuckets.cost f b ≤ H := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.1
    · exact ih h.2 _ hx

private theorem scheduled_size (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (fits : p ≤ 2^w) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (es : List (Event w))
    (bound : ∀ z ∈ es, z.action.extra ≤ cap.val)
    (own : ∀ j, (input j).length ≤ 3*H.val) (space : 2*H.val ≤ 2^e)
    (blocks : Fin teams → List (Event w)) (out : Fin teams → Frame w r)
    (h : Scheduled P pub lib start H limit cap es blocks out) :
    ∀ j, (realRows input blocks j).length ≤ 4*2^e := by
  obtain ⟨flat,charged,_⟩ := h
  have hb := (charged.spec fits (fun z hz => bound z (flat ▸ hz))).1
  intro j
  have costJ := valid_block_cost hb _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  exact (realRows_length_le input blocks j H.val (own j) costJ).trans (by omega)

/-- Each passing complete physical history yields a true accepting RAM computation.
Soundness is for every individual witness, without a uniqueness assumption. -/
theorem RawHistory.execute_of_valid (z : RawHistory teams r w e) (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hr : 0 < teams) (fits : p ≤ 2^w)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (header : (List.ofFn input).flatten.length ≤ 2^w) (own : ∀ j, (input j).length ≤ 3*H.val)
    (space : 2*H.val ≤ 2^e) (es : List (Event w)) (bits : List (List Bool))
    (bound : ∀ x ∈ es, x.action.extra ≤ cap.val) (time : cost es ≤ limit.val)
    (ok : z.Valid P pub lib start H limit cap input hw hc es bits) :
    execute (P.fetch pub lib) start (inputMemory w input) bits = some es ∧
      z.links = canonicalLinks hw (internalFrames z.frames) (array e input z.blocks) := by
  obtain ⟨sched,choices,wires⟩ := ok
  have flat := sched.1
  have charged := sched.2.1
  have ne : List.ofFn z.blocks ≠ [] := by simp [List.ofFn_eq_nil_iff,hr.ne']
  have loc := charged.local_initial fits ne
  have clock : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w := by rw [flat]; have := limit.isLt; omega
  have size := scheduled_size P pub lib fits start H limit cap input es bound own space _ _ sched
  have result := (z.wireChecks_iff_execute _ input hr hw hc loc clock header size).mp wires
  rw [flat,choices] at result
  exact ⟨result.2,result.1⟩

/-- A genuine bounded accepting computation extends to one and only one full history:
the actual greedy finite-PC rows, their complete outgoing frames, and every physical
shared sorting and register bit. Every path retains its native choices and sign. -/
theorem execute_iff_unique_rawHistory (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hr : 0 < teams) (fits : p ≤ 2^w)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (header : (List.ofFn input).flatten.length ≤ 2^w) (own : ∀ j, (input j).length ≤ 3*H.val)
    (space : 2*H.val ≤ 2^e) (es : List (Event w)) (bits : List (List Bool))
    (bound : ∀ x ∈ es, x.action.extra ≤ cap.val) (time : cost es ≤ limit.val)
    (capacity : cost es ≤ teams*(H.val-cap.val)) :
    execute (P.fetch pub lib) start (inputMemory w input) bits = some es ↔
      ∃! z : RawHistory teams r w e, z.Valid P pub lib start H limit cap input hw hc es bits := by
  constructor
  · intro native
    obtain ⟨loc,_,choices⟩ := execute_spec native
    obtain ⟨⟨blocks,out⟩,sched,unique⟩ :=
      TeamSite.existsUnique_schedule P pub lib H limit cap fits hr start es loc bound time capacity
    change Scheduled P pub lib start H limit cap es blocks out at sched
    let z : RawHistory teams r w e := ⟨blocks,out,canonicalLinks hw (internalFrames out) (array e input blocks)⟩
    have flat := sched.1
    have loc' : Local (P.fetch pub lib) start (List.ofFn z.blocks).flatten := flat ▸ loc
    have clock : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w := by rw [show z.blocks = blocks from rfl,flat]; have := limit.isLt; omega
    have size := scheduled_size P pub lib fits start H limit cap input es bound own space _ _ sched
    refine ⟨z,⟨sched,choices,(z.wireChecks_iff_execute _ input hr hw hc loc' clock header size).mpr ⟨rfl,?_⟩⟩,?_⟩
    · simpa only [z,flat,choices] using native
    · rintro ⟨other,frames,links⟩ ok
      have eq := unique (other,frames) ok.1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have link := (RawHistory.execute_of_valid _ P pub lib start H limit cap input hr fits hw hc header own space
        es bits bound time ok).2
      exact congrArg (RawHistory.mk other frames) link
  · rintro ⟨z,ok,_⟩
    exact (z.execute_of_valid P pub lib start H limit cap input hr fits hw hc header own space es bits bound time ok).1

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorWeightSegments

/-! # Neutral loader, track sweeps and cleanup in the field processor

The accumulated field element is carried by the same elementary transitions of
the existing private compiler. Only an accepting ready row will change it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP.RAMTape TeamSite TeamPrivateTape TeamPrivateFragment
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0078 (ambient install_eq)
variable {Q Γ : Type} {m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Field instrumentation of the exact private compiler before its installation. -/
noncomputable def privateCode (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) :=
  FieldStack.productCode (TeamPrivateCompiler.code M.alphabet M.digit M.inputTape M.table M.start) (privateFactor M w)

omit [Field F] in
private theorem rename_acc {K L Q R : Type} (op : StackOp K Q) (ports : K → L) (labels : Q → R) (acc : F) :
    (op.rename ports labels).rename id (fun q => (q,Fintype.equivFin F acc)) =
      op.rename ports (fun z => (labels z,Fintype.equivFin F acc)) := by cases op <;> rfl

/-- The synchronized tracks update and move at the signed compiler's original cost.
No control internal to this sweep updates the field value. -/
theorem sweep (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (c : Command Q (m*g))
    (t : Fin (m*g) → Track) (acc : F) :
    StackRuns (privateCode M w) (2*(m*g)+1)
      (.run (.inl (.sweep c 0 (heads t))),Fintype.equivFin F acc) (ambient t)
      (.run (.inl (.ready c.next (heads (c.apply t)))),Fintype.equivFin F acc) (ambient (c.apply t)) := by
  let T := trackTable M.alphabet M.table
  let dummy : Table Q (m*g) := fun _ _ => .halt false false
  let label := fun q : State Q (m*g) => (TeamPrivateCompiler.Control.run (.inl q),Fintype.equivFin F acc)
  have r := (sweep_run dummy c t).lift Sum.inr Sum.inr_injective label (ambient t) (target := privateCode M w) (by
    intro q hc
    have neutral : privateFactor M w (.run (.inl q)) = 1 := by
      cases q <;> first | rfl | simp [dummy,TeamPrivateTape.code] at hc
    have same : TeamPrivateTape.code T q = TeamPrivateTape.code dummy q := by
      cases q <;> first | rfl | simp [dummy,TeamPrivateTape.code] at hc
    simp only [privateCode,FieldStack.productCode,label,Equiv.symm_apply_apply,neutral,mul_one,
      TeamPrivateCompiler.code,TeamPrivateFragment.rows]
    dsimp only [T] at same
    rw [same]
    cases op : TeamPrivateTape.code dummy q <;> first
      | exact rename_acc _ _ _ _
      | simp [op,StackOp.returns] at hc)
  simpa only [install_eq,label] using r

/-- All private cleanup ports are cleared with the accumulator preserved. -/
theorem cleanup (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (out : Option Bool)
    (t : Fin (m*g) → Track) (acc : F) :
    StackRuns (privateCode M w) (TeamPrivateCleanup.steps (bank t))
      (.run (.inr (out,(TeamPrivateCleanup.all (Port (m*g))).body.entry)),Fintype.equivFin F acc) (ambient t)
      (.result out,Fintype.equivFin F acc) (fun _ => []) := by
  let label : (TeamPrivateCleanup.all (Port (m*g))).State → FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F := fun z =>
    (TeamPrivateCompiler.Control.run (.inr (out,z)),Fintype.equivFin F acc)
  have r := TeamPrivateCleanup.all_linked (privateCode M w) Sum.inr Sum.inr_injective label
    (.result out,Fintype.equivFin F acc) (ambient t) (by
    intro q
    simp only [privateCode,FieldStack.productCode,label,privateFactor,Equiv.symm_apply_apply,mul_one,
      TeamPrivateCompiler.code,TeamPrivateFragment.rows,rename_acc]
    congr 1
    funext v
    cases v <;> rfl)
  have he : installStacks Sum.inr (ambient t) (fun _ => []) = fun _ => [] := by
    funext k; cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rwa [he] at r

/-- The physical loader accepts any binary word, preserving the current field element. -/
theorem load (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (bits : List Bool) (acc : F) :
    let t := tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape bits)
    StackRuns (privateCode M w) (TeamPrivateInput.steps g bits)
      (.load .start,Fintype.equivFin F acc) (TeamPrivateInput.initial bits)
      (.run (.inl (.ready M.start (heads t))),Fintype.equivFin F acc) (ambient t) := by
  let lab : TeamPrivateInput.State g → FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F := fun z => (TeamPrivateCompiler.Control.load z,Fintype.equivFin F acc)
  let enter : (Fin (m*g) → Bool) → FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F := fun bs => (TeamPrivateCompiler.Control.run (.inl (.ready M.start bs)),Fintype.equivFin F acc)
  apply TeamPrivateInput.native_runs M.alphabet M.digit M.inputTape bits (privateCode M w) lab enter
  intro q hc
  have eq (v : TeamPrivateInput.State g) :
      TeamPrivateInput.withHead M.alphabet M.digit M.inputTape lab enter v =
      (TeamPrivateInput.withHead M.alphabet M.digit M.inputTape TeamPrivateCompiler.Control.load
        (fun bs => .run (.inl (.ready M.start bs))) v,Fintype.equivFin F acc) := by cases v <;> rfl
  have hload : TeamPrivateInput.withHead M.alphabet M.digit M.inputTape lab enter q = lab q := by
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at hc
  rw [hload]
  simp only [privateCode,FieldStack.productCode,lab,privateFactor,Equiv.symm_apply_apply,mul_one,
    TeamPrivateCompiler.code,rename_acc]
  congr 1
  funext v
  exact (eq v).symm

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorBank

/-! # Shared processor stacks after parsing the physical input

Time-zero initialization writes directly to the same record buffer used by ordinary
instructions and private calls. The fixed literal fills the public words and clock
limits. The incident handoff decoder then fills the initially empty ISA registers and
elapsed clock, without changing the sorter metadata or comparison wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Bank

open VPVNP BurstRAM RAMTape Layout TeamTapeSorting
open RAMSerialization (WordRecord)

variable {r k d w : ℕ}

/-- All of the raw parser's retained stacks, with the processor work area still empty. -/
def fromEntry (s : Stacks TeamTapeInput.Entry.Port) : Stacks (Layout.Port r k d)
  | .route (.inr (.entry p)) => s p
  | _ => []

/-- Public and constant words loaded before the incident handoff is decoded.
Architectural registers and the incoming elapsed time have empty destinations. -/
def preClock (pub : Fin k → Word w) (H limit max : Word w) : Stacks (TeamLocalClock.Port r k)
  | .isa (.pub i) => wordBits (pub i)
  | .isa .persistent | .meter .persistent => wordBits (0 : Word w)
  | .meter (.reg i) => ![wordBits H,wordBits limit,[],wordBits (0 : Word w),
      wordBits (1 : Word w),wordBits (0 : Word w)] i
  | .maxBurst => wordBits max
  | _ => []

/-- Loaded clock words, unary frame geometry and the unconsumed portions of the physical
streams. All other input-parser stacks, including the actual record buffer, are retained. -/
def loaded (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w) (H limit max : Word w)
    (literalTail wires marks ingress egress : List Bool) : Stacks (Layout.Port r k d)
  | .route (.inr (.entry (.inl (.peek .input)))) => literalTail
  | .route (.inr (.entry (.inl (.cut .incident)))) => wires
  | .work (.clock u) => preClock pub H limit max u
  | .width => List.replicate w true
  | .frameWidth => marks
  | .incoming => ingress
  | .outgoing => egress
  | u => fromEntry s u


variable (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w) (H limit max : Word w)
    (literalTail wires marks ingress egress : List Bool)

/-- The three subprograms see the same pre-decoding bank. In particular the PC, each
architectural register, and the elapsed clock are empty until the frame is read. -/
theorem startup_view :
    (loaded (r := r) (d := d) s pub H limit max literalTail wires marks ingress egress ∘ endpoint ∘
      Endpoint.startup) = TeamLocalClock.Startup.input pub H limit max ingress := by
  symm
  apply installStacks_frame TeamLocalClock.Startup.codecPorts_injective
  · intro i
    cases i with
    | field i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · refine Fin.lastCases ?_ (fun j => ?_) j <;>
          simp [TeamLocalClock.Startup.codecPorts, TeamLocalClock.Startup.fieldPort,
            Function.comp_def, Endpoint.startup, endpoint, site, loaded, preClock,
            TeamTapeHandoff.Codec.incoming]
    | _ => rfl
  · intro u hu
    cases u with
    | wire => exact (hu .wire rfl).elim
    | width => exact (hu .width rfl).elim
    | tmp => exact (hu .tmp rfl).elim
    | tag => exact (hu .tag rfl).elim
    | pc => exact (hu (.field 0) rfl).elim
    | clock x =>
      cases x with
      | isa v =>
        cases v with
        | reg j =>
          exact (hu (.field j.castSucc.succ) (by simp [TeamLocalClock.Startup.codecPorts,
            TeamLocalClock.Startup.fieldPort])).elim
        | logPort j => cases j <;> rfl
        | _ => rfl
      | meter v =>
        cases v with
        | reg j =>
          have ne : j ≠ 2 := by
            rintro rfl
            exact hu (.field (Fin.last r).succ) (by simp [TeamLocalClock.Startup.codecPorts,
              TeamLocalClock.Startup.fieldPort])
          fin_cases j <;> first | rfl | contradiction
        | logPort j => cases j <;> rfl
        | pub j => exact Fin.elim0 j
        | _ => rfl
      | _ => rfl

/-- The initial word records emitted from this site's own input tape are the starting
prefix for all subsequent read, write, and private-burst operations. -/
theorem workReady {hw : 2 ≤ w+1} {capacity a : ℕ} {bits : List Bool}
    {rs : List (WordRecord (w+1))}
    (ready : TeamTapeInputEmit.Ready hw capacity a bits rs
      (s ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit)) :
    Work.Ready hw capacity rs
      (loaded (r := r) (d := d) s pub H limit max literalTail wires marks ingress egress ∘ site) := by
  refine ⟨fun _ => Nat.zero_le _, rfl, fun _ => Nat.zero_le _, ready.buffer,
    ready.fields, ?_, rfl, rfl, fun _ => rfl⟩
  intro i
  cases i <;> exact Nat.zero_le _

variable {m g n e D : ℕ}

/-- The retained sorter geometry and parser scratch prepare both virtual lanes on
the physical owner. The public and wire streams may have arbitrary unused suffixes. -/
theorem routeReady (f : Fields D e (w+1)) (v : Word D) (other : Option (Word D))
    (literal : ∃ t, literalTail = TeamTapeInputRoute.metadataBits n e (w+1) v other ++ t)
    (incident : ∃ t, wires = TeamTapeInputRoute.ownerBits f v other ++ t)
    (width : (s (.inr .start)).length = w+1) (bucket : (s (.inr .bucket)).length = 2^e)
    (bits : s (.inl .bits) = []) (high : s (.inl .high) = []) (scratch : s (.inl .scratch) = []) :
    RouteReady n f v other (loaded (r := r) (d := m*g) s pub H limit max literalTail wires marks ingress egress) :=
  ⟨literal,incident,width,bucket,rfl,bits,high,scratch,rfl,rfl,fun _ _ => rfl,fun _ => rfl⟩

end TeamSite.Processor.Bank

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamTapeSorting

variable {r k m g d e w n : ℕ}

/-- Endpoint work can write the record buffer but cannot change the sorter's raw
comparison wires, parameters, or parsing workspace. -/
theorem RouteReady.installEndpoint {f : Fields d e w} {v other}
    {s : Stacks (Layout.Port r k (m*g))} (ready : RouteReady n f v other s)
    (out : Stacks (Endpoint.Port r k (m*g))) :
    RouteReady n f v other (installStacks endpoint s out) := by
  have eq (u : TeamTapeInputRoute.Verify.Port) (outside : ∀ i, buffer (r := r) (k := k) (d := m*g) i ≠ Layout.Port.route u) :
      installStacks endpoint s out (.route u) = s (.route u) := by
    apply installStacks_outside
    intro j
    cases j with
    | site v =>
      cases v with
      | burst b =>
        cases b with
        | probe p =>
          cases p with
          | buffer i => exact outside i
          | _ => simp [endpoint,site]
        | _ => simp [endpoint,site]
      | _ => simp [endpoint,site]
    | _ => simp [endpoint]
  rcases ready.literal with ⟨t,ht⟩; rcases ready.wires with ⟨z,hz⟩
  refine ⟨⟨t,(eq _ (by simp)).trans ht⟩, ⟨z,(eq _ (by simp)).trans hz⟩, ?_, ?_,
    (eq _ (by simp)).trans ready.suffix, (eq _ (by simp)).trans ready.bits,
    (eq _ (by simp)).trans ready.high, (eq _ (by simp)).trans ready.tmp,
    (eq _ (by simp)).trans ready.count, (eq _ (by simp)).trans ready.scratch,
    fun b i => (eq _ (by simp)).trans (ready.post b i), fun i => (eq _ (by simp)).trans (ready.guard i)⟩
  · rw [eq _ (by simp)]; exact ready.width
  · rw [eq _ (by simp)]; exact ready.bucket

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorBudget

/-! # Clock for an entire physical team processor

The bound includes reading the raw input, emitting time-zero records, loading the
public words, extracting the handoffs, executing the signed instruction block,
checking its endpoint, closing the shared buffer, and verifying both sorting lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Budget

open Filter TeamTapeSorting

/-- Upper bound from the real input parser and time-zero emitter. The sorter uses words
one bit wider than the ISA so the two phases of the last address fit. -/
def inputCost (n w capacity dataLength : ℕ) : ℕ :=
  46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*capacity+4) +
    (10*(w+1)+20*capacity+13+TeamTapeInputEmit.budget (w+1) dataLength)

/-- Exact startup instruction count after time-zero emission and before frame decoding. -/
def prefixCost (r k w : ℕ) (last : Bool) : ℕ :=
  ((5*(w+1)+2+2) + ((k+8)*(6*w+2)+1)) +
    ((r+2)*(5*w+2)+1) + roleTime last (Layout.frameSize r w)

/-- Physical clock envelope for either a live block or a propagated halt, including
the final transition from an accepted endpoint to buffer closure. -/
def endpoint (r w body : ℕ) : ℕ :=
  TeamLocalClock.Startup.budget r w + 1 + body + (7*r+45)*(w+1) + 1

/-- Exact closure cost for the shared record buffer. -/
def close (w capacity rowCount : ℕ) : ℕ :=
  (4*capacity-rowCount)*(25*(w+1)+12)+1+(2*(4*capacity*5*(w+1))+1)

/-- Both sorting lanes of the real owner, with their actual routing-table startup. -/
def sort (n d e w : ℕ) : ℕ :=
  600*(n+1)^2+2*siteBudget d e (w+1)+1

/-- The whole processor path, including the sorter fuel needed after the last
deterministic transition. -/
def total (r k n d e w dataLength body rowCount : ℕ) (last : Bool) : ℕ :=
  inputCost n w (2^e) dataLength + prefixCost r k w last + endpoint r w body +
    close w (2^e) rowCount + sort n d e w

/-- All phases fit below the chosen elementary clock, uniformly in the site, its
handoff contents, the number of emitted records, and the chosen RAM path. -/
theorem total_le {r k n d e w dataLength body : ℕ} (rowCount : ℕ) (last : Bool)
    (hn : 4000010 ≤ n) (hr : r+2 ≤ n) (hk : k+8 ≤ n) (hw : w+1 ≤ n) (hB : 2^e ≤ n)
    (hd : 2+e+d ≤ n) (hdata : dataLength ≤ n) (hbody : body ≤ n^28) :
    total r k n d e w dataLength body rowCount last ≤ n^29 := by
  have pos : 1 ≤ n := by omega
  have lin : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have one : 1 ≤ n^2 := pos.trans lin
  have log : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  have init : inputCost n w (2^e) dataLength ≤ 400*n^2 := by
    calc
      _ ≤ 46*n+19+(3*n+9*n+7*n+4)+(10*n+20*n+13+(n*(138*n+60)+1)) := by
        unfold inputCost TeamTapeInputEmit.budget; gcongr
      _ ≤ _ := by nlinarith
  have width : w ≤ n := by omega
  have role : roleTime last (Layout.frameSize r w) ≤ 30*n^2 := by
    have size : Layout.frameSize r w ≤ 1+n*n :=
      Nat.add_le_add_left (Nat.mul_le_mul hr width) 1
    cases last <;> simp only [roleTime, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> nlinarith
  have front : prefixCost r k w last ≤ 60*n^2 := by
    calc
      _ ≤ ((5*n+2+2)+(n*(6*n+2)+1))+(n*(5*n+2)+1)+30*n^2 := by
        unfold prefixCost; gcongr
      _ ≤ _ := by nlinarith
  have cube : n^2 ≤ n^3 := Nat.pow_le_pow_right pos (by decide)
  have bound : endpoint r w body ≤ n^28+262*n^3 := by
    have reg : 8*r+200 ≤ 208*n := by omega
    have finish : 7*r+45 ≤ 52*n := by omega
    calc
      _ ≤ 208*n*n^2+1+n^28+52*n*n+1 := by
        unfold endpoint TeamLocalClock.Startup.budget; gcongr
      _ ≤ _ := by nlinarith
  have closed : close w (2^e) rowCount ≤ 190*n^2 := by
    have slots : 4*2^e-rowCount ≤ 4*n := (Nat.sub_le ..).trans (Nat.mul_le_mul_left 4 hB)
    calc
      _ ≤ 4*n*(25*n+12)+1+(2*(4*n*5*n)+1) := by unfold close; gcongr
      _ ≤ _ := by nlinarith
  have sorter := TeamTapeSorting.siteBudget_le hn (hB.trans (by omega)) hd hw
  have add : (n+1)^2 ≤ 4*n^2 := by nlinarith
  have sorted : sort n d e w ≤ 2400*n^2+2*n^8+1 := by unfold sort; omega
  have p2 : n^2 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  have p3 : n^3 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  have p8 : n^8 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  calc
    _ ≤ 4000*n^28 := by unfold total; omega
    _ ≤ n*n^28 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- The fixed source and register table determine the threshold. The same threshold
covers all processor counts, choices and inputs satisfying the geometry bounds. -/
theorem eventually_clock (r k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w dataLength body : ℕ} (rowCount : ℕ) (last : Bool),
      w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n → body ≤ n^28 →
      total r k n d e w dataLength body rowCount last ≤ n^36 := by
  filter_upwards [eventually_ge_atTop 4000010, eventually_ge_atTop (r+2),
    eventually_ge_atTop (k+8)] with n hn hr hk
  intro d e w dataLength body rowCount last hw hB hd hdata hbody
  exact (total_le rowCount last hn hr hk hw hB hd hdata hbody).trans
    (Nat.pow_le_pow_right (by omega) (by decide))


/-- The source's native private-machine clock and the block's logical tick charge
already suffice for the whole processor. There is one threshold for every word
width, processor index, record count and native path of the fixed table. -/
theorem eventually_chunk_clock (r k m g : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w dataLength fuel : ℕ} (es : List (TeamRAM.Event w))
      (rowCount : ℕ) (last : Bool), w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n →
      fuel ≤ n^25+1 → TeamTapeHandoff.cost es ≤ n →
      total r k n d e w dataLength (Work.chunkBudget w m g fuel es + Work.closeBudget w)
        rowCount last ≤ n^36 := by
  filter_upwards [eventually_clock r k, Work.eventually_chunk_budget m g, eventually_ge_atTop 1]
    with n full chunk pos
  intro d e w dataLength fuel es rowCount last hw hB hd hdata hf charge
  exact full rowCount last hw hB hd hdata
    ((chunk es (by omega) hf charge).trans (Nat.pow_le_pow_right pos (by decide)))

/-- Subtracting the steps actually taken before the sorter leaves its full required
fuel. This includes the transition into record closure. -/
theorem sorter_fuel {r k n d e w dataLength body rowCount elapsed clock : ℕ} {last : Bool}
    (fits : total r k n d e w dataLength body rowCount last ≤ clock)
    (spent : elapsed ≤ inputCost n w (2^e) dataLength + prefixCost r k w last +
      endpoint r w body + close w (2^e) rowCount) :
    sort n d e w ≤ clock-elapsed := by
  unfold total at fits
  omega

end TeamSite.Processor.Budget

end BorderVNP
end Computability
end OAI

end
