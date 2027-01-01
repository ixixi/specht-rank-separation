module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0121
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0113
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0120
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0131
public import OAI.Computability.BorderVNP.PlaneProof.S0123
public import OAI.Computability.BorderVNP.PlaneProof.S0037

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.LabelIndexImage

/-! # Contents of the incidence and data directories reconstructed from public rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- The chooser's input table describes one oriented cable per public row. -/
structure Cable where
  /-- Source cell in the public order. -/
  src : ℕ
  /-- Destination cell in the public order. -/
  dst : ℕ
  /-- Bit width of the compressed cable. -/
  width : ℕ

/-- The three words of a processed cable. -/
def cableAt (l : Layout) (m : ℕ → ℕ) (i : ℕ) : Cable :=
  let b := l.cables+i*3
  ⟨m b,m (b+1),m (b+2)⟩

/-- Destination cell and interval width in the original seven-word delivery. -/
def deliveryAt (l : Layout) (m : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  let b := l.deliveries+i*7
  (m (b+4),m (b+6))

/-- A live row contributes one node per endpoint; absorbed cables are skipped. -/
def Cable.prepend (e : Cable) (c : ℕ) (xs : List Incident) : List Incident :=
  if e.src = e.dst then xs else
    let ys := if c = e.src then ⟨0,e.dst,e.width⟩ :: xs else xs
    if c = e.dst then ⟨1,e.src,e.width⟩ :: ys else ys

/-- Reverse cable order at each cell, as obtained by linked prepend. -/
def incidents (rows : ℕ → Cable) (c : ℕ) : ℕ → List Incident
  | 0 => []
  | i+1 => (rows i).prepend c (incidents rows c i)

/-- Summed width of a descriptor prefix, before any division into bits. -/
def sumWidth (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumWidth f i + f i

/-- Live cable volume, excluding same-cell rows already absorbed. -/
def liveWidth (r : Cable) := if r.src = r.dst then 0 else r.width

/-- Allocation of disjoint output intervals after both public input tables. -/
structure Allocated (l : Layout) : Prop where
  /-- Cable input finishes before chooser scratch. -/
  cables : l.cables+l.cableCount*3 ≤ l.heads
  /-- Data input finishes before chooser scratch. -/
  deliveries : l.deliveries+l.deliveryCount*7 ≤ l.heads
  /-- End of the per-cell heads. -/
  heads : l.heads+l.cells ≤ l.nodes
  /-- End of the paired four-word incidence nodes. -/
  nodes : l.nodes+l.cableCount*8 ≤ l.data
  /-- End of the per-cell demand words. -/
  data : l.data+l.cells ≤ l.cableMean
  /-- End of the directed-pair mean table. -/
  cableMean : l.cableMean+l.labels*l.labels ≤ l.dataMean

/-- Valid cell ordinals in the actual descriptors. -/
structure Endpoints (l : Layout) (m : ℕ → ℕ) : Prop where
  /-- Both endpoints of every cable row belong to the layout. -/
  cables : ∀ i < l.cableCount, (cableAt l m i).src < l.cells ∧ (cableAt l m i).dst < l.cells
  /-- Each delivery addresses one of the cells. -/
  deliveries : ∀ i < l.deliveryCount, (deliveryAt l m i).1 < l.cells

/-- The two source tables agree with the unmodified input. -/
def Inputs (l : Layout) (before mem : ℕ → ℕ) : Prop :=
  ∀ k < l.heads, mem k = before k

/-- The three decoded cable columns survive all scratch writes. -/
theorem Inputs.cable {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t) (al : Allocated l)
    {i : ℕ} (hi : i < l.cableCount) : cableAt l t i = cableAt l m i := by
  dsimp only [cableAt]
  have b := al.cables
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]

/-- The two delivery columns used for aggregation survive all scratch writes. -/
theorem Inputs.delivery {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t) (al : Allocated l)
    {i : ℕ} (hi : i < l.deliveryCount) : deliveryAt l t i = deliveryAt l m i := by
  dsimp only [deliveryAt]
  have b := al.deliveries
  rw [h _ (by omega),h _ (by omega)]

/-- State of the directory after clearing a prefix of cells, processing cable and
delivery prefixes, and filling prefixes of the two mean arrays. -/
structure View (l : Layout) (m : ℕ → ℕ) (a : Acc) (cells cables deliveries pairs bins : ℕ) : Prop where
  /-- Unmodified source region. -/
  input : Inputs l m a.mem
  /-- The list at each initialized head has the specified incident rows. -/
  lists : ∀ c < cells, Linked a.mem l.nodes (2*cables) (a.mem (l.heads+c))
    (incidents (cableAt l m) c cables)
  /-- Total deliveries to each initialized cell. -/
  data : ∀ c < cells, a.mem (l.data+c) = sumWidth
    (fun i => if (deliveryAt l m i).1 = c then (deliveryAt l m i).2 else 0) deliveries
  /-- Original total of live cable widths. -/
  cableTotal : a.cableTotal = sumWidth (liveWidth ∘ cableAt l m) cables
  /-- Original total of delivery widths. -/
  dataTotal : a.dataTotal = sumWidth (Prod.snd ∘ deliveryAt l m) deliveries
  /-- Initialized cable bins scaled by the common denominator. -/
  pairs : ∀ k < pairs, a.mem (l.cableMean+k) = a.cableTotal
  /-- Initialized data bins scaled by the common denominator. -/
  bins : ∀ k < bins, a.mem (l.dataMean+k) = a.dataTotal*l.labels

/-- Empty directories satisfy all prefix claims before initialization. -/
theorem View.empty (l : Layout) (m : ℕ → ℕ) : View l m ⟨m,0,0⟩ 0 0 0 0 0 :=
  ⟨fun _ _ => rfl,by simp,by simp,rfl,rfl,by simp,by simp⟩

/-- Zeroing both words of the next cell initializes its head and its data demand. -/
theorem View.clear {l m a i} (v : View l m a i 0 0 0 0) (al : Allocated l) (hi : i < l.cells) :
    View l m (Phase.clear.step l i a) (i+1) 0 0 0 0 := by
  have sep := al.heads
  have nn := al.nodes
  constructor
  · intro k hk
    simpa only [Phase.step,Function.update_of_ne (show k ≠ l.data+i by omega),
      Function.update_of_ne (show k ≠ l.heads+i by omega)] using v.input k hk
  · intro k hk
    change Function.update (Function.update a.mem (l.heads+i) 0) (l.data+i) 0 (l.heads+k) = 0
    rw [Function.update_of_ne (by omega)]
    by_cases eq : k = i
    · simp [eq]
    · rw [Function.update_of_ne (by omega)]
      exact v.lists k (by omega)
  · intro k hk
    change Function.update (Function.update a.mem (l.heads+i) 0) (l.data+i) 0 (l.data+k) = 0
    by_cases eq : k = i
    · simp [eq]
    · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact v.data k (by omega)
  · exact v.cableTotal
  · exact v.dataTotal
  · simp
  · simp

private theorem view_push_input {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t)
    (al : Allocated l) (c n : ℕ) (e : Incident) :
    Inputs l m (push t l.heads l.nodes n c e.dir e.other e.width) := by
  intro k hk
  have sep := al.heads
  exact (push_outside _ _ _ _ _ _ _ _ _ (by omega) (Or.inl (by omega))).trans (h k hk)

/-- One live cable is added to exactly its two cells in the correct orientations.
An absorbed cable leaves the lists and volumes intact. -/
theorem View.cable {l m a i} (v : View l m a l.cells i 0 0 0)
    (al : Allocated l) (ep : Endpoints l m) (hi : i < l.cableCount) :
    View l m (Phase.cable.step l i a) l.cells (i+1) 0 0 0 := by
  let e := cableAt l m i
  have same := v.input.cable al hi
  have s : a.mem (l.cables+i*3) = e.src := congrArg Cable.src same
  have d : a.mem (l.cables+i*3+1) = e.dst := congrArg Cable.dst same
  have w : a.mem (l.cables+i*3+2) = e.width := congrArg Cable.width same
  have endpoints := ep.cables i hi
  change e.src < l.cells ∧ e.dst < l.cells at endpoints
  by_cases eq : e.src = e.dst
  · simp only [Phase.step,s,d,ite_eq_left eq]
    refine ⟨v.input,?_,v.data,?_,v.dataTotal,by simp,by simp⟩
    · intro c hc
      simp only [incidents,Cable.prepend,show cableAt l m i = e from rfl,ite_eq_left eq]
      exact (v.lists c hc).copy (by omega) (fun _ _ _ => rfl)
    · simpa only [sumWidth,Function.comp_apply,show cableAt l m i = e from rfl,liveWidth,ite_eq_left eq,Nat.add_zero] using v.cableTotal
  · let m1 := push a.mem l.heads l.nodes (i*2) e.src 0 e.dst e.width
    let m2 := push m1 l.heads l.nodes (i*2+1) e.dst 1 e.src e.width
    simp only [Phase.step,s,d,w,ite_eq_right eq]
    refine ⟨view_push_input (view_push_input v.input al e.src (i*2) ⟨0,e.dst,e.width⟩)
      al e.dst (i*2+1) ⟨1,e.src,e.width⟩,?_,?_,?_,v.dataTotal,by simp,by simp⟩
    · let ls c := incidents (cableAt l m) c i
      have old : ∀ k < l.cells, Linked a.mem l.nodes (i*2) (a.mem (l.heads+k)) (ls k) := by
        simpa only [Nat.mul_comm i 2] using v.lists
      let e1 : Incident := ⟨0,e.dst,e.width⟩
      let e2 : Incident := ⟨1,e.src,e.width⟩
      have added := push_lists e1 old al.heads endpoints.1
      intro c hc
      have twice := push_lists e2 added al.heads endpoints.2 c hc
      simpa only [incidents,Cable.prepend,show cableAt l m i = e from rfl,ite_eq_right eq,
        show 2*(i+1) = i*2+1+1 by omega] using twice
    · intro c hc
      have hh := al.heads
      have nn := al.nodes
      have outside1 : m1 (l.data+c) = a.mem (l.data+c) := by apply push_outside <;> omega
      have outside2 : m2 (l.data+c) = m1 (l.data+c) := by apply push_outside <;> omega
      exact outside2.trans (outside1.trans (v.data c hc))
    · simp only [sumWidth,Function.comp_apply,show cableAt l m i = e from rfl,liveWidth,
        ite_eq_right eq,v.cableTotal]

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISAFramePass

/-! # Running the bin-directory pass with the actual incident-chain scanner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Cache coordinates and per-bin changes for the candidate at the current cell. -/
def Frame.bins (p : Frame) (c v : ℕ) (m : ℕ → ℕ) (es : List Incident) : PassBins where
  addr := p.cacheAddr
  before i := (p.incident c v i m es).1
  after i := (p.incident c v i m es).2

/-- Neither pass changes the fixed parameters, cell, candidate or incumbent. -/
theorem framePass_keeps (commit : Bool) :
    ∀ k ∈ params ++ [1,2,17,18], (pass commit binContrib).keeps k = true := by
  cases commit <;> decide

/-- All scored and committed bins follow a deterministic instruction sequence. -/
theorem framePass_deterministic (commit : Bool) :
    (pass commit binContrib).deterministic = true := by cases commit <;> decide

/-- The native scanner and cache updater process the ordered cable and delivery bins
using a bounded number of passes over the incidence list of this cell. -/
theorem framePass_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (commit : Bool) (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (es : List Incident)
    (loaded : p.loaded (.ofWords s m)) (cell : (s 1).val = c) (cand : (s 2).val = v)
    (room : ∀ i < p.Z^2+p.Z, p.room w c v i
      ((p.bins c v (readings m) es).memory commit (readings m) i) es)
    (agrees : ∀ i < p.Z^2+p.Z, p.incident c v i
      ((p.bins c v (readings m) es).memory commit (readings m) i) es = p.incident c v i (readings m) es)
    (fit : ∀ i < p.Z^2+p.Z, (p.bins c v (readings m) es).fits commit w (readings m) (s 16).val i) :
    let b := p.bins c v (readings m) es
    let G := p.Z^2+p.Z
    ∃ tr t mt, Runs pub macros (pass commit binContrib) s m tr t mt ∧
      traceCost tr ≤ G*(24*es.length+18)+2 ∧ (t 37).val = G ∧
      (t 16).val = b.total commit (readings m) (s 16).val G ∧
      readings mt = b.memory commit (readings m) G := by
  let b := p.bins c v (readings m) es
  apply pass_run pub macros commit binContrib b s m (p.Z^2+p.Z) (24*es.length+12)
    (loaded 39 (by decide)) (loaded 20 (by decide)) (by decide) _ fit
  intro i hi t mt kept idx memory
  have ready : p.ready c v i (.ofWords t mt) := by
    refine ⟨fun k hk => (congrArg Fin.val (kept k (framePass_keeps commit k
      (List.mem_append_left _ hk)))).trans (loaded k hk),?_,?_,idx⟩
    · exact (congrArg Fin.val (kept 1 (framePass_keeps commit 1 (by decide)))).trans cell
    · exact (congrArg Fin.val (kept 2 (framePass_keeps commit 2 (by decide)))).trans cand
  obtain ⟨tr,u,ru,cost,addr,old,new⟩ := binContrib_run pub macros p c v i t mt es ready
    (memory ▸ room i hi)
  rw [memory, agrees i hi] at old new
  exact ⟨tr,u,ru,cost,old,new,addr⟩

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderInstallModel

/-! # Static header for the dense cube declarations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

/-- The scalar values supplied by the primary routing frame. -/
structure Inputs where
  /-- Address of the first secondary word. -/
  header : ℕ
  /-- Alphabet size. -/
  d : ℕ
  /-- Number of directions. -/
  a : ℕ
  /-- Number of packet blocks. -/
  blocks : ℕ
  /-- Length of the geometry profile preceding the declaration. -/
  profile : ℕ
  /-- Largest legal declaration. -/
  cap : ℕ

/-- Primary-frame words read before any secondary store. -/
structure Inputs.Loaded (l : Inputs) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Secondary header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Alphabet size. -/
  d : frameField pub mem 59 = l.d
  /-- Direction count. -/
  a : frameField pub mem 60 = l.a
  /-- Packet block count. -/
  blocks : frameField pub mem 109 = l.blocks
  /-- Geometry profile length. -/
  profile : frameField pub mem 110 = l.profile
  /-- Declaration cap. -/
  cap : frameField pub mem 111 = l.cap

/-- Number of words in one dense array, including the zero lower triangle. -/
def Inputs.entries (l : Inputs) : ℕ := l.d*l.d*l.a

/-- First packet-bank address after both dense arrays and the directional totals. -/
def Inputs.packetBase (l : Inputs) : ℕ := l.header+13+2*l.entries+l.a

/-- Number of selector bits per complete packet row. -/
def Inputs.volume (l : Inputs) (n bits : ℕ) : ℕ := 2*l.blocks*(l.d.choose 2)^n*bits

/-- Static contents of the secondary header. Field five is the initial coordinate. -/
def Inputs.value (l : Inputs) (n bits : ℕ) : ℕ → ℕ
  | 0 => l.header+13
  | 1 => l.header+13+l.entries
  | 2 => l.entries
  | 3 => l.header+13+2*l.entries
  | 4 => l.a
  | 5 => 0
  | 6 => l.volume n bits
  | 7 => l.blocks
  | 8 => l.packetBase
  | 9 => l.profile
  | 10 => Nat.clog 2 l.a
  | 11 => Nat.clog 2 (l.cap+1)
  | 12 => l.cap
  | _ => 0

/-- Static installation replaces exactly the thirteen secondary words. -/
def Inputs.image (l : Inputs) (n bits : ℕ) (old : ℕ → ℕ) (addr : ℕ) : ℕ :=
  if l.header ≤ addr ∧ addr < l.header+13 then l.value n bits (addr-l.header) else old addr

/-- Word bounds for the concrete installation instructions, including intermediate products. -/
structure Inputs.Fits (l : Inputs) (w n bits frame : ℕ) : Prop where
  /-- Last primary-frame read. -/
  primary : frame+111 < 2^w
  /-- First packet-bank address, stored as a word. -/
  bank : l.packetBase < 2^w
  /-- Symbol-pair square used to compute the unordered-pair count. -/
  square : l.d*l.d < 2^w
  /-- All partial oriented packet counts fit, including the zero-digit prefix. -/
  packets : 2*l.blocks*max 1 ((l.d.choose 2)^n) < 2^w
  /-- Complete row length in selector bits. -/
  volume : l.volume n bits < 2^w
  /-- Exclusive bound for the row decoder. -/
  cap : l.cap+1 < 2^w

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePairDirectoryFrame

/-! # Loading the native label-pair directory configuration from the real frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Physical frame values for the directory pass. Blocks are loaded indirectly
from the eighth word of the declaration header. -/
structure Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop where
  alphabet : m (l.frame+56) = l.Z
  symbols : m (l.frame+59) = l.d
  axes : m (l.frame+60) = l.axes
  header : m (l.frame+63) = l.header
  blocks : m (l.header+7) = l.blocks
  table : m (l.frame+91) = l.table

/-- Set the three small constants, load the true public field values, and
compute the squared digit radix and the number of ordered label pairs. -/
def setup : Code := .block [.constant 0 0,.constant 1 1,.constant 2 2,
  readFrame 3 62 63 59, readFrame 4 62 63 60, readFrame 5 62 63 56,
  readFrame 11 62 63 63, .constant 63 7,.binary .add 62 11 63,.load 6 62,
  readFrame 7 62 63 91,.binary .mul 8 5 5,.binary .mul 10 3 3]

set_option maxHeartbeats 2000000 in
/-- The fixed setup returns the exact ABI used by the pair loops and leaves
the shared memory unchanged. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have fs (dst : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 91) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe dst f _ z w (by rw [hp]; have := fit.frame; omega)
  have hc : l.Z*l.Z < 2^w := by change l.count < _; have := fit.directory; omega
  have h7 : 7 < 2^w := by have := fit.header; omega
  have h2 : 2 < 2^w := by omega
  have h1 : 1 < 2^w := by omega
  have h0 : 0 < 2^w := Nat.two_pow_pos _
  apply (setup.runFixed pub mac s m ?_).mono le_rfl
  · rintro z rfl
    constructor
    · intro j hj hn
      rcases j with ⟨j, hj'⟩
      change j ≤ 10 at hj
      change j ≠ 9 at hn
      interval_cases j <;> simp_all (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,readFrame_fixedEval,NatState.ofWords,Layout.param,Layout.count,fields.symbols,fields.axes,
        fields.alphabet,fields.header,fields.table,fields.blocks]
    · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,readFrame_fixedEval,NatState.ofWords,hp,fields.header,fields.alphabet,fields.symbols,
      fs _ _ _ (by decide : (59 : Word 8).val ≤ 91), fs _ _ _ (by decide : (60 : Word 8).val ≤ 91),
      fs _ _ _ (by decide : (56 : Word 8).val ≤ 91), fs _ _ _ (by decide : (63 : Word 8).val ≤ 91),
      fs _ _ _ (by decide : (91 : Word 8).val ≤ 91),fit.header,fit.radix,hc,h7,h2,h1,h0]

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingBits

/-! # Physical verification of a directed bin's unused bits

The verifier uses the identical singleton and packet addressing instructions as
the actual host scatter. It checks both physical endpoint banks without writing
the memory and consumes time proportional to the inspected padding interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0120 (requireEq_return)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0121 (ready_of_kept)

/-- Compute and load the bit at the within-bin ordinal start+cursor. -/
def readBit : Code := .block [.binary .add 30 17 23,.ifEq 18 0 singletonSource packetSource,.load 32 31]

/-- Reject exactly a nonzero loaded bit, and advance to the next slot on success. -/
def bitStep : Code := .seq readBit (.seq (requireEq 32 0) (.binary .add 23 23 1))

/-- Visit the entire cached interval of the actual physical singleton or packet bank. -/
def bits : Code := .seq (.copy 23 0) (.whileLt 23 15 bitStep)

private theorem checkedEq {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (x y : Reg) :
    TestRun pub macros (requireEq x y) s m (requireEq x y).slots (s x = s y) (· = NatState.ofWords s m) := by
  have run (eq : s x = s y) : BoundedRun pub macros (requireEq x y) s m (requireEq x y).slots (· = NatState.ofWords s m) := by
    have safe : (requireEq x y).fixedSafe w (readings pub) (.ofWords s m) := by
      simp [requireEq,Code.fixedSafe,NatState.ofWords,readings,eq,Code.safeReadOnly]
    refine ((requireEq x y).runFixed pub macros s m safe).mono le_rfl ?_
    intro z h
    simpa [requireEq,Code.fixedEval,Code.evalNat,NatState.ofWords,readings,eq] using h
  refine ⟨run,?_⟩
  intro es t mt h
  have eq := requireEq_return h
  exact ⟨eq,((run eq).asTest (by rfl)).sound h |>.2⟩

set_option maxHeartbeats 1200000 in
/-- The arithmetic in both genuine source-address branches fits the physical words
and loads the actual memory bit. Every cache register survives. -/
theorem run_readBit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (j : ℕ) (hj : j < f.width) (s : Bank w) (m : Memory w)
    (ready : f.Ready (.ofWords s m)) (index : (s 23).val = j) :
    BoundedRun pub macros readBit s m readBit.slots (fun z =>
      (∀ r : Reg, r.val < 30 → z.reg r = (s r).val) ∧ z.mem = readings m ∧ z.reg 32 = readings m (f.source j)) := by
  let z := NatState.ofWords s m
  change z.reg 23 = j at index
  obtain ⟨r0,r1,r2,fields⟩ := ready
  change z.reg 0 = 0 at r0
  change z.reg 2 = 2 at r2
  obtain ⟨r15,r16,r17,r18,r19,r20,r21,r22,r12,r24,r25,r26,r27,r28⟩ :=
    BitFields.mk.inj (show BitFields.read z.reg = f from fields)
  have src := fit.source j hj
  have ordinal : f.start+j < 2^w := by have := fit.ordinals; omega
  have safe : readBit.fixedSafe w (readings pub) z := by
    by_cases single : f.kind = 0
    · rw [BitFields.source,ite_eq_left single] at src
      have a : f.key*(f.blocks*f.bc) < 2^w := by omega
      have b : f.singletonBase+f.key*(f.blocks*f.bc) < 2^w := by omega
      simp (config := {decide := true}) [readBit,singletonSource,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r12,r16,r17,r18,r25,r26,single,
        ordinal,fit.stride single,a,b,src]
    · rw [BitFields.source,ite_eq_right single] at src
      have bpos := fit.divisor single (Nat.zero_lt_of_lt hj)
      have packet := fit.packet j hj single
      have port := fit.port single (Nat.zero_lt_of_lt hj)
      have a : (f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have b : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have c : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth < 2^w := by omega
      have v : 2*f.vertex < 2^w := by omega
      have vs : (2*f.vertex+f.side)*f.bc < 2^w := by omega
      have s0 : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth+(2*f.vertex+f.side)*f.bc < 2^w := by omega
      simp (config := {decide := true}) [readBit,packetSource,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r2,r17,r18,r19,r20,r21,r24,r26,r27,r28,
        single,ordinal,bpos,packet,port,a,b,c,v,vs,s0,src]
  refine (readBit.runFixed pub macros s m safe).mono le_rfl ?_
  rintro _ rfl
  refine ⟨fun r hr => readBit.fixedEval_protected (readings pub) z (by decide) r hr,?_⟩
  change (readBit.fixedEval (readings pub) z).mem = z.mem ∧
    (readBit.fixedEval (readings pub) z).reg 32 = z.mem (f.source j)
  by_cases single : f.kind = 0
  · simp (config := {decide := true}) [readBit,BitFields.source,singletonSource,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,index,r0,r12,r16,r17,r18,r25,r26,single]
  · simp (config := {decide := true}) [readBit,BitFields.source,packetSource,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,index,r0,r2,r17,r18,r19,r20,r21,r24,r26,r27,r28,single]

/-- Cost charged for one physical bit and its loop guard. -/
def bitCost := readBit.slots+(requireEq 32 0).slots+2

/-- The native padding scan is an exact test, including the empty interval. It
preserves the complete memory and the public cache and outer pair cursor. -/
theorem run_bits {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (s : Bank w) (m : Memory w) (ready : f.Ready (.ofWords s m)) :
    TestRun pub macros bits s m (2+f.width*bitCost) (∀ j < f.width, readings m (f.source j)=0)
      (fun z => Kept (readings s) z.reg ∧ z.mem=readings m) := by
  let I (j : ℕ) (z : NatState) := Kept (readings s) z.reg ∧ z.reg 23=j ∧ z.mem=readings m
  have regs (j : ℕ) (z : NatState) (hz : I j z) : z.reg 23=j ∧ z.reg 15=f.width := by
    exact ⟨hz.2.1,congrArg BitFields.width (ready_of_kept ready hz.1).2.2.2⟩
  have step (j : ℕ) (hj : j<f.width) (t : Bank w) (mt : Memory w) (h : I j (.ofWords t mt)) :
      TestRun pub macros bitStep t mt (readBit.slots+((requireEq 32 0).slots+1))
        (readings m (f.source j)=0) (I (j+1)) := by
    have rd := (run_readBit pub macros f fit j hj t mt (ready_of_kept ready h.1) h.2.1).asTest (by decide)
    refine (rd.seq (b := .seq (requireEq 32 0) (.binary .add 23 23 1))
      (ob := readings m (f.source j)=0 ∧ True) (cb := (requireEq 32 0).slots+1) ?_).mono le_rfl (by simp) (fun _ => id)
    intro t₁ m₁ rdout
    obtain ⟨kept,mem,bit⟩ := rdout
    have same (i : Reg) (hi : i.val<30) (hne : i ≠ 23) : (t₁ i).val=(s i).val := (kept i hi).trans (h.1 i hi hne)
    have zr : (t₁ 0).val = 0 := (same 0 (by decide) (by decide)).trans ready.1
    have one : (t₁ 1).val = 1 := (same 1 (by decide) (by decide)).trans ready.2.1
    have cur : (t₁ 23).val=j := (kept _ (by decide)).trans h.2.1
    have tested : t₁ 32=t₁ 0 ↔ readings m (f.source j)=0 := by
      rw [Fin.ext_iff]
      rw [show (t₁ 32).val = readings m (f.source j) from bit.trans (congrFun h.2.2 _),zr]
    have check := (checkedEq pub macros t₁ m₁ 32 0).mono le_rfl tested (fun _ => id)
    apply check.seq
    intro t₂ m₂ eq
    have same₂ := congrArg NatState.reg eq
    have mem₂ := congrArg NatState.mem eq
    have inc : j+1 < 2^w := by
      have cap := (s 15).isLt
      have wd : (s 15).val = f.width := congrArg BitFields.width ready.2.2.2
      omega
    have ix : (t₂ 23).val=j := (congrFun same₂ 23).trans cur
    have un : (t₂ 1).val=1 := (congrFun same₂ 1).trans one
    have safe : (Code.binary .add 23 23 1).fixedSafe w (readings pub) (.ofWords t₂ m₂) := by
      simpa [Code.fixedSafe,Code.safeReadOnly,NatState.ofWords,readings,addressOpFits,ix,un] using inc
    apply ((Code.binary .add 23 23 1).runFixed pub macros t₂ m₂ safe).asTest (by decide) |>.mono le_rfl Iff.rfl
    rintro z rfl
    refine ⟨?_,?_,mem₂.trans (mem.trans h.2.2)⟩
    · intro i hi hne
      change Function.update _ 23 _ i = _
      rw [Function.update_of_ne hne]
      exact (congrFun same₂ i).trans (same i hi hne)
    · simp only [Code.fixedEval,Code.evalNat,addressOp,Function.update_self,NatState.ofWords,readings,ix,un]
  have init := ((Code.copy 23 0).runFixed pub macros s m trivial).asTest (by decide)
  refine (init.seq (b := .whileLt 23 15 bitStep) (cb := (∑ _j ∈ Finset.Ico 0 f.width, bitCost)+1)
    (ob := ∀ j, 0 ≤ j → j < f.width → readings m (f.source j)=0) (Q := I f.width) ?_).mono ?_ (by simp) ?_
  · intro t mt eq
    apply (test_counted_loop 23 15 bitStep f.width (fun _ => readBit.slots+((requireEq 32 0).slots+1))
      (fun j => readings m (f.source j)=0) I regs step 0 (Nat.zero_le _) t mt ?_).mono ?_ Iff.rfl (fun _ => id)
    · rw [eq]; exact ⟨fun r _ h => Function.update_of_ne h ..,ready.1,rfl⟩
    · unfold bitCost
      rw [show readBit.slots+((requireEq 32 0).slots+1)+1 = readBit.slots+(requireEq 32 0).slots+2 by omega]
  · simp [Code.slots,Nat.add_comm]; omega
  · intro z hz; exact ⟨hz.1,hz.2.2⟩

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingLoop

/-! # Native ordered-pair scan of both cable padding intervals

The endpoint code may have a different cost on every row and side. The bound sums
those costs, so a long interval contributes only at a site that actually visits it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM Finset

/-- Check the source end, then the destination end, and advance the directory cursor. -/
def pairStep (endpoint : Bool → Code) : Code :=
  .seq (endpoint false) (.seq (endpoint true) (.binary .add 13 13 1))

/-- A runtime loop over the ordered-pair directory in register 5. -/
def forPairs (endpoint : Bool → Code) : Code :=
  .seq (.copy 13 0) (.whileLt 13 5 (pairStep endpoint))

/-- One copy, a final loop test, and per row one guard, one increment, and both endpoints. -/
def pairBudget (count : ℕ) (cost : ℕ → Bool → ℕ) : ℕ :=
  2 + ∑ i ∈ range count, (cost i false + cost i true + 2)

/-- The native ordered-pair loop returns precisely when both ends pass at every
row. In particular, the output of the first endpoint is the input to the second,
and the arithmetic increment is checked at the physical word width. -/
theorem test_forPairs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (endpoint : Bool → Code) (count : ℕ) (cost : ℕ → Bool → ℕ) (good : ℕ → Bool → Prop)
    (stable : NatState → Prop)
    (regs : ∀ z, stable z → z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 5 = count)
    (write : ∀ z v, stable z → stable ⟨Function.update z.reg 13 v,z.mem⟩)
    (check : ∀ i < count, ∀ side s m, stable (.ofWords s m) → (s 13).val = i →
      TestRun pub mac (endpoint side) s m (cost i side) (good i side)
        (fun z => stable z ∧ z.reg 13 = i))
    (s : Bank w) (m : Memory w) (hs : stable (.ofWords s m)) :
    TestRun pub mac (forPairs endpoint) s m (pairBudget count cost)
      (∀ i < count, ∀ side, good i side) (fun z => stable z ∧ z.reg 13 = count) := by
  let Inv (i : ℕ) (z : NatState) := stable z ∧ z.reg 13 = i
  let budget (i : ℕ) := cost i false + (cost i true + 1)
  have bound : count < 2^w := (regs _ hs).2.2 ▸ (s 5).isLt
  have increment (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (h : Inv i (.ofWords t mt)) :
      TestRun pub mac (.binary .add 13 13 1) t mt 1 True (Inv (i+1)) := by
    let z := NatState.ofWords t mt
    have one : z.reg 1 = 1 := (regs z h.1).2.1
    have cursor : z.reg 13 = i := h.2
    have safe : (Code.binary .add 13 13 1).fixedSafe w (readings pub) z := by
      change z.reg 13 + z.reg 1 < 2^w
      omega
    apply (((Code.binary .add 13 13 1).runFixed pub mac t mt safe).asTest rfl).mono le_rfl Iff.rfl
    rintro _ rfl
    change Inv (i+1) ⟨Function.update z.reg 13 (z.reg 13 + z.reg 1), z.mem⟩
    rw [cursor,one]
    exact ⟨write z (i+1) h.1,by simp⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (h : Inv i (.ofWords t mt)) :
      TestRun pub mac (pairStep endpoint) t mt (budget i) (∀ side, good i side) (Inv (i+1)) := by
    have a := (check i hi false t mt h.1 h.2).seq (fun u mu hu =>
      (check i hi true u mu hu.1 hu.2).seq (fun v mv hv => increment i hi v mv hv))
    apply a.mono le_rfl _ fun _ => id
    exact ⟨fun ⟨hf,ht,_⟩ side => by cases side <;> assumption,fun hg => ⟨hg false,hg true,trivial⟩⟩
  have initial : TestRun pub mac (.copy 13 0) s m 1 True (Inv 0) := by
    apply (((Code.copy 13 0).runFixed pub mac s m trivial).asTest rfl).mono le_rfl Iff.rfl
    rintro _ rfl
    let z := NatState.ofWords s m
    change Inv 0 ⟨Function.update z.reg 13 (z.reg 0),z.mem⟩
    rw [(regs z hs).1]
    exact ⟨write z 0 hs,by simp⟩
  have walk := initial.seq (fun t mt ht =>
    test_counted_loop 13 5 (pairStep endpoint) count budget (fun i => ∀ side, good i side)
      Inv (fun _ z h => ⟨h.2,(regs z h.1).2.2⟩) step 0 (Nat.zero_le _) t mt ht)
  apply walk.mono _ _ fun _ => id
  · simp only [Nat.Ico_zero_eq_range,budget,pairBudget,Nat.add_assoc,Nat.reduceAdd]
    omega
  · exact ⟨fun h i hi => h.2 i (Nat.zero_le _) hi,fun h => ⟨trivial,fun i _ hi => h i hi⟩⟩

/-- Summing endpoint allowances charges the per-bit cost only to the number of
owned slots and the metadata cost only to the number of ordered pairs. -/
theorem pairBudget_le (count overhead perBit : ℕ) (cost owned : ℕ → Bool → ℕ)
    (cap : ∀ i < count, ∀ side, cost i side ≤ overhead + perBit * owned i side) :
    pairBudget count cost ≤ 2 + count * (2*overhead+2) +
      perBit * ∑ i ∈ range count, (owned i false + owned i true) := by
  unfold pairBudget
  calc
    _ ≤ 2 + ∑ i ∈ range count, ((2*overhead+2) + perBit * (owned i false + owned i true)) := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro i hi
      have a := cap i (mem_range.mp hi) false
      have b := cap i (mem_range.mp hi) true
      rw [Nat.mul_add]
      omega
    _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,Nat.add_assoc,Nat.mul_add]

/-- A loop of deterministic endpoint checks has a unique event trace and return state. -/
theorem forPairs_deterministic (endpoint : Bool → Code)
    (hd : ∀ side, (endpoint side).deterministic = true) : (forPairs endpoint).deterministic = true := by
  simp [forPairs,pairStep,Code.deterministic,hd]

/-- Every event of a successful unsigned padding scan has sign plus and empty choices. -/
theorem forPairs_unsigned (endpoint : Bool → Code)
    (hu : ∀ side, (endpoint side).unsigned = true) : (forPairs endpoint).unsigned = true := by
  simp [forPairs,pairStep,Code.unsigned,hu]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelPassFit

/-! # The native trial and commit arithmetic from the semantic cache bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice Finset
open scoped BigOperators

/-- The contiguous cable and delivery caches assign distinct physical addresses to
all visited ordinal positions. -/
theorem Frame.cacheAddr_injective (p : Frame) (separate : p.cables+p.Z^2 ≤ p.data)
    {i j : ℕ} (eq : p.cacheAddr i = p.cacheAddr j) : i = j := by
  unfold cacheAddr at eq
  split at eq <;> split at eq <;> omega

/-- Every bin address follows the immutable incidence and demand directories. -/
theorem Frame.cacheAddr_lower (p : Frame) (separate : p.cables+p.Z^2 ≤ p.data)
    (i : ℕ) : p.cables ≤ p.cacheAddr i := by unfold cacheAddr; split <;> omega

/-- Commit and trial prefixes preserve all memory below the cache. -/
theorem prefix_below (p : Frame) (b : PassBins) (addr : b.addr = p.cacheAddr)
    (separate : p.cables+p.Z^2 ≤ p.data) (commit : Bool) (m : ℕ → ℕ) (i x : ℕ)
    (hx : x < p.cables) : b.memory commit m i x = m x := by
  cases commit
  · rfl
  · exact b.image_off m i x (fun k _ eq => by
      rw [addr] at eq; have := p.cacheAddr_lower separate k; omega)

/-- The unvisited position still contains its old mean on a partially written pass. -/
theorem PassBins.before_image (b : PassBins) (m : ℕ → ℕ) (i : ℕ)
    (distinct : ∀ j < i, b.addr i ≠ b.addr j) : b.image m i (b.addr i) = m (b.addr i) :=
  b.image_off m i _ distinct

/-- Componentwise correspondence with the source traffic tables yields both the
underflow check and the word-size bound for an updated mean. -/
theorem commit_fits {C I : Type*} [DecidableEq C] [Fintype I] {z w : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (before : ∀ j, b.before (binOrdinal z j).val = incidentSum rows c s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (cap : totalWidth rows*(z+1)^2 < 2^w) (i score : ℕ) (hi : i < (z+1)^2+(z+1))
    (distinct : ∀ j < i, b.addr i ≠ b.addr j) : b.fits true w m score i := by
  let j := (binOrdinal z).symm ⟨i,hi⟩
  have ord : (binOrdinal z j).val = i := congrArg Fin.val ((binOrdinal z).apply_symm_apply _)
  have cacheEq := means j
  have old := before j
  have new := after j
  rw [ord] at cacheEq old new
  change b.before i ≤ _ ∧ _ < _
  rw [b.before_image m i distinct,cacheEq,old,new]
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  · change commit rows s x c v (cache rows s x) j < _
    rw [commit_cache]
    exact (cache_le ..).trans_lt cap

/-- Every trial prefix is a partial sum of the final nonnegative semantic score.
The final score bound therefore protects every multiply and add of the scan. -/
theorem trial_fits {C I : Type*} [DecidableEq C] [Fintype I] {z w : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (score : ℕ) (cap : score+2*(z+1)^6*(totalWidth rows)^2 < 2^w)
    (i : ℕ) (hi : i < (z+1)^2+(z+1)) : b.fits false w m score i := by
  change score+b.score m i + m (b.addr i)*b.after i < _
  rw [Nat.add_assoc,← b.score_succ]
  have leq : b.score m (i+1) ≤ b.score m ((z+1)^2+(z+1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi) fun _ _ _ => Nat.zero_le _
  rw [pass_score_eq rows s x c v b m means after] at leq
  exact (Nat.add_le_add_left (leq.trans (scoreNat_le ..)) score).trans_lt cap

/-- At the end of a commit, each native bin contains exactly the conditional
mean after fixing the chosen label. -/
theorem commit_image_cache {C I : Type*} [DecidableEq C] [Fintype I] {z : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (before : ∀ j, b.before (binOrdinal z j).val = incidentSum rows c s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (distinct : Function.Injective b.addr) (j : Bins z) :
    b.image m ((z+1)^2+(z+1)) (b.addr (binOrdinal z j).val) =
      cache rows (insert c s) (Function.update x c v) j := by
  rw [b.image_at _ _ _ (binOrdinal z j).isLt (fun _ _ _ _ he => distinct he),means,before,after]
  exact congrFun (commit_cache rows s x c v) j

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedScan

/-! # Native sparse iteration on one owned symbol row

Each counter position first prepares its physical address and computes a one-bit
flag. Only a set flag enters the supplied packet or singleton fragment. The
trace allowance charges the fragment only for the selected counter positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Finset

/-- Natural image of one unsigned cursor increment. -/
def increment (r : Reg) (z : NatState) : NatState :=
  ⟨Function.update z.reg r (z.reg r + 1), z.mem⟩

/-- The callback must preserve the cursor and its unit increment register
and establish the next invariant after the scanner advances. -/
def nextAt (I : ℕ → NatState → Prop) (r : Reg) (i : ℕ) (z : NatState) : Prop :=
  z.reg 1 = 1 ∧ z.reg r = i ∧ I (i+1) (increment r z)

/-- The scalar offset loop used inside one accepted singleton pair. -/
def bitLoop (body : Code) : Code :=
  .seq (.copy 20 0) (.whileLt 20 21 (.seq body (.binary .add 20 20 1)))

/-- Fixed-control scan of the candidate interval in registers 18 and 19.
The address calculation returns its `0`/`1` flag in register 40. -/
def rowLoop (candidate body : Code) : Code :=
  .whileLt 18 19 (.seq candidate (.seq (.ifEq 40 1 body .nop) (.binary .add 18 18 1)))

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem incrementTest {r : Reg} {i : ℕ} {I : ℕ → NatState → Prop}
    {s : Bank w} {m : Memory w} (h : nextAt I r i (.ofWords s m)) (fit : i+1 < 2^w) :
    TestRun pub macros (.binary .add r r 1) s m 1 True (I (i+1)) := by
  obtain ⟨unit, cursor, hn⟩ := h
  have safe : (Code.binary .add r r 1).fixedSafe w (readings pub) (.ofWords s m) := by
    change (NatState.ofWords s m).reg r + (NatState.ofWords s m).reg 1 < _
    rwa [unit,cursor]
  apply ((Code.runFixed _ pub macros s m safe).mono le_rfl ?_).asTest rfl
  intro z hz
  rw [hz]
  change I (i+1) ⟨Function.update _ r ((NatState.ofWords s m).reg r + (NatState.ofWords s m).reg 1),_⟩
  rw [unit]
  exact hn

private theorem branchTest {s : Bank w} {m : Memory w} {a b : Code} {v : ℕ} {ok : Prop}
    {P : NatState → Prop}
    (chosen : TestRun pub macros (if s 40 = s 1 then a else b) s m v ok P) :
    TestRun pub macros (.ifEq 40 1 a b) s m (1+v) ok P := by
  constructor
  · intro good
    obtain ⟨es,t,mt,run,cap,post⟩ := chosen.complete good
    exact ⟨_,t,mt,Runs.ifEq run,show 1+traceCost es ≤ _ from Nat.add_le_add_left cap _,post⟩
  · intro es t mt run
    obtain ⟨_,_,ht⟩ := CellDispatch.eq_split run
    exact chosen.sound ht

/-- Iterate over scalar bits only when a caller actually enters this fragment.
The callback receives each offset once and its test must pass at every offset. -/
theorem bitLoop_run (body : Code) (bits : ℕ) (cost : ℕ → ℕ) (good : ℕ → Prop)
    (I : ℕ → NatState → Prop) (fit : bits < 2^w)
    (regs : ∀ j z, I j z → z.reg 20 = j ∧ z.reg 21 = bits)
    (visit : ∀ j < bits, ∀ s m, I j (.ofWords s m) →
      TestRun pub macros body s m (cost j) (good j) (nextAt I 20 j))
    (s : Bank w) (m : Memory w) (hz : readings s 0 = 0)
    (start : I 0 ⟨Function.update (readings s) 20 0, readings m⟩) :
    TestRun pub macros (bitLoop body) s m (2 + ∑ j ∈ range bits, (cost j + 2))
      (∀ j < bits, good j) (I bits) := by
  have init := ((Code.copy 20 0).runFixed pub macros s m trivial).asTest rfl
  let visitCost j := cost j + 1
  have step j (hj : j < bits) s m (hi : I j (.ofWords s m)) :=
    ((visit j hj s m hi).seq (fun _ _ hh => incrementTest hh (Nat.lt_of_le_of_lt hj fit))).mono
      le_rfl (show good j ∧ True ↔ good j by simp) (fun _ hh => hh)
  have scan := init.seq (fun t mt ht => test_counted_loop 20 21 (.seq body (.binary .add 20 20 1))
    bits visitCost good I regs step 0 (Nat.zero_le _) t mt (by
      rw [ht]
      change I 0 ⟨Function.update (readings s) 20 (readings s 0), readings m⟩
      rwa [hz]))
  apply scan.mono ?_ ?_ (fun _ h => h)
  · simp only [Code.slots, visitCost, Nat.add_assoc, Nat.reduceAdd, Nat.Ico_zero_eq_range]
    omega
  · simp

/-- Checked execution of the native row iterator. Its exact loop allowance
includes address/filter work per candidate and callback work only at the
owned packet or singleton addresses which pass the physical digit test. -/
theorem rowLoop_run (candidate body : Code) (N prep : ℕ) (cost : ℕ → ℕ) (emit : ℕ → Bool)
    (good : ℕ → Prop) (I P : ℕ → NatState → Prop) (fit : N < 2^w)
    (regs : ∀ i z, I i z → z.reg 18 = i ∧ z.reg 19 = N)
    (prepare : ∀ i < N, ∀ s m, I i (.ofWords s m) →
      TestRun pub macros candidate s m prep True (P i))
    (flag : ∀ i z, P i z → z.reg 1 = 1 ∧ z.reg 40 = (emit i).toNat)
    (visit : ∀ i < N, emit i = true → ∀ s m, P i (.ofWords s m) →
      TestRun pub macros body s m (cost i) (good i) (nextAt I 18 i))
    (skip : ∀ i < N, emit i = false → ∀ z, P i z → nextAt I 18 i z)
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop candidate body) s m
      ((∑ i ∈ range N, (prep+3 + if emit i then cost i else 1))+1)
      (∀ i < N, emit i = true → good i) (I N) := by
  let v i := if emit i then cost i else 1
  have step i (hi : i < N) s m (hh : I i (.ofWords s m)) := by
    let g := emit i = true → good i
    have choose s m (p : P i (.ofWords s m)) :
        TestRun pub macros (.ifEq 40 1 body .nop) s m (1+v i) g (nextAt I 18 i) := by
      apply branchTest
      obtain ⟨h1,h40⟩ := flag i _ p
      cases he : emit i with
      | true =>
        have eqn : s 40 = s 1 := Fin.ext (h40.trans (he ▸ h1.symm))
        simpa [eqn, v, he, g] using visit i hi he s m p
      | false =>
        have ne : s 40 ≠ s 1 := by
          intro e
          have e' : (NatState.ofWords s m).reg 40 = (NatState.ofWords s m).reg 1 := congrArg Fin.val e
          simp [h1,h40,he] at e'
        have hn : TestRun pub macros .nop s m 1 True (nextAt I 18 i) := ((Code.nop.runFixed pub macros s m trivial).mono le_rfl
          (fun z eqn => by rw [eqn]; exact skip i hi he _ p)).asTest rfl
        simpa [ne,v,he,g] using hn
    have run := (prepare i hi s m hh).seq (fun t mt h =>
      (choose t mt h).seq (fun _ _ hnext => incrementTest hnext (Nat.lt_of_le_of_lt hi fit)))
    exact run.mono (Nat.le_refl _) (show True ∧ g ∧ True ↔ g by simp) (fun _ h => h)
  have run := test_counted_loop 18 19 _ N _ (fun i => emit i = true → good i) I
    regs step 0 (Nat.zero_le _) s m start
  apply run.mono ?_ ?_ (fun _ h => h)
  · rw [Nat.Ico_zero_eq_range]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro i _
    dsimp only [v]
    omega
  · simp

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryProgram

/-! # The executable public placement directory in Proposition 7.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word)

/-- Wire encoding of the populated seven-word demand rows. -/
def encodeRows (w : ℕ) (rows : List Row) : List (Word w) :=
  rows.flatMap fun r => r.words.map (word w)

/-- No hidden padding or record separator intervenes between the seven-word rows. -/
theorem encodeRows_length (w : ℕ) (rows : List Row) :
    (encodeRows w rows).length = 7*rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change ((r.words.map (word w)) ++ encodeRows w rs).length = 7*(rs.length+1)
    rw [List.length_append,List.length_map,ih]
    change 7+7*rs.length = _
    omega

/-- The final word memory is the compact row directory together with its true populated
count. The output base remains in frame word 8. -/
def publish {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row) : Memory w :=
  Function.update (putWords m base (encodeRows w rows)) (frame+9) (word w rows.length)

/-- Given the reconstructed placements and word room, the actual fixed RAM table returns
the complete seven-word directory and its count. There is one constant number of native
ticks per candidate, including the empty candidates and terminal loop test. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let d := frameLayout (readings pub) (readings m)
    let f := frameField (readings pub) (readings m)
    let pp := placement (readings m) (f 64)
    let lp := placement (readings m) (f 65)
    let rows := d.directory pp lp
    0 < d.teams → 0 < d.processors → 0 < d.block →
    (pub 0).val+70 < f 8 → d.stride < 2^w → f 8+7*d.candidates < 2^w →
    f 8+7*d.candidates ≤ f 64 → f 8+7*d.candidates ≤ f 65 →
    (∀ i < d.candidates, if i < 2*d.entries then LayoutFitsPrivate d w (f 64) pp i
      else LayoutFitsLive d w (f 65) lp i) →
    ∃ es t, Runs pub macros program s m es t (publish m (pub 0).val (f 8) rows) ∧
      traceCost es ≤ setup.slots + (candidate.slots+19)*d.candidates + 8 := by
  intro d f pp lp rows ht hr hb before stride room hpb hlb fits
  have safe := setup_safe (w := w) (readings pub) (readings m) (readings s) ht hr hb (by
    change (pub 0).val+70 < 2^w
    omega) (by change d.candidates < 2^w; omega) stride
  obtain ⟨es,u,hsetup,ct,values⟩ := setup.runReadOnly pub macros m s safe
  have ready := setup_eval (readings pub) (readings m) (readings s)
  rw [← values] at ready
  obtain ⟨prepared,hi,ha,base⟩ := ready
  have hf : 0 < d.fields := Nat.zero_lt_succ _
  obtain ⟨fs,v,loop,ft,ptr,end21⟩ := scan_runs d (f 64) (f 65) pp lp pub macros 0
    d.candidates (Nat.zero_add _) ⟨hr,hf⟩ fits u m (f 8) prepared hi ha rfl rfl ⟨room,hpb,hlb⟩
  have eq : stream (d.row pp lp) w 0 d.candidates = encodeRows w rows :=
    stream_directory d pp lp w
  rw [eq] at loop ptr
  rw [encodeRows_length] at ptr
  have vbase : (v 21).val = f 8 := (congrArg Fin.val end21).trans base
  obtain ⟨gs,t,finishRun,gt⟩ := finish_runs pub macros v (putWords m (f 8) (encodeRows w rows))
    (f 8) rows.length vbase ptr (by omega)
  refine ⟨_,_,.seq hsetup (.seq loop finishRun),?_⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at *
  omega

/-- The populated count and every occupied output address can be read by the next stage. -/
theorem publish_read {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) :
    publish m frame base rows (frame+9) = word w rows.length ∧
      ∀ i : Fin (encodeRows w rows).length, publish m frame base rows (base+i) = (encodeRows w rows)[i] := by
  refine ⟨Function.update_self ..,fun i => ?_⟩
  rw [publish,Function.update_of_ne (by omega : base+i.val ≠ frame+9)]
  exact putWords_read ..

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteCellEvaluation

/-! # Exact physical field factors on cells of the substituted input network

A fixed tuple of original cable and port bits determines one passing report per
cell, even when a selected entry vanishes. Summing over these reported words
recovers the complete local tensor product. Partitioning sites by their actual
cell labels gives the original network contraction after summing the shared wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F]

/-- Signed sparse validation followed by deterministic finite-field output. -/
noncomputable def scan (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : N.Assignment) (x : Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : F :=
  let B := directory N sites table w
  let z := bank N a x (tail N w c)
  let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map z
  (B.weight z : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table w))
      FieldPowers.factor (fun _ => 1) (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- Sum over every possible report without changing the field weight or the
number of choices of the underlying cable assignment. -/
theorem sum_scan (sites : List N.Site) (table : N.Tables F) (w : ℕ) (fits : sites.length < 2^w)
    (a : N.Assignment) (x : Ports bits) :
    (∑ c, scan N sites table w a x c) = (sites.map (N.read table a x)).prod := by
  obtain ⟨chosen,ok,uniq⟩ := unique_claims N sites table w fits a x
  let good (c : Fin (Fintype.card F) → Fin w → Bool) := ∀ j,
    (ids N sites table a x).count j.val = ((VPVNP.RAMSerialization.wordBits w).symm (c j)).val
  have eqc c : good c ↔ c = chosen := ⟨fun h => uniq c ((countsValid_iff ..).mpr h),
    fun h => h ▸ (countsValid_iff ..).mp ok⟩
  have val c : scan N sites table w a x c = if c = chosen then (sites.map (N.read table a x)).prod else 0 := by
    have h := scan_claims N sites table w a x c
    change scan N sites table w a x c = if good c then _ else 0 at h
    simpa only [eqc] using h
  simp [val]

variable {Cell : Type} [Fintype Cell] (cell : N.Site → Cell)

/-- Choose an order on the sites actually assigned to this cell, as permitted
in the nonuniform literal description of the proposed network. -/
noncomputable def siteList (v : Cell) : List N.Site :=
  List.ofFn fun i : Fin (Fintype.card {s : N.Site // cell s = v}) =>
    ((Fintype.equivFin {s : N.Site // cell s = v}).symm i).val

omit [Fintype P] [Fintype F] [Fintype Cell] in
private theorem siteList_prod (table : N.Tables F) (a : N.Assignment) (x : Ports bits) (v : Cell) :
    ((siteList N cell v).map (N.read table a x)).prod = ∏ s : {s : N.Site // cell s = v}, N.read table a x s.val := by
  rw [siteList,List.map_ofFn,List.prod_ofFn]
  exact (Fintype.equivFin {s : N.Site // cell s = v}).symm.prod_comp (fun s => N.read table a x s.val)

omit [Fintype Cell] in
/-- Each cell has exactly one successful tuple at the logarithmic field width
chosen from the number of its actual sites. -/
theorem sum_scan_cell (table : N.Tables F) (a : N.Assignment) (x : Ports bits) (v : Cell) :
    let w := Nat.clog 2 ((siteList N cell v).length+1)
    (∑ c, scan N (siteList N cell v) table w a x c) = ∏ s : {s : N.Site // cell s = v}, N.read table a x s.val := by
  intro w
  exact (sum_scan N _ _ w (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) _ _).trans
    (siteList_prod N cell table a x v)

/-- The exact input bit-network tensor, as the product of physically checked
cell scalars summed over the independent original internal cable words. -/
theorem value_by_cells (table : N.Tables F) (x : Ports bits) :
    N.value table x = ∑ a : N.Assignment, ∏ v : Cell,
      let sites := siteList N cell v
      ∑ c, scan N sites table (Nat.clog 2 (sites.length+1)) a x c := by
  unfold Network.value
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fintype.prod_fiberwise cell (N.read table a x)]
  exact Finset.prod_congr rfl fun v _ => (sum_scan_cell N cell table a x v).symm

end FieldDirectory

end BorderVNP
end Computability
end OAI

end
