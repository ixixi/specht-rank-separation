module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0184
public import OAI.Computability.BorderVNP.PlaneProof.S0176
public import OAI.Computability.BorderVNP.PlaneProof.S0183
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0185
public import OAI.Computability.BorderVNP.PlaneProof.S0147
public import OAI.Computability.BorderVNP.PlaneProof.S0157
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0041
public import OAI.Computability.BorderVNP.PlaneProof.S0076
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.BorderVNP.PlaneProof.S0070

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeGroupPhysicalRows

/-! # Group-weight words for the strict shared-record schedule

The square declaration matrix is scanned in both orders. The physical emitter
visits each increasing pair once. For a fixed group, its neighboring symbols
correspond bijectively to the emitted records incident to that group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical Finset

variable {n d blocks K h : ℕ}

private def neighborRow (s : Fin d) (t : {t : Fin d // s ≠ t}) : Symbols d :=
  if h : s < t.val then ⟨(s,t.val),h⟩ else ⟨(t.val,s),lt_of_le_of_ne (le_of_not_gt h) t.property.symm⟩

private theorem neighborRow_pair (s : Fin d) (t : {t : Fin d // s ≠ t}) :
    Sym2.mk (neighborRow s t).val.1 (neighborRow s t).val.2 = Sym2.mk s t.val := by
  unfold neighborRow
  split <;> first | rfl | exact Sym2.eq_swap

/-- The square-matrix histogram reads exactly the lengths of the strict shared
records charged by the emitter, including co-located team endpoints. -/
theorem incidentWidth_eq_strict (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) :
    incidentWidth blocks K h D s = SharedRows.incident blocks K h D s := by
  let width (r : Sym2 (Fin d)) := D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r
  let cost (p : Symbols d) := if s = p.val.1 ∨ s = p.val.2 then SharedRows.reserved blocks K h D p else 0
  have injective : Function.Injective (neighborRow s) := by
    intro x y hxy
    apply Subtype.ext
    apply (Sym2.mkEmbedding s).injective
    exact (neighborRow_pair s x).symm.trans ((congrArg (fun p : Symbols d => Sym2.mk p.val.1 p.val.2) hxy).trans
      (neighborRow_pair s y))
  have uncovered (p : Symbols d) (miss : p ∉ Set.range (neighborRow s)) : cost p = 0 := by
    apply ite_eq_right
    rintro (hp|hp)
    · subst s
      exact miss ⟨⟨p.val.2,p.property.ne⟩,Subtype.ext (by simp [neighborRow,p.property])⟩
    · subst s
      exact miss ⟨⟨p.val.1,p.property.ne'⟩,Subtype.ext (by simp [neighborRow,p.property.not_gt])⟩
  have hit (t : {t : Fin d // s ≠ t}) : width (Sym2.mk s t.val) = cost (neighborRow s t) := by
    have belongs : s = (neighborRow s t).val.1 ∨ s = (neighborRow s t).val.2 := by
      unfold neighborRow
      split <;> simp
    simp only [cost,ite_eq_left belongs,SharedRows.reserved,neighborRow_pair,width,add_comm]
  calc
    incidentWidth blocks K h D s = ∑ t : {t : Fin d // s ≠ t}, width (Sym2.mk s t.val) := by
      rw [← sum_subtype (univ.filter fun t : Fin d => s ≠ t) (fun _ => by simp)
        (fun t => width (Sym2.mk s t)),sum_filter]
      simp only [incidentWidth,ne_eq,ite_not,width]
    _ = ∑ p, cost p := Fintype.sum_of_injective (neighborRow s) injective _ cost uncovered hit
    _ = _ := rfl

/-- The exact group words read for routing are the integer joint costs used by
the least-load pass. Both physical enumerations use the same original deliveries. -/
theorem PhysicalImage.weight_eq_groupWords {l : Layout} {mem : ℕ → ℕ} {b : ℕ}
    {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (image : PhysicalImage l mem blocks b K h D label recv w) (s : Fin l.groups) :
    l.weight mem s.val = SharedRows.groupWords (label ∘ recv) w blocks K h b D s.val := by
  rw [image.weight_eq,incidentWidth_eq_strict,SharedRows.groupWords,dite_eq_left s.isLt]
  rfl

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMClear

/-! # Initializing the local counter array through the actual instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Locate the team's fresh counter bank and initialize the clear-loop cursor. -/
def clearSetup : Code := .block [readFrame 48 60 61 32,readFrame 49 60 61 33,
  .constant 50 0,.constant 51 0,.constant 63 1]

/-- Explicitly write one zero word and advance the coordinate number. -/
def clearStep : Code := .block [.binary .add 52 48 50,.store 52 51,.binary .add 50 50 63]

/-- The scratch contents before the routine may be arbitrary. -/
def clear : Code := .seq clearSetup (.whileLt 50 49 clearStep)

/-- Memory after resetting a prefix of the team's local counters. -/
def cleared {α : Type*} [Zero α] (m : ℕ → α) (base n a : ℕ) : α :=
  if base≤a ∧ a<base+n then 0 else m a

private theorem cleared_succ {α : Type*} [Zero α] (m : ℕ → α) (base n : ℕ) :
    Function.update (cleared m base n) (base+n) 0 = cleared m base (n+1) := by
  funext a
  by_cases h : a=base+n
  · subst a; simp [cleared]
  · rw [Function.update_of_ne h]
    unfold cleared; split_ifs <;> first | rfl | omega

private structure ClearState (base dim i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  baseEq : z.reg 48=base
  limit : z.reg 49=dim
  cursor : z.reg 50=i
  zeroEq : z.reg 51=0
  oneEq : z.reg 63=1
  mem : z.mem=cleared orig base i

variable {w : ℕ}

private theorem clear_step_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base dim i : ℕ) (orig : ℕ → ℕ)
    (hi : i<dim) (room : base+dim<2^w) (hs : ClearState base dim i orig (.ofWords s m)) :
    BoundedRun pub mac clearStep s m clearStep.slots (ClearState base dim (i+1) orig) := by
  let z := NatState.ofWords s m
  change ClearState base dim i orig z at hs
  obtain ⟨b,d,c,zeroEq,oneEq,mem⟩ := hs
  have safe : clearStep.fixedSafe w (readings pub) z := by
    simp [clearStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,b,c,oneEq]; omega
  apply (clearStep.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change ClearState base dim (i+1) orig (clearStep.fixedEval (readings pub) z)
  constructor
  case mem =>
    simp [clearStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,b,c,zeroEq,mem,
      cleared_succ]
  all_goals simp [clearStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,b,d,c,zeroEq,oneEq]

/-- Every local coordinate starts at zero after the native routine, independently of
old memory. All other addresses retain their preceding values. -/
theorem clear_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (hr : f.resident pub m) (fit : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac clear s m es t (cleared m f.localBase f.dim) ∧
      traceCost es ≤ clearSetup.slots+4*f.dim+1 := by
  obtain ⟨base,dim,_,_,_,_,_,_,_,_⟩ := hr
  obtain ⟨dir,room,_,_,_,_,_,_,_⟩ := fit
  have hw : w≠0 := by rintro rfl; simp at dir
  have safe : clearSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [clearSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOpFits,readings,hw]; omega
  obtain ⟨a,t,ra,ha,ht⟩ := clearSetup.runReadOnly pub mac m s safe
  have init : ClearState f.localBase f.dim 0 (readings m) (.ofWords t m) := by
    constructor
    case mem => funext i; simp [cleared,NatState.ofWords]
    all_goals
      change readings t _ = _
      rw [ht]
      simp [clearSetup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,base,dim]
  obtain ⟨b,z,mz,rb,hb,hz⟩ := run_counted_loop pub mac 50 49 clearStep f.dim clearStep.slots
    (fun i => ClearState f.localBase f.dim i (readings m)) (fun _ _ h => ⟨h.cursor,h.limit⟩)
    (fun i hi su mu h => clear_step_runs pub mac su mu f.localBase f.dim i _ hi room h)
    0 (by omega) t m init
  have hm : mz=cleared m f.localBase f.dim := by
    funext j
    apply Fin.ext
    simpa only [cleared,NatState.ofWords,readings,apply_ite Fin.val,Fin.val_zero] using congrFun hz.mem j
  refine ⟨_,_,ra.seq (hm ▸ rb),?_⟩
  rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.sub_zero,show clearStep.slots = 3 by decide] at hb; omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelNative

/-! # Reading all §8.1 labels back from the initialized native directory

The fixed program receives only the original compressed cable and delivery tables
and their allocation frame. It reconstructs the sparse index, tries every legal label,
commits the least minimizer, and writes the same codes as the mathematical label scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA RoutingISA.LabelTrial VPVNP.BurstRAM

/-- The three quantities used by the physical bin pass are exactly the old mean
and old and new incident subtotals on the assigned prefix. -/
theorem indexed_means (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (al : Allocated l)
    (lab z : ℕ) (hz : l.labels = z+1) (sep : lab+l.cells ≤ l.heads) :
    IndexedBinMeans l m ep lab z (image l m).mem := by
  intro c v p rows t b traffic
  let s := cellsBefore l.cells c.val
  let x := stage traffic z c.val
  have view := image_view l m al ep
  have old := stage_cache l m ep al (image l m) view lab z hz sep c.val c.isLt.le
  have prior (o : Fin l.cells) : o ∈ s ↔ o < c := by
    change o ∈ cellsBefore l.cells c.val ↔ o.val < c.val
    simp only [cellsBefore,Finset.mem_filter,Finset.mem_univ,true_and]
  have demand : t (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l m i).1 = c.val then (deliveryAt l m i).2 else 0) l.deliveryCount := by
    have ah := al.heads
    have an := al.nodes
    have ad := al.data
    exact (old.inputs _ (show l.heads ≤ l.data+c.val by omega)
      (show l.data+c.val < l.cableMean by have := c.isLt; omega)).trans (view.data c.val c.isLt)
  have weights (j) := p.incident_tables l m ep t c s x v hz prior (fun o ho => old.labels o ho) demand j
  exact ⟨s,x,old.means,fun j => congrArg Prod.fst (weights j),fun j => congrArg Prod.snd (weights j)⟩

/-- Every native probe and arithmetic operation on the reachable tables is justified by
the initial public allocation and a single polynomial envelope on the input widths. -/
theorem fitted_tables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (al : Allocated l)
    (lab z w : ℕ) (hz : l.labels = z+1) (sep : lab+l.cells ≤ l.heads)
    (addresses : l.dataMean+l.labels ≤ 2^w) (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) :
    (l.trialFrame lab).Fitted w z (directoryRows l m) (image l m).mem := by
  obtain ⟨count,cab,dat,means,score⟩ := wordCaps l m ep w cap
  have ah := al.heads
  have an := al.nodes
  have ad := al.data
  have ac := al.cableMean
  have space : ChooserSpace l m lab w := ⟨addresses,by omega,cab,dat⟩
  rw [hz] at means score
  exact indexed_frame_fitted (image_view l m al ep) al ep (Or.inl sep) space hz count means score
    (indexed_means l m ep al lab z hz sep)

/-- Execute the deterministic public §8.1 chooser on the actual compressed arrays.
Every output word equals its least-minimizer code, including in empty or singleton
cell layouts. The trace bound includes index construction, every bin trial and commit,
and the cost of addressing each output. Words below both the heads and the label array
retain their original values. -/
theorem native_table_codes {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let l := layout base before
    let lab := before (base+48)
    ∀ (ep : Endpoints l before), Allocated l → l.labels = z+1 → lab+l.cells ≤ l.heads →
    base+56 < l.heads → l.dataMean+l.labels ≤ 2^w →
    wordEnvelope l.labels (inputWidth l before) < 2^w →
    ∃ tr t mt, Runs pub macros directoryProgram s m tr t mt ∧ traceCost tr ≤ directoryTicks l z before ∧
      (t 1).val = l.cells ∧
      (∀ c : Fin l.cells, (mt (lab+c.val)).val = (Physical.tableCodes l before ep z c).val) ∧
      ∀ addr < lab, mt addr = m addr := by
  intro before base l lab ep al hz sep frame addresses cap
  have fit := Fits.of_envelope l before ep w (hz ▸ Nat.zero_lt_succ _) addresses cap
  have chooser := fitted_tables l before ep al lab z w hz sep addresses cap
  have ah := al.heads
  have an := al.nodes
  have ad := al.data
  have ac := al.cableMean
  have hf : base+56 < 2^w := by omega
  obtain ⟨tr,t,mt,run,cost,done,mem,_⟩ := directoryProgram_run pub macros z s m frame hf al ep fit chooser
  let rows := directoryRows l before
  let p := l.trialFrame lab
  let init := (image l before).mem
  change readings mt = p.prefix z rows init l.cells at mem
  have view := image_view l before al ep
  have last := stage_cache l before ep al _ view lab z hz sep l.cells le_rfl
  refine ⟨_,_,_,run,cost,done,?_,?_⟩
  · intro c
    change readings mt (lab+c.val) = _
    rw [mem,← stage_tables l before ep z]
    exact last.labels c c.isLt
  · intro addr h
    apply Fin.ext
    change readings mt addr = before addr
    rw [mem]
    have sepCache : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using ac
    rw [p.prefix_off z rows init l.cells addr]
    · exact view.input _ (by omega)
    · intro i _ eq
      have low := p.cacheAddr_lower sepCache i
      change l.cableMean ≤ p.cacheAddr i at low
      omega
    · intro j _; change addr ≠ lab+j; omega

/-- The ordinary team dispatcher fetches precisely the events of the constructed run.
Each event consumes zero guess bits, has positive sign and costs one ordinary tick. -/
theorem directory_dispatch {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m tr t mt} (r : Runs pub macros directoryProgram s m tr t mt) :
    TeamRAM.execute (directoryProgram.program.fetch pub macros) ⟨0,s⟩ m (tr.map TeamRAM.Event.choices) = some tr ∧
    traceCost tr = tr.length ∧ ∀ e ∈ tr, e.choices = [] ∧ e.sign = .plus :=
  ⟨r.execute,r.deterministic_cost directoryProgram_deterministic,r.unsigned_events (by decide)⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingWireBroadcast

/-! # Equivalence of the physical broadcast comparison and the message check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

private theorem incident_block {R : ℕ} (u v : Fin (R+1)) (h : u ≠ v) :
    Incident u (blockOf u v h) := by unfold blockOf; split <;> simp [Incident]

private theorem exists_partner {R : ℕ} {u : Fin (R+1)} {b : Block (R+1)} (hu : Incident u b) :
    ∃ (v : Fin (R+1)) (h : u ≠ v), blockOf u v h = b := by
  obtain ⟨⟨x,y⟩,hxy⟩ := b
  rcases hu with rfl | rfl
  · exact ⟨y,hxy.ne,by simp [blockOf,hxy]⟩
  · exact ⟨x,hxy.ne.symm,by simp [blockOf,not_lt_of_gt hxy]⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The concrete header check in one team compares precisely the broadcasts
of its incident blocks. The reference partner is the one selected by the native code. -/
theorem TransferBank.broadcast_iff (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) :
    (G.transferFrame u L.header A.dst).Agrees (readings A.mem) ↔
      ∀ b c : Block (R+1), Incident u b → Incident u c →
        (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c := by
  let f := G.transferFrame u L.header A.dst
  have hv := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,hv.2⟩
  have hp : u ≠ partner := fun h => hv.1 (congrArg Fin.val h.symm)
  have read (v : Fin (R+1)) (h : u ≠ v) (i : Fin L.header) :
      readings A.mem (f.addr v i) = ((L.exteriorEquiv ext).broadcast (blockOf u v h) i).toNat :=
    G.read_message_header L u v h pin ext A.ibase A.hbase A.starbase A.mem A.physical hw i
  constructor
  · intro h b c hb hc
    obtain ⟨v,hd,rfl⟩ := exists_partner hb
    obtain ⟨z,he,rfl⟩ := exists_partner hc
    funext i
    have hr (v : Fin (R+1)) (hd : u ≠ v) :
        ((L.exteriorEquiv ext).broadcast (blockOf u v hd) i).toNat =
          ((L.exteriorEquiv ext).broadcast (blockOf u partner hp) i).toNat :=
      (read v hd i).symm.trans ((h v v.isLt (fun he => hd (Fin.ext he.symm)) i i.isLt).trans (read partner hp i))
    have hx := (hr v hd).trans (hr z he).symm
    have inject : Function.Injective Bool.toNat := by decide
    exact inject hx
  · intro h v hv hd j hj
    let z : Fin (R+1) := ⟨v,hv⟩
    have hz : u ≠ z := fun he => hd (congrArg Fin.val he.symm)
    let i : Fin L.header := ⟨j,hj⟩
    have he := congrFun (h _ _ (incident_block u z hz) (incident_block u partner hp)) i
    exact (read z hz i).trans ((congrArg Bool.toNat he).trans (read partner hp i).symm)

/-- Running the physical header comparison at all teams is precisely the common
broadcast condition of the global message check. -/
theorem transfer_broadcasts_iff (hw : 0 < w)
    (A : ∀ u, TransferBank G pin ext L.width w L.header u) :
    (∀ u, (G.transferFrame u L.header (A u).dst).Agrees (readings (A u).mem)) ↔
      LocalBroadcast (L.exteriorEquiv ext).broadcast :=
  forall_congr' (fun u => (A u).broadcast_iff hw)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingWirePadding

/-! # Padding scans of the physical routing blocks

The scan begins immediately after both directed legs. Its endpoint is the actual
processor count times the link width. In either orientation these are exactly
the padding components of the corresponding unordered block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- Scanning one partner's physical suffix is equivalent to requiring all padding
variables in the associated unordered message block to be zero. -/
theorem TransferBank.padding_iff (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (v : Fin (R+1)) (hd : u ≠ v) :
    let f := G.transferFrame u L.header A.dst
    f.ZeroFrom (readings A.mem) (f.usedPrefix A.schedule.fit L.width v) v ↔
      ∀ i : Fin (L.slack (blockOf u v hd)), (L.exteriorEquiv ext).padding ⟨blockOf u v hd,i⟩ = false := by
  intro f
  let b := blockOf u v hd
  let start := L.header + (legLoad L.three L.width b.val.1 b.val.2 + legLoad L.three L.width b.val.2 b.val.1)
  have hs : f.usedPrefix A.schedule.fit L.width v = start := by
    change L.header + legLoad L.three L.width u v + legLoad L.three L.width v u = _
    by_cases huv : u < v <;> simp [start,b,blockOf,huv,Nat.add_assoc,Nat.add_comm]
  have cap : f.capacity = r*link := Nat.mul_comm ..
  have room : start ≤ r*link := by simpa only [start,Nat.add_assoc] using L.fits b
  have len : L.slack b = r*link-start := by simp only [WireLayout.slack,start,Nat.add_assoc]
  have read (i : Fin (L.slack b)) : readings A.mem (f.addr v (start+i.val)) =
      ((L.exteriorEquiv ext).padding ⟨b,i⟩).toNat := by
    simpa only [start,b,f,BroadcastFrame.addr,Wiring.transferFrame,Nat.add_assoc] using
      G.read_message_padding L u v hd pin ext A.ibase A.hbase A.starbase A.mem A.physical hw i
  rw [hs]
  constructor
  · intro h i
    apply Bool.toNat_eq_zero.mp
    rw [← read i]
    apply h _ (Nat.le_add_right ..)
    have hi : i.val < r*link-start := len ▸ i.isLt
    omega
  · intro h j hstart hj
    let i : Fin (L.slack b) := ⟨j-start,by rw [len]; omega⟩
    have he : start+i.val = j := Nat.add_sub_of_le hstart
    exact he ▸ (read i).trans (Bool.toNat_eq_zero.mpr (h i))

/-- All teams' actual suffix scans check exactly all global padding bits. -/
theorem transfer_padding_iff (hw : 0 < w)
    (A : ∀ u, TransferBank G pin ext L.width w L.header u) :
    (∀ u v : Fin (R+1), u ≠ v →
      let f := G.transferFrame u L.header (A u).dst
      f.ZeroFrom (readings (A u).mem) (f.usedPrefix (A u).schedule.fit L.width v) v) ↔
      ∀ i, (L.exteriorEquiv ext).padding i = false := by
  constructor
  · intro h i
    obtain ⟨⟨⟨u,v⟩,huv⟩,i⟩ := i
    have hp := ((A u).padding_iff hw v huv.ne).mp (h u v huv.ne)
    have hb : blockOf u v huv.ne = ⟨(u,v),huv⟩ := by simp [blockOf,huv]
    rw [hb] at hp
    exact hp i
  · intro h u v hd
    exact ((A u).padding_iff hw v hd).mpr fun _ => h _

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingWireRelay

/-! # The native relay test on the two physical message positions

Each routed data bit occurs once on each side of its relay. Reading the two
computed addresses in the relay's own RAM gives exactly the pair compared by
the global message check. Both words are genuine Boolean values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- Reading a routed address at the relay gives the appropriate physical message
variable, even though the leg is indexed by its logical endpoint. -/
theorem TransferBank.read_relay_hop (hw : 0 < w) {v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header v) {u : Fin (R+1)}
    (p : Hop L.three L.width u v) :
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val / ((R+1)-2))) =
      ((L.exteriorEquiv ext).hop u v p).toNat := by
  have hd := hop_ne_relay p
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  have neq : v.val ≠ u.val := fun he => hd (Fin.ext he.symm)
  simp only [routedAddress,f0,f1,f3,f4,Wiring.transferFrame,ite_eq_right neq]
  exact G.read_message_leg L v u hd.symm pin ext A.ibase A.hbase A.starbase A.mem
    A.physical hw p (blockOf_swap ..) (readings A.pub) A.schedule.table f5

/-- Equality of the two initialized physical words at the checked quotient is
equivalent to equality of the two legs of this bit in the abstract routing message. -/
theorem TransferBank.relay_hop_iff (hw : 0 < w) {v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header v) {u : Fin (R+1)}
    (p : Hop L.three L.width u v) :
    RelayWordAgrees (readings A.pub) (readings A.mem) u v p.1 (p.2.val / ((R+1)-2)) ↔
      (L.exteriorEquiv ext).hop u v p =
        (L.exteriorEquiv ext).hop p.1 v (otherHop L.three L.width p) := by
  let p' := otherHop L.three L.width p
  have hr := A.read_relay_hop hw p'
  change readings A.mem (routedAddress (readings A.pub) (readings A.mem) p.1 v u (p.2.val/((R+1)-2))) = _ at hr
  rw [RelayWordAgrees,A.read_relay_hop hw p,hr]
  have inj : Function.Injective Bool.toNat := by decide
  exact ⟨fun h => inj h.1,fun h => ⟨congrArg Bool.toNat h,Bool.toNat_lt _⟩⟩

/-- On all relays together, the individual native tests impose precisely the
relay clause of the global physical-assignment check. -/
theorem transfer_relays_iff (hw : 0 < w) (A : ∀ v, TransferBank G pin ext L.width w L.header v) :
    (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
      RelayWordAgrees (readings (A v).pub) (readings (A v).mem) u v p.1 (p.2.val / ((R+1)-2))) ↔
      ∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
        (L.exteriorEquiv ext).hop u v p = (L.exteriorEquiv ext).hop p.1 v (otherHop L.three L.width p) := by
  exact forall_congr' fun u => forall_congr' fun v => forall_congr' fun p => (A v).relay_hop_iff hw p

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataProgram

/-! # Native construction of the initial transmission table from all data demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.Directory.ISA (putWords putWords_append putWords_outside putWords_read)
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- Wire-format words of one lowered data row in the initial memory. -/
def encoded (d : Layout) (m : Memory w) (i : ℕ) : List (Word w) :=
  (record d (readings m) (demandAt (readings m) (d.input+i*7))).map (word w)

/-- The stream emitted through the first `i` demand rows. -/
def emittedPrefix (d : Layout) (m : Memory w) : ℕ → List (Word w)
  | 0 => []
  | i+1 => emittedPrefix d m i ++ encoded d m i

private theorem prefix_length (d : Layout) (m : Memory w) (i : ℕ) : (emittedPrefix d m i).length = i*7 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [emittedPrefix,List.length_append,ih]; change i*7+7 = (i+1)*7; omega

/-- All output words and the published physical count. -/
def publish (d : Layout) (pub : Arg → Word w) (m : Memory w) : Memory w :=
  Function.update (putWords m d.output (emittedPrefix d m d.count)) ((pub 0).val+13) (word w d.count)

/-- The complete output directory is separate from the raw demands and the two owner
words used by each demand. Either ordering of the allocated intervals is supported. -/
structure Separate (d : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Disjoint raw input and emitted record spans. -/
  raw : d.input+d.count*7 ≤ d.output ∨ d.output+d.count*7 ≤ d.input
  /-- Disjoint two-word owner entry for each active input record. -/
  owner : ∀ i < d.count, let atOwner := d.owners+(demandAt mem (d.input+i*7)).cell*2
    atOwner+2 ≤ d.output ∨ d.output+d.count*7 ≤ atOwner

private theorem prefix_input {d : Layout} {m : Memory w} {i : ℕ} (hi : i < d.count)
    (sep : Separate d (readings m)) :
    let m' := putWords m d.output (emittedPrefix d m i)
    demandAt (readings m') (d.input+i*7) = demandAt (readings m) (d.input+i*7) ∧
    let addr := d.owners+(demandAt (readings m) (d.input+i*7)).cell*2
    readings m' addr = readings m addr ∧ readings m' (addr+1) = readings m (addr+1) := by
  let m' := putWords m d.output (emittedPrefix d m i)
  have same (x : ℕ) (hx : x < d.output ∨ d.output+i*7 ≤ x) : readings m' x = readings m x :=
    congrArg Fin.val (putWords_outside m d.output x (emittedPrefix d m i) (by rwa [prefix_length]))
  have field (j : ℕ) (hj : j < 7) := same (d.input+i*7+j) (by rcases sep.raw with h | h <;> omega)
  have own := sep.owner i hi
  refine ⟨?_,same _ (by dsimp only at own; omega),same _ (by dsimp only at own; omega)⟩
  unfold demandAt
  congr 1
  all_goals first | exact field 0 (by decide) | exact field 1 (by decide) | exact field 2 (by decide) | exact field 3 (by decide) | exact field 4 (by decide) | exact field 5 (by decide) | exact field 6 (by decide)

private theorem finish_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (count : ℕ) (hc : (s 5).val = count) (frame : (pub 0).val+13 < 2^w) :
    ∃ es t, Runs pub macros (writeFrame 5 62 63 13) s m es t
      (Function.update m ((pub 0).val+13) (word w count)) ∧ traceCost es ≤ 4 := by
  let a := Function.update s 62 (pub 0)
  let b := Function.update a 63 (13 : Word w)
  let c := Function.update b 62 (pub 0 + 13)
  have ra : Runs pub macros (.publicWord 62 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  have rb : Runs pub macros (.constant 63 13) a m [tick w] b m := Runs.localStep _ rfl rfl
  have rc : Runs pub macros (.binary .add 62 62 63) b m [tick w] c m :=
    Runs.localStep _ rfl (by simp [Code.atom,BinaryOp.eval,c,b,a])
  have st := Runs.store pub macros 62 5 c m
  have addr : (c 62).val = (pub 0).val+13 := by
    change (pub 0 + Fin.ofNat _ 13).val = _
    rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : 13 < 2^w),Nat.mod_eq_of_lt frame]
  have val : c 5 = word w count := by
    have bound := (s 5).isLt
    apply Fin.ext
    rw [word_val _ _ (by omega)]
    simpa [c,b,a] using hc
  rw [addr, val] at st
  have run : Runs pub macros (writeFrame 5 62 63 13) s m _ _ _ := ra.seq (rb.seq (rc.seq st))
  exact ⟨_,_,run,run.cost_le_slots (by decide)⟩

/-- The fixed native compiler lowers every actual data demand, places its seven
addressed words at the start of the output directory, and publishes the number to
frame field 13. Its charge is linear in the number of demands. -/
theorem program_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let d := layout (readings pub) (readings m)
    (pub 0).val+72 < 2^w → 0 < d.pins.teams → d.pins.stride < 2^w →
    d.output+d.count*7 < 2^w → Separate d (readings m) →
    (∀ i < d.count, RowFits w d (readings m) i) →
    ∃ es t, Runs pub macros program s m es t (publish d pub m) ∧
      traceCost es ≤ setup.slots + d.count*(step.slots+1) + 5 := by
  intro d frame teams stride room sep fits
  obtain ⟨es,a,ra,ca,ha⟩ := setup.runReadOnly pub macros m s (setup_safe _ _ _ frame teams stride)
  let M (i : ℕ) := putWords m d.output (emittedPrefix d m i)
  let Inv (i : ℕ) (s : Bank w) (mt : Memory w) := Prepared d i (readings s) ∧ mt = M i
  have init : Inv 0 a m := ⟨ha ▸ setup_eval _ _ _, rfl⟩
  have next (i : ℕ) (hi : i < d.count) (v : Bank w) (mt : Memory w) (iv : Inv i v mt) :
      ∃ fs z mz, Runs pub macros step v mt fs z mz ∧ Inv (i+1) z mz ∧ traceCost fs ≤ step.slots := by
    obtain ⟨hv,rfl⟩ := iv
    obtain ⟨row,howner,hbank⟩ := prefix_input hi sep
    let r := demandAt (readings m) (d.input+i*7)
    have ok := fits i hi
    have fit' : RowFits w d (readings (M i)) i :=
      ⟨ok.input,by simpa only [M,row] using ok.owner,by simpa only [M,row,hbank] using ok.destination,
        by simpa only [M,row] using ok.source⟩
    have words : (record d (readings (M i)) (demandAt (readings (M i)) (d.input+i*7))).map (word w) = encoded d m i := by
      simp only [M, row, record, howner, hbank, encoded]
    obtain ⟨fs,z,rz,hz,cost⟩ := step_runs pub macros v (M i) hv fit' (by omega)
    rw [words] at rz
    refine ⟨fs,z,_,rz,⟨hz,?_⟩,cost⟩
    simp only [M,emittedPrefix,putWords_append,prefix_length]
  obtain ⟨fs,z,mz,loop,ih,cl⟩ := loop_runs 10 5 step d.count (fun _ => step.slots) Inv
    (fun _ _ _ iv => ⟨iv.1.index,iv.1.input.2.1⟩) next 0 (Nat.zero_le _) a m init
  obtain ⟨gs,t,finish,cf⟩ := finish_runs pub macros z mz d.count ih.1.input.2.1 (by omega)
  rw [ih.2] at loop finish
  refine ⟨_,t,ra.seq (loop.seq finish),?_⟩
  rw [cost_append,cost_append]
  simp only [Nat.Ico_zero_eq_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at cl
  omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateMeterCallCost

/-! # Physical time for the trusted private clock, including resetting and cleaning its tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

private theorem cells_eq_sum (a : Alphabet Γ g) {v : ℕ} (ts : Fin v → SymbolTape Γ) :
    cells (tracks a ts) = ∑ i : Fin v, ∑ j : Fin g,
      (((ts i).track a j).left.length + ((ts i).track a j).right.length) := by
  unfold cells tracks
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun z : Fin v × Fin g =>
    ((ts z.1).track a z.2).left.length + ((ts z.1).track a z.2).right.length) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]

/-- The initial tapes occupy at most one encoded input string and one encoded unary clock. -/
theorem timedInput_cells_le (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :
    cells (timedInput M mark bs N) ≤ (N+bs.length)*g := by
  rw [timedInput,cells_eq_sum,Fin.sum_univ_succ]
  simp only [TeamPrivateTimeout.timedTapes,Fin.cons_zero,Fin.cons_succ]
  rw [← cells_eq_sum]
  have data := input_cells_le M.alphabet M.digit M.inputTape bs
  have timer : ∑ j : Fin g, (((TeamPrivateTimeout.meter M.alphabet.blank mark [] N).track M.alphabet j).left.length +
        ((TeamPrivateTimeout.meter M.alphabet.blank mark [] N).track M.alphabet j).right.length) ≤ N*g := by
    cases N <;> simp [TeamPrivateTimeout.meter,SymbolTape.track]
    nlinarith
  rw [Nat.add_mul]
  exact Nat.add_le_add timer data

/-- A uniform linear physical time bound in the actual burst, unary budget, and native steps. -/
theorem steps_le (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) {n choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      n M.start (timedInput M mark bs N) choices out u) :
    steps bs N n u ≤ (2*g+4)*bs.length + (2*g+9)*N + n*(3*((m+1)*g)+2) + 2*((m+1)*g)+10 := by
  have cleanup := TeamPrivateFragment.run_cost_le native
  have init := timedInput_cells_le M mark bs N
  have len : bs.tail.length ≤ bs.length := by simp
  have reset : N-1 ≤ N := Nat.sub_le ..
  have lenBound := Nat.mul_le_mul_left (g+4) len
  have resetBound := Nat.mul_le_mul_left (g+4) reset
  unfold steps TeamPrivateInput.steps TeamPrivateMeterReset.steps
  nlinarith

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionLegCapacity

/-! # Capacity of the two-hop schedule of the actual descriptor table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset Filter VPVNP.BurstRAM

/-- Bit width charged to this team's exterior budget by one descriptor. A
co-located pair is processed locally, and hence has zero exterior width. -/
def TableRow.exteriorWidth (r : TableRow) (u : ℕ) : ℕ :=
  if r.first ≠ r.second ∧ (r.first = u ∨ r.second = u) then r.width else 0

private theorem index_injective {R a b c d : ℕ} (hb : b < R) (hd : d < R)
    (h : a*R+b = c*R+d) : a = c ∧ b = d := by
  have smaller {x y p q : ℕ} (hxy : x < y) (hp : p < R) : x*R+p < y*R+q := by
    have h := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hxy)
    rw [Nat.succ_mul] at h
    omega
  have eq : a = c := by
    rcases lt_trichotomy a c with hlt | eq | hgt
    · exact False.elim ((smaller (q := d) hlt hb).ne h)
    · exact eq
    · exact False.elim ((smaller (q := b) hgt hd).ne h.symm)
  subst c
  exact ⟨rfl,by omega⟩

/-- A valid row-major pair key identifies precisely one unordered pair. -/
theorem TableLayout.pairKey_eq_iff (l : TableLayout) {a b c d : ℕ}
    (ha : a < l.teams) (hb : b < l.teams) (hc : c < l.teams) (hd : d < l.teams) :
    l.pairKey a b = l.pairKey c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    obtain ⟨lo,hi⟩ := index_injective (max_lt ha hb) (max_lt hc hd) h
    change min a b = min c d at lo
    omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · simp only [TableLayout.pairKey, min_comm, max_comm]

private theorem demand_rows (l : TableLayout) (row : ℕ → TableRow)
    (labels : ∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) (u v : Fin l.teams) :
    Routing.demand (l.widthMatrix row) u v = ∑ i ∈ range l.count,
      if (row i).first ≠ (row i).second ∧
        ((row i).first = u.val ∧ (row i).second = v.val ∨ (row i).first = v.val ∧ (row i).second = u.val)
      then (row i).width else 0 := by
  by_cases e : u = v
  · subst v
    rw [Routing.demand, ite_eq_left rfl]
    symm
    apply sum_eq_zero
    intro i _
    split
    next h => exact False.elim (h.1 ((h.2.elim id id).1.trans (h.2.elim id id).2.symm))
    next => rfl
  · have mono : Monotone (@Fin.val l.teams) := fun _ _ h => h
    simp only [Routing.demand, ite_eq_right e, TableLayout.widthMatrix, TableLayout.pairWidth,
      mono.map_min, mono.map_max]
    apply sum_congr rfl
    intro i hi
    obtain ⟨ha,hb⟩ := labels i (mem_range.mp hi)
    simp only [← show l.pairKey u.val v.val = min u.val v.val*l.teams+max u.val v.val from rfl,
      l.pairKey_eq_iff ha hb u.isLt v.isLt]

private theorem row_width_sum {R : ℕ} (r : TableRow) (u : Fin R) (ha : r.first < R) (hb : r.second < R) :
    (∑ v : Fin R, if r.first ≠ r.second ∧
      (r.first = u.val ∧ r.second = v.val ∨ r.first = v.val ∧ r.second = u.val)
      then r.width else 0) = r.exteriorWidth u := by
  by_cases eq : r.first = r.second
  · simp [eq, TableRow.exteriorWidth]
  simp only [TableRow.exteriorWidth, ne_eq, eq, not_false_eq_true, true_and]
  by_cases a : r.first = u.val
  · have b : r.second ≠ u.val := fun h => eq (a.trans h.symm)
    let t : Fin R := ⟨r.second,hb⟩
    have partner (v : Fin R) : r.second = v.val ↔ v = t :=
      ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
    simp [a, b, partner]
  · by_cases b : r.second = u.val
    · let t : Fin R := ⟨r.first,ha⟩
      have partner (v : Fin R) : r.first = v.val ↔ v = t :=
        ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
      simp [a, b, partner]
    · simp [a, b]

/-- Summing the table-driven demand over all partners counts every incident
nonlocal descriptor once, with its entire width, and counts local rows zero times. -/
theorem TableLayout.demand_sum_eq (l : TableLayout) (row : ℕ → TableRow)
    (labels : ∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) (u : Fin l.teams) :
    ∑ v, Routing.demand (l.widthMatrix row) u v = ∑ i ∈ range l.count, (row i).exteriorWidth u := by
  simp_rw [demand_rows l row labels]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact row_width_sum _ _ (labels i (mem_range.mp hi)).1 (labels i (mem_range.mp hi)).2

/-- At the manuscript's rounded link scale, the actual per-team widths of the
descriptor table guarantee room for the common prefix and both directions of
every physical block. The threshold precedes the team count and table. -/
theorem eventually_table_leg_capacity {α ξ : ℝ} (hξ : 0 ≤ ξ) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, ∀ (l : TableLayout) (row : ℕ → TableRow),
      (∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) → ∀
      (hR : 2 < l.teams) (f : BroadcastFrame), 1 ≤ f.processors →
      (l.teams : ℝ) ≤ (n : ℝ) ^ (2*α) → (f.header : ℝ) ≤ f.processors * (n : ℝ) ^ (24/25 : ℝ) →
      f.link = TeamScales.link ξ l.teams n →
      (∀ u : Fin l.teams, ∑ i ∈ range l.count, (row i).exteriorWidth u ≤
        TeamScales.exterior ξ f.processors n / 64) →
      ∀ u v, f.header + Routing.legLoad hR (l.widthMatrix row) u v +
        Routing.legLoad hR (l.widthMatrix row) v u ≤ f.capacity := by
  filter_upwards [Routing.eventually_fit_block hξ gap] with n h
  intro l row labels hR f procs teams header link budget u v
  have widthBudget (x : Fin l.teams) := (l.demand_sum_eq row labels x).le.trans (budget x)
  simpa only [BroadcastFrame.capacity, link, Nat.mul_comm f.processors] using
    h f.processors l.teams f.header hR procs teams header (l.widthMatrix row) widthBudget u v

/-- At every sufficiently large length, the actual memory image supplies the endpoint
schedule, both addresses of the relay traversal, and the fitted span of every native
row. Only the descriptor widths enter the incident exterior budget. -/
theorem eventually_table_schedule {α ξ : ℝ} (hξ : 0 ≤ ξ) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : ℕ) (l : TableLayout) (row : ℕ → TableRow)
      (before : ℕ → ℕ) (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame)
      (teams : f.teams = l.teams),
      l.Image row before (readings m) → l.Allocated w → l.RowsFit w row → l.recordsMatch row before →
      (pub 0).val = l.frame → l.frameFields before → f.At (readings pub) (readings m) →
      f.Fits w (pub 0).val → (l.teams : ℝ) ≤ (n : ℝ) ^ (2*α) →
      (f.header : ℝ) ≤ f.processors * (n : ℝ) ^ (24/25 : ℝ) → f.link = TeamScales.link ξ l.teams n →
      (∀ u : Fin l.teams, ∑ i ∈ range l.count, (row i).exteriorWidth u ≤
        TeamScales.exterior ξ f.processors n / 64) →
      Transmission.Schedule f (Transmission.tableWidth l row teams) pub m ∧
      RelayRooms w l.teams (fun u y => l.partnerLength row u f.team y) (readings pub) (readings m) f.team ∧
      ∀ i < l.count, Transmission.ScheduledRange f (Transmission.tableWidth l row teams)
        (Transmission.tableRange l m i) := by
  filter_upwards [eventually_table_leg_capacity hξ gap] with n cap
  intro w l row before pub m f teams image al rowsFit initial hf loaded im fit scale head link budget
  have capacity := cap l row (fun i hi => (rowsFit.labels i hi).2) al.teamCount f fit.procs scale head link budget
  exact ⟨Transmission.Schedule.of_table image al pub hf loaded f im fit teams capacity,
    image.relayRooms al (readings pub) hf loaded f im fit capacity,
    fun _ hi => Transmission.ScheduledRange.of_table image al rowsFit initial f teams hi⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedGeometryWords

/-! # Word room for the real intercell traffic and the checked group thresholds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open TeamScales Filter

/-- Both scaled capacity thresholds and the label optimizer's full score envelope
fit the paper's word width. The incoming literal rows and the crossing wires use
the same processor count and the same exterior scale. -/
theorem eventually_publication_words {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (nonneg : 0 ≤ ξ) (gap : ξ < α/3) :
    ∀ᶠ k : ℕ in atTop, ∀ (D : Packing.Directory.Layout) (w wires : ℕ),
      let X := exterior ξ D.processors k
      D.DestinationBounds → D.literal = literal α k → D.teams ≤ k → logWidth D.processors k^2 ≤ w →
      wires ≤ 2*D.teams*X →
      1000000 < 2^w ∧ 1000000*X*D.teams < 2^w ∧
        wordEnvelope (labelCount α a k) (wires+D.teams*((D.fields+1)*(D.processors*D.literal))) < 2^w := by
  filter_upwards [eventually_envelope hα a small nonneg 1000000 0, eventually_literals_le gap 3] with k room lanes
  intro D w wires X bounds lit teamCount wide cables
  let maxVolume := 1000000*(X*D.teams+1)
  have fit : wordEnvelope (labelCount α a k) maxVolume < 2^w := by
    simpa only [Nat.zero_add] using room D.processors D.teams w 0 maxVolume bounds.processors teamCount wide
      (Nat.zero_le _) le_rfl
  have few : D.fields+1 ≤ 3 := by have := bounds.fields; omega
  have data : (D.fields+1)*(D.processors*D.literal) ≤ X :=
    (Nat.mul_le_mul_right _ few).trans (by simpa only [←Nat.mul_assoc,lit] using lanes D.processors)
  have widthBound : wires+D.teams*((D.fields+1)*(D.processors*D.literal)) ≤ maxVolume := by
    have h := Nat.mul_le_mul_left D.teams data
    have hc : wires ≤ 2*(X*D.teams) := by simpa only [Nat.mul_assoc,Nat.mul_comm D.teams X] using cables
    rw [Nat.mul_comm D.teams X] at h
    dsimp only [maxVolume]
    omega
  have less : maxVolume ≤ wordEnvelope (labelCount α a k) maxVolume := by
    unfold wordEnvelope
    have base : maxVolume ≤ (maxVolume+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    have pos : 0 < (labelCount α a k+1)^6 := pow_pos (by omega) _
    exact base.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_right _ pos))
  have limit := less.trans_lt fit
  refine ⟨?_,?_,lt_of_le_of_lt ?_ fit⟩
  · dsimp only [maxVolume] at limit
    omega
  · dsimp only [maxVolume] at limit
    rw [Nat.mul_assoc]
    omega
  · unfold wordEnvelope
    gcongr

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelProducerVolumes

/-! # Exact traffic volumes of the sparse cable and delivery producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex
open scoped BigOperators Classical

/-- Even the *raw* width sum of all reserved slots counts only physical cables
between distinct final cells. Holes and absorbed rows have actual width word zero. -/
theorem raw_width_sum {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val) :
    (∑ i, (row F x i).width) = ∑ e : N.CrossingEdge cell, N.width e.val := by
  let E := wireOrd N cell edgeID
  symm
  apply Fintype.sum_of_injective E E.injective
  · intro i hi
    rw [row_unused N cell aux siteID edgeID portID F h code i hi]
  · intro e
    rw [row_crossing N cell aux siteID edgeID portID F h code e]
    split <;> simp_all

end Packing.CableTriples

namespace Packing.Directory

open scoped BigOperators

/-- Every nonempty candidate is sourced at an actual team. In the private region
this follows from intersection with the allocated concatenation of processor tails. -/
theorem Layout.populated_team (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {r : Row} (mem : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,positive⟩ := (d.mem_directory_iff pp lp r).mp mem
  by_cases priv : i < 2*d.entries
  · simp only [Layout.row,ite_eq_left priv] at positive ⊢
    let j := i/2
    let tail := d.literal/2
    let start := j*d.description
    let k := i%2
    let p := slice start d.description tail k
    change 0 < p.2 at positive
    have hit := (mem_slice_iff start d.description tail k p.1).mp
      ⟨le_rfl,Nat.lt_add_of_pos_right positive⟩
    change _ ∧ p.1 < start+d.description ∧ _ ≤ p.1 ∧ _ at hit
    have a : j < d.entries := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    have h := (Nat.mul_le_mul_right d.description a).trans fits
    have upto : start+d.description ≤ d.teams*d.processors*tail := by
      simpa only [start,tail,Nat.succ_mul] using h
    have mul : (start/tail+k)*tail < (d.teams*d.processors)*tail := hit.2.2.1.trans_lt (hit.2.1.trans_le upto)
    exact (Nat.div_lt_iff_lt_mul hp).mpr (Nat.lt_of_mul_lt_mul_right mul)
  · simp only [Layout.row,ite_eq_right priv,Layout.liveRow]
    let pieces := d.literal/d.block+2
    have pos : 0 < pieces := Nat.zero_lt_succ _
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    apply (Nat.div_lt_iff_lt_mul hf).mpr
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold candidates at hi
    dsimp [pieces]
    omega

private theorem list_get_sum {α : Type*} (xs : List α) (f : α → ℕ) :
    (xs.map f).sum = ∑ i, f (xs.get i) := by
  conv_lhs => rw [← List.ofFn_get xs,List.map_ofFn,List.sum_ofFn]
  rfl

/-- All delivered widths, summed across both optional fields and every compact
row, are bounded by the manuscript's total source volume. -/
theorem Layout.populated_width (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2)) :
    ((d.directory pp lp).map Row.width).sum ≤ d.teams*((d.fields+1)*(d.processors*d.literal)) := by
  let rows := d.directory pp lp
  have splitRow (i : Fin rows.length) :
      (∑ t : Fin d.teams, if (rows.get i).team = t.val then (rows.get i).width else 0) = (rows.get i).width := by
    let t : Fin d.teams := ⟨(rows.get i).team,d.populated_team pp lp hp hf fits (List.get_mem ..)⟩
    change (∑ u : Fin d.teams, if t.val = u.val then (rows.get i).width else 0) = _
    simp only [Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have team (t : Fin d.teams) :
      (∑ i : Fin rows.length, if (rows.get i).team = t.val then (rows.get i).width else 0) ≤
        (d.fields+1)*(d.processors*d.literal) := by
    simpa only [list_get_sum] using d.populated_outgoing pp lp t.val hp hf hb
  rw [list_get_sum]
  change (∑ i : Fin rows.length, (rows.get i).width) ≤ _
  calc
    _ = ∑ i : Fin rows.length, ∑ t : Fin d.teams, if (rows.get i).team = t.val then (rows.get i).width else 0 :=
      Finset.sum_congr rfl (fun i _ => (splitRow i).symm)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _t : Fin d.teams, (d.fields+1)*(d.processors*d.literal) := Finset.sum_le_sum (fun t _ => team t)
    _ = _ := by simp

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTeamPinChoices

/-! # One substituted pin in the joint product of all team prefixes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open RoutingISA RoutingISA.Pins

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ibase hbase starbase : Fin (R+1) → ℕ)

/-- Exact bit-vector type guessed by the physical preparation on this team. -/
abbrev TeamGuess (u : Fin (R+1)) :=
  Fin (G.pinLayout u (ibase u) (hbase u) (starbase u)).guessWidth → Bool

/-- At the joint preparation stage only team zero has a nonempty guess
width. All other teams have the unique empty assignment. -/
def Wiring.jointGuess : (∀ u, TeamGuess G ibase hbase starbase u) ≃ (Fin d → Bool) where
  toFun z := z 0
  invFun b u := if e : u = 0 then e ▸ (show TeamGuess G ibase hbase starbase 0 from b)
    else fun j => False.elim (by
      have ne : u.val ≠ 0 := fun h => e (Fin.ext h)
      have width : (G.pinLayout u (ibase u) (hbase u) (starbase u)).guessWidth = 0 := ite_eq_right ne
      exact (Nat.not_lt_zero j.val (width ▸ j.isLt)))
  left_inv z := by
    funext u
    by_cases h : u = 0
    · subst u; rfl
    · funext j
      exfalso
      have h' : u.val ≠ 0 := fun eq => h (Fin.ext eq)
      have width : (G.pinLayout u (ibase u) (hbase u) (starbase u)).guessWidth = 0 := ite_eq_right h'
      exact Nat.not_lt_zero j.val (width ▸ j.isLt)
  right_inv _ := rfl

/-- Separate the raw guessed pin and one native preparation return per
team. The post-pin state of each team is its actual state for this guess. -/
def Wiring.jointPrefixes (Prep : ∀ u, TeamGuess G ibase hbase starbase u → Type*) :
    (∀ u : Fin (R+1), Σ b : TeamGuess G ibase hbase starbase u, Prep u b) ≃
      (Σ b : Fin d → Bool, ∀ u, Prep u ((G.jointGuess ibase hbase starbase).symm b u)) :=
  let e := G.jointGuess ibase hbase starbase
  let a : (∀ u, Σ b, Prep u b) ≃ (Σ b : ∀ u, TeamGuess G ibase hbase starbase u, ∀ u, Prep u (b u)) :=
    { toFun := fun z => ⟨fun u => (z u).1,fun u => (z u).2⟩
      invFun := fun z u => ⟨z.1 u,z.2 u⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  a.trans (Equiv.sigmaCongrLeft' (β := fun b => ∀ u, Prep u (b u)) e)

end TeamContraction

end BorderVNP
end Computability
end OAI

end
