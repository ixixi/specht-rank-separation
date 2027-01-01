module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0141
public import OAI.Computability.BorderVNP.PlaneProof.S0113
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0139
public import OAI.Computability.BorderVNP.PlaneProof.S0138
public import OAI.Computability.BorderVNP.PlaneProof.S0051
public import OAI.Computability.BorderVNP.PlaneProof.S0142

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISAChooser

/-! # Public frame, score, and reference images for the native label chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Load the alphabet, arrays and cell count, and start at cell zero. -/
def setup : Code := .block [
  readFrame 0 62 63 56, readFrame 19 62 63 11, readFrame 21 62 63 48,
  readFrame 28 62 63 49, readFrame 29 62 63 50, readFrame 34 62 63 51,
  readFrame 35 62 63 52, readFrame 36 62 63 53, .constant 1 0, .constant 23 0,
  .constant 20 1, .constant 30 4, .binary .mul 38 0 0, .binary .add 39 38 0]

/-- Score one candidate, including a fresh zero accumulator. -/
def candidate : Code := .seq (.constant 16 0) (pass false binContrib)

/-- Commit the winning candidate by replacing each scaled cache word. -/
def commit : Code := pass true binContrib

/-- Complete finite instruction table after the linked incidence index has been built. -/
def program : Code := .seq setup (assign candidate commit)

/-- The fixed label program contains only ordinary deterministic operations. -/
theorem program_deterministic : program.deterministic = true := by decide

set_option maxHeartbeats 600000 in
/-- Loading the allocated frame preserves shared memory and produces every static
parameter of the chooser. Only the last frame address and the bin count need room. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hf : (pub 0).val + 56 < 2^w)
    (hz : let p := Frame.decode (pub 0).val (readings m); p.Z^2+p.Z < 2^w) :
    let p := Frame.decode (pub 0).val (readings m)
    ∃ tr t, Runs pub macros setup s m tr t m ∧ traceCost tr ≤ setup.slots ∧
      p.loaded (.ofWords t m) ∧ (t 1).val = 0 := by
  intro p
  let z := NatState.ofWords s m
  have fs (d : Reg) (f : Word 8) (z' : NatState) (h : f.val ≤ 56) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z' :=
    readFrame_fixedSafe d f _ _ w (by change (pub 0).val+f.val < _; omega)
  have safe : setup.fixedSafe w (readings pub) z := by
    change (readings m ((pub 0).val+56))^2 + readings m ((pub 0).val+56) < 2^w at hz
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,fs,z,
      NatState.ofWords,readings,pow_two] at hz ⊢
    have hw : w ≠ 0 := by rintro rfl; simp at hf
    simp_all
    omega
  obtain ⟨tr,t,mt,r,hcost,he⟩ := setup.runFixed pub macros s m safe
  have eqmem : mt = m := funext fun a => Fin.ext (congrFun (congrArg NatState.mem he) a)
  subst mt
  refine ⟨_,t,r,hcost,?_,?_⟩
  · intro k hk
    rw [he]
    simp only [params,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        readFrame_fixedEval,Frame.param,Frame.decode,p,addressOp,NatState.ofWords,readings,pow_two]
  · change (NatState.ofWords t m).reg 1 = 0
    rw [he]
    simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval]

/-- Score computed from the true old means and the new incident contributions. -/
def Frame.score (p : Frame) (c : ℕ) (m : ℕ → ℕ) (rows : List Incident) (v : ℕ) :=
  (p.bins c v m rows).score m (p.Z^2+p.Z)

/-- The first minimizing label in public numeric order. -/
def Frame.winner (p : Frame) (z c : ℕ) (m : ℕ → ℕ) (rows : List Incident) : Fin (z+1) :=
  Cube.firstMinimum (fun v => p.score c m rows v.val)

/-- Full committed mean table before writing the cell label. -/
def Frame.updated (p : Frame) (z c : ℕ) (m : ℕ → ℕ) (rows : List Incident) : ℕ → ℕ :=
  (p.bins c (p.winner z c m rows).val m rows).image m (p.Z^2+p.Z)

/-- The mathematical memory image after the first `c` decisions. The recurrence
takes its minimizer over unbounded natural scores. -/
def Frame.prefix (p : Frame) (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | c+1 => let t := p.prefix z rows m c
           Function.update (p.updated z c t (rows c)) (p.labels+c) (p.winner z c t (rows c)).val

/-- Conditions on physical addresses and natural arithmetic at the bin probes of a pass. -/
structure PassRoom (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (rows : List Incident) (change : Bool) : Prop where
  /-- The incidence links are valid and all of their address computations fit. -/
  room : ∀ i < p.Z^2+p.Z, p.room w c v i ((p.bins c v m rows).memory change m i) rows
  /-- Earlier cache writes preserve the row data and labels used by this bin. -/
  same : ∀ i < p.Z^2+p.Z, p.incident c v i ((p.bins c v m rows).memory change m i) rows =
    p.incident c v i m rows
  /-- Each visited bin and the accumulated integer score fit the selected word width. -/
  fit : ∀ i < p.Z^2+p.Z, (p.bins c v m rows).fits change w m 0 i

/-- Native cost of one whole pass excluding the optional score-accumulator reset. -/
def Frame.passTicks (p : Frame) (rows : List Incident) :=
  (p.Z^2+p.Z)*(24*rows.length+18)+2

/-- Static register invariant independent of memory. -/
def Frame.registers {w : ℕ} (p : Frame) (s : Bank w) := ∀ k ∈ params, (s k).val = p.param k.val

/-- Assigning a scratch register preserves the fixed layout parameters. -/
theorem Frame.registers_update {w : ℕ} {p : Frame} {s : Bank w} (h : p.registers s)
    {r : Reg} (off : r ∉ params) (u : Word w) : p.registers (Function.update s r u) := by
  intro k hk
  have ne : k ≠ r := by rintro rfl; exact off hk
  rw [Function.update_of_ne ne]
  exact h k hk

/-- A run that does not overwrite any layout parameter preserves the static frame. -/
theorem Frame.registers_run {w : ℕ} {p : Frame} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m c tr t mt} (h : p.registers s) (r : Runs pub macros c s m tr t mt)
    (kept : ∀ k ∈ params, c.keeps k = true) : p.registers t := by
  intro k hk
  rw [r.keepsReg (kept k hk)]
  exact h k hk

/-- The fitted native trial fragment computes its score from the physical old means
and all incident-after sums, leaving shared memory unchanged. -/
theorem candidate_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (rows : List Incident)
    (h : p.registers s) (hc : (s 1).val = c) (hv : (s 2).val = v)
    (room : PassRoom p w c v (readings m) rows false) :
    ∃ tr t, Runs pub macros candidate s m tr t m ∧ traceCost tr ≤ p.passTicks rows+1 ∧
      p.registers t ∧ (t 1).val = c ∧ (t 16).val = p.score c (readings m) rows v := by
  let u := Function.update s 16 (0 : Word w)
  have init : Runs pub macros (.constant 16 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu := p.registers_update h (r := 16) (by decide) (0 : Word w)
  have u16 : (u 16).val = 0 := by simp [u]
  obtain ⟨fs,t,mt,run,cost,_,score,mem⟩ := framePass_run pub macros false p c v u m rows hu
    (by simpa (config := {decide := true}) [u] using hc)
    (by simpa (config := {decide := true}) [u] using hv) room.room room.same
    (by simpa only [u16] using room.fit)
  have mt' : mt = m := funext fun j => Fin.ext (congrFun mem j)
  subst mt
  have rr : Runs pub macros candidate s m _ t m := init.seq run
  refine ⟨_,_,rr,?_,p.registers_run h rr (by decide),?_,?_⟩
  · change 1+traceCost fs ≤ _; unfold Frame.passTicks; omega
  · rw [rr.keepsReg (k := 1) (by decide)]; exact hc
  · simpa only [PassBins.total,u16,Frame.score,Bool.false_eq_true,ite_false,Nat.zero_add] using score

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderInstallSetup

/-! # Loading frame scalars and calculating the dense cube bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM

/-- Load every primary input before modifying shared memory. Registers 21–33 hold the
thirteen output fields, in address order. The widths and volume are filled later. -/
def setup : Code := .block [readFrame 20 62 63 63, readFrame 34 62 63 59,
  readFrame 25 62 63 60, readFrame 28 62 63 109, readFrame 30 62 63 110,
  readFrame 33 62 63 111, .constant 1 1, .constant 26 0, .constant 37 2,
  .binary .mul 35 34 34, .binary .mul 23 35 25, .constant 21 13,
  .binary .add 21 20 21, .binary .add 22 21 23, .binary .add 24 22 23,
  .binary .add 29 24 25, .binary .sub 36 35 34, .binary .div 36 36 37,
  .binary .mul 40 37 28, .constant 27 0, .copy 45 25]

/-- Register contents for the entries which survive both size computations. -/
structure Static (l : Inputs) (r : Reg → ℕ) : Prop where
  /-- Cursor increment. -/
  one : r 1 = 1
  /-- Initial output cursor. -/
  header : r 20 = l.header
  /-- Computed rows. -/
  actual : r 21 = l.header+13
  /-- Declared rows. -/
  claimed : r 22 = l.header+13+l.entries
  /-- Length of each row array. -/
  entries : r 23 = l.entries
  /-- Start of the directional totals. -/
  totals : r 24 = l.header+13+2*l.entries
  /-- Direction count. -/
  a : r 25 = l.a
  /-- Initial coordinate value. -/
  chosen : r 26 = 0
  /-- Number of blocks. -/
  blocks : r 28 = l.blocks
  /-- Packet-bank base. -/
  bank : r 29 = l.packetBase
  /-- Geometry prefix. -/
  profile : r 30 = l.profile
  /-- Declaration cap. -/
  cap : r 33 = l.cap

/-- Scratch registers are outside the static output fields. -/
theorem Static.congr {l : Inputs} {r s : Reg → ℕ} (hs : Static l r)
    (keep : ∀ j : Reg, j.val ≤ 33 → j ≠ 27 → j ≠ 31 → j ≠ 32 → s j = r j) : Static l s := by
  rcases hs with ⟨h1,h20,h21,h22,h23,h24,h25,h26,h28,h29,h30,h33⟩
  constructor <;> first | exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans (by assumption)

set_option maxHeartbeats 1800000 in
/-- The physical reads return the bank layout and initialize both accumulators. -/
theorem setup_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (loaded : l.Loaded (readings pub) (readings m))
    (fit : l.Fits w n bits (readings pub 0)) :
    BoundedRun pub mac setup s m setup.slots (fun z => Static l z.reg ∧ z.reg 40 = 2*l.blocks ∧
      z.reg 36 = l.d.choose 2 ∧ z.reg 27 = 0 ∧ z.reg 45 = l.a ∧ z.mem = readings m) := by
  rcases loaded with ⟨hh,hd,ha,hb,hp,hc⟩
  simp only [frameField] at hh hd ha hb hp hc
  have sz : l.d ≤ l.d*l.d := Nat.le_mul_self l.d
  have sub : l.d*l.d-l.d = l.d*(l.d-1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have pair : 2*l.blocks < 2^w := (show 2*l.blocks ≤ 2*l.blocks*max 1 ((l.d.choose 2)^n) by
    exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..))).trans_lt fit.packets
  have hbank := fit.bank
  simp only [Inputs.packetBase,Inputs.entries] at hbank
  have ff (dst : Reg) (f : Word 8) (st : NatState) (bound : f.val ≤ 111) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) st :=
    readFrame_fixedSafe _ _ _ _ _ (lt_of_le_of_lt (Nat.add_le_add_left bound _) fit.primary)
  have square := fit.square
  apply (Code.runFixed setup pub mac s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · constructor <;> simp (config := {decide := true}) [setup,Code.block,readFrame_fixedEval,
        Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,hh,hd,ha,hb,hp,hc,
        Inputs.entries,Inputs.packetBase,two_mul,Nat.add_assoc]
    all_goals simp (config := {decide := true}) [setup,Code.block,readFrame_fixedEval,Code.fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,hh,hd,ha,hb,hp,hc,sub,Nat.choose_two_right]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,NatState.ofWords,hh,hd,ha,hb,hp,hc,
      ff _ _ _ (by decide : (63 : Word 8).val ≤ 111),ff _ _ _ (by decide : (59 : Word 8).val ≤ 111),
      ff _ _ _ (by decide : (60 : Word 8).val ≤ 111),ff _ _ _ (by decide : (109 : Word 8).val ≤ 111),
      ff _ _ _ (by decide : (110 : Word 8).val ≤ 111),ff _ _ _ (by decide : (111 : Word 8).val ≤ 111),
      square,sz,pair]
    have hw : w ≠ 0 := by rintro rfl; simp at hbank
    omega

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePairDirectory

/-! # Native frame-to-directory computation for ordered label pairs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The three actual memory loads for a particular source and destination label
recover exactly their kind, first packet index and vertex number. -/
theorem Image.lookup {l : Layout} {orig mem : ℕ → ℕ} (h : Image l orig l.count mem)
    (u v : ℕ) (hu : u < l.Z) (hv : v < l.Z) :
    let addr := l.table+3*(u*l.Z+v)
    mem addr = kind l.d u v l.axes ∧ mem (addr+1) = firstPacketIndex l.d u v l.axes l.blocks ∧
      mem (addr+2) = vertexNo l.d u v l.axes := by
  have hq : u*l.Z+v < l.count := by
    have hb := Nat.mul_le_mul_right l.Z hu
    rw [Nat.succ_mul] at hb
    exact (Nat.add_lt_add_left hv _).trans_le hb
  have hz := Nat.zero_lt_of_lt hv
  have hd : (u*l.Z+v)/l.Z = u := by
    rw [Nat.mul_comm u, Nat.mul_add_div hz, Nat.div_eq_of_lt hv,Nat.add_zero]
  have hm : (u*l.Z+v)%l.Z = v := by
    rw [Nat.mul_comm u,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hv]
  exact ⟨by simpa only [Layout.entry,hd,hm,Nat.add_zero] using h.fields _ hq 0 (by decide),
    by simpa only [Layout.entry,hd,hm] using h.fields _ hq 1 (by decide),
    by simpa only [Layout.entry,hd,hm] using h.fields _ hq 2 (by decide)⟩

/-- Load the declaration frame and construct the full public pair directory. -/
def directory : Code := .seq setup pass

/-- Every ordered pair has its three prescribed words in the table at frame
field 91. All memory outside the table agrees with the input memory. -/
theorem run_directory {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : (pub 0).val = l.frame)
    (fields : l.Fields (readings m)) :
    BoundedRun pub mac directory s m
      (setup.slots+(2+l.count*(start.slots+l.axes*(body.slots+1)+1+commit.slots+1)))
      (RowState l (readings m) l.count) := by
  apply (run_setup pub mac l s m fit hf fields).seq
  intro t mt h
  have same : readings mt = readings m := h.2
  simpa only [same] using run_pass pub mac l t mt fit h.1

/-- Every terminating execution from the loaded frame produces the same complete
directory. The fixed instruction counts give the explicit native work bound. -/
theorem directory_image_of_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    {s t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)} (fit : l.Fits w) (hf : (pub 0).val = l.frame)
    (fields : l.Fields (readings m)) (run : Runs pub mac directory s m es t mt) :
    traceCost es ≤ 30 + l.count*(24+27*l.axes) ∧ RowState l (readings m) l.count (.ofWords t mt) := by
  obtain ⟨fs,u,mu,good,cap,rows⟩ := run_directory pub mac l s m fit hf fields
  obtain ⟨rfl,rfl,rfl⟩ := good.unique_of_deterministic (by decide) run
  refine ⟨cap.trans_eq ?_,rows⟩
  change 28+(2+l.count*(10+l.axes*(26+1)+1+12+1)) = 30 + l.count*(24+27*l.axes)
  ring

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISAPassFootprint

/-! # Separation of the incident-directory inputs from the bin cache

The sparse memory hypothesis refers to the addresses of the cells actually read:
the head, the delivery total, five addresses per incidence, and the cache words.
It permits empty lists and any physical order of the incident nodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- Probe addresses along the actual pointer chain, including the opposite-end labels. -/
def chainProbes (nodes labels : ℕ) (m : ℕ → ℕ) : ℕ → List Incident → List ℕ
  | _, [] => []
  | ptr, e :: es =>
    let a := nodeAddr nodes ptr
    [a,a+1,a+2,a+3,labels+e.other] ++ chainProbes nodes labels m (m a) es

/-- The input addresses used when scanning one cell in the cable and delivery bins. -/
def Frame.probes (p : Frame) (c : ℕ) (m : ℕ → ℕ) (es : List Incident) : List ℕ :=
  (p.heads+c) :: (p.demands+c) :: chainProbes p.nodes p.labels m (m (p.heads+c)) es

private theorem chain_transport (q : Query) (w : ℕ) (m n : ℕ → ℕ) (ptr : ℕ) (es : List Incident)
    (ch : Chain m q.nodes ptr es) (room : q.room w m ptr es)
    (same : ∀ a ∈ chainProbes q.nodes q.labels m ptr es, n a = m a) :
    Chain n q.nodes ptr es ∧ q.room w n ptr es ∧ q.sums n es = q.sums m es := by
  induction ch with
  | nil => exact ⟨.nil,trivial,rfl⟩
  | @cons ptr e es live dir other width tail ih =>
    let a := nodeAddr q.nodes ptr
    have word (j) (hj : j ∈ ([a,a+1,a+2,a+3,q.labels+e.other] : List ℕ)) : n j = m j :=
      same _ (List.mem_append_left _ hj)
    have next : n a = m a := word a (by simp)
    obtain ⟨ch',room',sums⟩ := ih room.2.2.2 fun j hj => same j (List.mem_append_right _ hj)
    have eEq : q.weights n e = q.weights m e := by
      simp only [Query.weights,word (q.labels+e.other) (by simp)]
    refine ⟨.cons live ((word _ (by simp [a])).trans dir) ((word _ (by simp [a])).trans other)
      ((word _ (by simp [a])).trans width) (next ▸ ch'),⟨room.1,room.2.1,room.2.2.1,next ▸ room'⟩,?_⟩
    have add (f : ℕ → ℕ) : q.sums f (e::es) =
        ((q.weights f e).1+(q.sums f es).1,(q.weights f e).2+(q.sums f es).2) := by
      simp [Query.sums]
    rw [add,add,eEq,sums]

/-- Matching words at the physical input addresses preserve the fit conditions and
both incident numerators, including those for a delivery bin. -/
theorem Frame.transport (p : Frame) (w c v i : ℕ) (m n : ℕ → ℕ) (es : List Incident)
    (room : p.room w c v i m es) (same : ∀ a ∈ p.probes c m es, n a = m a) :
    p.room w c v i n es ∧ p.incident c v i n es = p.incident c v i m es := by
  have head : n (p.heads+c) = m (p.heads+c) := same _ (by simp [probes])
  have demand : n (p.demands+c) = m (p.demands+c) := same _ (by simp [probes])
  rcases room with ⟨hz,cache,room⟩
  by_cases hi : i < p.Z^2
  · simp only [hi,ite_true] at room
    obtain ⟨fit,chain,safe,old,new⟩ := room
    obtain ⟨chain',safe',sums⟩ := chain_transport (p.query c v i) w m n _ es chain safe
      (fun a ha => same a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
    simp only [Frame.room, Frame.incident,hi,ite_true,head,sums]
    exact ⟨⟨hz,cache,fit,chain',safe',old,new⟩,trivial⟩
  · simp only [hi,ite_false] at room
    simp only [Frame.room, Frame.incident,hi,ite_false,demand]
    exact ⟨⟨hz,cache,room⟩,trivial⟩

/-- Disjoint input and cache addresses suffice for the scan hypotheses throughout a
pass. Only the preceding bins have been written at ordinal `i`. -/
theorem Frame.pass_room (p : Frame) (commit : Bool) (w c v i : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (room : p.room w c v i m es)
    (off : ∀ a ∈ p.probes c m es, ∀ j < i, a ≠ p.cacheAddr j) :
    let n := (p.bins c v m es).memory commit m i
    p.room w c v i n es ∧ p.incident c v i n es = p.incident c v i m es := by
  apply p.transport w c v i m _ es room
  intro a ha
  cases commit with
  | false => rfl
  | true => exact (p.bins c v m es).image_off m i a (off a ha)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedTrace

/-! # Bounded positive executions with the exact chronological private bits

A row's physical scatter contributes private choices only in its accepted
callbacks. Counting loops and address calculation contribute ordinary ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM Finset

/-- Bounded native return with the indicated flattened private choice stream
and positive event signs. -/
def TraceRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (c : Code)
    (s : Bank w) (m : Memory w) (bits : List Bool) (budget : ℕ) (post : Bank w → Memory w → Prop) : Prop :=
  ∃ es t mt, Runs pub macros c s m es t mt ∧ TraceOK es bits es.length ∧ traceCost es ≤ budget ∧ post t mt

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
variable {a b c : Code} {s : Bank w} {m : Memory w} {bs cs : List Bool} {l k : ℕ}
variable {P Q : Bank w → Memory w → Prop}

/-- Append two actual executions, retaining all their choice bits. -/
theorem TraceRun.seq (r : TraceRun pub macros a s m bs l P)
    (next : ∀ t mt, P t mt → TraceRun pub macros b t mt cs k Q) :
    TraceRun pub macros (.seq a b) s m (bs++cs) (l+k) Q := by
  obtain ⟨es,t,mt,ra,ta,ca,hp⟩ := r
  obtain ⟨fs,z,mz,rb,tb,cb,hq⟩ := next t mt hp
  exact ⟨_,z,mz,ra.seq rb,by simpa only [List.length_append] using ta.append tb,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ca cb),hq⟩

/-- Enlarge a tick budget and weaken the output condition. -/
theorem TraceRun.mono {v : ℕ} (r : TraceRun pub macros c s m bs k P) (h : k ≤ v)
    (post : ∀ t mt, P t mt → Q t mt) : TraceRun pub macros c s m bs v Q := by
  obtain ⟨es,t,mt,run,tr,cap,hp⟩ := r
  exact ⟨es,t,mt,run,tr,cap.trans h,post _ _ hp⟩

/-- An actual unsigned bounded execution contributes no private choices. -/
theorem traceRun_unsigned {post : NatState → Prop} (r : BoundedRun pub macros c s m k post)
    (h : c.unsigned = true) :
    TraceRun pub macros c s m [] k (fun t mt => post (.ofWords t mt)) := by
  obtain ⟨es,t,mt,run,cap,hp⟩ := r
  have fields := run.unsigned_events h
  refine ⟨es,t,mt,run,⟨rfl,?_,fun e he => (fields e he).2⟩,cap,hp⟩
  exact List.flatMap_eq_nil_iff.mpr fun e he => (fields e he).1

/-- A counted native loop concatenates exactly the per-iteration private words;
its physical time is the sum of the local bounds and the actual guard ticks. -/
theorem trace_counted (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (choices : ℕ → List Bool) (I : ℕ → Bank w → Memory w → Prop)
    (regs : ∀ i s m, I i s m → readings s x = i ∧ readings s y = N)
    (step : ∀ i < N, ∀ s m, I i s m → TraceRun pub macros body s m (choices i) (cost i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (start : I i s m) :
    TraceRun pub macros (.whileLt x y body) s m ((List.range' i (N-i)).flatMap choices)
      ((∑ j ∈ Ico i N, (cost j+1))+1) (I N) := by
  obtain ⟨hx,hy⟩ := regs i s m start
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases eqn : i = N
  · rw [eqn] at start ⊢
    refine ⟨_,s,m,Runs.whileDone (show ¬(s x).val < (s y).val by omega),?_,?_,start⟩
    · simp [TraceOK,tick]
    · simp [traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  · have lt : i < N := by omega
    obtain ⟨es,t,mt,r,tr,cap,hp⟩ := step i lt s m start
    obtain ⟨fs,z,mz,next,tr',cap',done⟩ := trace_counted x y body N cost choices I regs step
      (i+1) lt t mt hp
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r next,?_,?_,done⟩
    · rw [show N-i = (N-(i+1))+1 by omega, List.range'_succ]
      simpa only [List.flatMap_cons,List.length_cons,List.length_append] using (tr.append tr').cons_tick
    · change 1+traceCost (es++fs) ≤ _
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        sum_eq_sum_Ico_succ_bot lt]
      omega
termination_by N-i

/-- The guard at a chosen or skipped candidate adds one tick and no bit. -/
theorem TraceRun.branch {a b : Code} {x y : Reg}
    (h : TraceRun pub macros (if s x = s y then a else b) s m bs k P) :
    TraceRun pub macros (.ifEq x y a b) s m bs (1+k) P := by
  obtain ⟨es,t,mt,r,tr,cap,hp⟩ := h
  exact ⟨_,t,mt,Runs.ifEq r,tr.cons_tick,show 1+traceCost es ≤ _ from Nat.add_le_add_left cap _,hp⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedFiniteScan

/-! # Checking precisely the selected finite row indices

This form of the native row iterator takes predicates and address readouts
on the actual finite candidate set. Only the callback supplied for a selected
index may write memory; classification preserves the low loop registers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Finset

/-- Natural row invariants that survive candidate calculation in high scratch registers. -/
def stableLow (I : ℕ → NatState → Prop) : Prop :=
  ∀ k z y, I k z → (∀ j : Reg, j.val < 24 → y.reg j = z.reg j) → y.mem = z.mem → I k y

/-- The fixed local scan runs each selected callback and returns exactly when
all of its tests pass. The callback receives the concrete readout at its
finite index, with the loop state retained. -/
theorem finiteRow_run {w N : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (candidate body : Code) (prep : ℕ) (cost : Fin N → ℕ) (selected good : Fin N → Prop)
    [DecidablePred selected] (read : Fin N → NatState → Prop) (I : ℕ → NatState → Prop)
    (fit : N < 2^w) (stable : stableLow I)
    (regs : ∀ k z, I k z → z.reg 1 = 1 ∧ z.reg 18 = k ∧ z.reg 19 = N)
    (prepare : ∀ (t : Fin N) s m, I t.val (.ofWords s m) →
      BoundedRun pub macros candidate s m prep (fun z =>
        read t z ∧ z.reg 40 = (if selected t then 1 else 0) ∧
        (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧ z.mem = readings m))
    (det : candidate.deterministic = true)
    (visit : ∀ t, selected t → ∀ s m, I t.val (.ofWords s m) → read t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t, ¬ selected t → ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop candidate body) s m
      ((∑ t : Fin N, (prep+3 + if selected t then cost t else 1))+1)
      (∀ t, selected t → good t) (I N) := by
  let pick (k : ℕ) := if h : k < N then decide (selected ⟨k,h⟩) else false
  let v (k : ℕ) := if h : k < N then cost ⟨k,h⟩ else 0
  let pass (k : ℕ) := ∀ h : k < N, good ⟨k,h⟩
  let P (k : ℕ) (z : NatState) := I k z ∧ z.reg 40 = (pick k).toNat ∧ ∀ h : k < N, read ⟨k,h⟩ z
  have front k (hk : k < N) u mu (hi : I k (.ofWords u mu)) :
      TestRun pub macros candidate u mu prep True (P k) := by
    apply ((prepare ⟨k,hk⟩ u mu hi).mono le_rfl ?_).asTest det
    rintro z ⟨hr,hflag,hl,hm⟩
    refine ⟨stable k _ z hi hl hm, ?_, fun _ => hr⟩
    by_cases h : selected ⟨k,hk⟩ <;> simpa [pick, hk,h] using hflag
  have callback k (hk : k < N) (he : pick k = true) u mu (hp : P k (.ofWords u mu)) :
      TestRun pub macros body u mu (v k) (pass k) (nextAt I 18 k) := by
    have sel : selected ⟨k,hk⟩ := by simpa [pick,hk] using he
    simpa [v,hk,pass] using visit ⟨k,hk⟩ sel u mu hp.1 (hp.2.2 hk)
  have bypass k (hk : k < N) (he : pick k = false) z (hp : P k z) : nextAt I 18 k z := by
    have ns : ¬selected ⟨k,hk⟩ := by simpa [pick,hk] using he
    obtain ⟨unit,cursor,_⟩ := regs k z hp.1
    exact ⟨unit,cursor,skip ⟨k,hk⟩ ns z hp.1⟩
  have run := rowLoop_run candidate body N prep v pick pass I P fit (fun k z h => (regs k z h).2)
    front (fun k z h => ⟨(regs k z h.1).1,h.2.1⟩) callback bypass s m start
  apply run.mono ?_ ?_ (fun _ h => h)
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro t _
    simp [pick,v,t.isLt]
  · constructor
    · intro h t hs
      exact h t.val t.isLt (by simp [pick,t.isLt,hs]) t.isLt
    · intro h k hk hp _
      exact h ⟨k,hk⟩ (by simpa [pick,hk] using hp)

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryRoom

/-! # A polynomial word range suffices for every placement-directory operation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

/-- A common bound for public parameters, array indices and the stored cell offsets.
Only the second word of a descriptor is subsequently used in address arithmetic. -/
structure Sizes (d : Layout) (pb lb : ℕ) (pp lp : ℕ → ℕ × ℕ) (B : ℕ) : Prop where
  /-- All enumerated candidate indices. -/
  candidates : d.candidates ≤ B
  /-- Processor literal width. -/
  literal : d.literal ≤ B
  /-- Padded private-description width. -/
  description : d.description ≤ B
  /-- Width of an initial site block. -/
  block : d.block ≤ B
  /-- Number of sites. -/
  sites : d.sites ≤ B
  /-- Consecutive slot distance between processors. -/
  stride : d.stride ≤ B
  /-- Offset of the extra field after literal and exterior inputs. -/
  extraStart : d.literal+(d.teams-1)*d.link ≤ B
  /-- The two placement-table base addresses. -/
  bases : pb ≤ B ∧ lb ≤ B
  /-- The offsets actually fetched in the private and live placement arrays, including
  the unused terminal candidates. -/
  offsets : (∀ j ≤ B, (pp j).2 ≤ B) ∧ (∀ j ≤ B^2+(2*B^2+B), (lp j).2 ≤ B)

/-- A common polynomial in the public scalar bounds for all intermediate words. -/
def wordBound (B : ℕ) : ℕ := 32*(B+1)^4

private theorem poly_bound (B : ℕ) :
    2*B^2+B ≤ wordBound B ∧ (2*B^2+B)*B + 2*B ≤ wordBound B ∧
    B+(B^2+(2*B^2+B))*2+1 ≤ wordBound B ∧ 2*B^2+B+B ≤ wordBound B := by
  unfold wordBound
  repeat' apply And.intro
  all_goals nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]

private theorem geometry_bound {w B start len block step : ℕ} (hstart : start ≤ 2*B^2)
    (hlen : len ≤ B) (hb : 0 < block) (hblock : block ≤ B) (hstep : step ≤ B)
    (room : wordBound B < 2^w) :
    EndpointsFit w start len block step ∧
      B + max start ((start/block+step)*block) < 2^w ∧ start/block+step ≤ 2*B^2+B := by
  have hi := Nat.add_le_add ((Nat.div_le_self start block).trans hstart) hstep
  have hl := Nat.mul_le_mul hi hblock
  obtain ⟨hp,hq,_,_⟩ := poly_bound B
  refine ⟨⟨hb,hi.trans_lt (hp.trans_lt room),?_,?_⟩,?_,hi⟩ <;> omega

/-- The test used by the native traversal follows for every candidate from one
quartic address bound. There is no hypothesis about an execution or a trace. -/
theorem candidates_fit {d : Layout} {w B pb lb : ℕ} {pp lp : ℕ → ℕ × ℕ}
    (size : Sizes d pb lb pp lp B) (tailPos : 0 < d.literal/2) (blockPos : 0 < d.block)
    (room : wordBound B < 2^w) (i : ℕ) (hi : i < d.candidates) :
    if i < 2*d.entries then LayoutFitsPrivate d w pb pp i else LayoutFitsLive d w lb lp i := by
  have hI := hi.le.trans size.candidates
  obtain ⟨_,_,address,_⟩ := poly_bound B
  by_cases h : i < 2*d.entries
  · rw [ite_eq_left h]
    let j := i/2
    let start := j*d.description
    have hj : j ≤ B := (Nat.div_le_self ..).trans hI
    have hs : start ≤ 2*B^2 := by
      have := Nat.mul_le_mul hj size.description
      dsimp only [start]; rw [sq]; omega
    have ht : d.literal/2 ≤ B := (Nat.div_le_self ..).trans size.literal
    obtain ⟨ends,off,_⟩ := geometry_bound hs size.description tailPos ht ((Nat.mod_le i 2).trans hI) room
    have a : pb+j*2+1 < 2^w := by
      have hp := size.bases.1
      omega
    have hd := size.offsets.1 j hj
    have hl := size.literal
    exact ⟨ends,a,(Nat.add_le_add_right hl _).trans_lt off,(Nat.add_le_add_right hd _).trans_lt off⟩
  · rw [ite_eq_right h]
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let u := j/k
    let a := u/d.fields
    let t := a/d.processors
    let p := a%d.processors
    let f := u%d.fields
    let start := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
    let site := start/d.block+j%k
    let entry := t*d.sites+site
    have hj : j ≤ B := (Nat.sub_le ..).trans hI
    have hu : u ≤ B := (Nat.div_le_self ..).trans hj
    have ha : a ≤ B := (Nat.div_le_self ..).trans hu
    have ht : t ≤ B := (Nat.div_le_self ..).trans ha
    have hproc : p ≤ B := (Nat.mod_le ..).trans ha
    have hf : f ≤ B := (Nat.mod_le ..).trans hu
    have hstart : start ≤ 2*B^2 := by
      have hl := Nat.mul_le_mul hproc size.stride
      have hr := Nat.mul_le_mul hf size.extraStart
      dsimp only [start]; rw [sq]; omega
    obtain ⟨ends,off,hsite⟩ := geometry_bound hstart size.literal blockPos size.block ((Nat.mod_le ..).trans hj) room
    have he : entry ≤ B^2+(2*B^2+B) := by
      dsimp only [entry,site]
      rw [sq]
      simpa only [sq] using Nat.add_le_add (Nat.mul_le_mul ht size.sites) hsite
    have hd := size.offsets.2 entry he
    have hl := size.bases.2
    refine ⟨ends,by change lb+entry*2+1 < 2^w; omega,?_⟩
    exact (Nat.add_le_add hd (Nat.sub_le ..)).trans_lt off

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PrivatePlacementProof

/-! # Native execution and cost of the original-site placement pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

private def ready (l : Layout) (z : NatState) : Prop :=
  z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ z.reg 3 = l.raw ∧ z.reg 4 = l.entries ∧ z.reg 5 = l.desc ∧
    z.reg 6 = l.supplied ∧ z.reg 7 = l.scratch ∧ z.reg 9 = l.gap

private def state (l : Layout) (before : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop :=
  ready l z ∧ z.reg 10 = i ∧ l.Image before i z.mem

set_option maxHeartbeats 1200000 in
private theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (frame : (pub 0).val = l.frame) (h : l.Fields (readings m))
    (zero : ∀ c < l.cells, readings m (l.scratch+c) = 0) :
    BoundedRun pub macros setup s m setup.slots (state l (readings m) 0) := by
  have hp : readings pub 0 = l.frame := frame
  have read (d : Reg) (f : Word 8) (z : NatState) (small : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := fit.frame; omega)
  obtain ⟨⟨hraw,hn,hd⟩,⟨hinc,hc,hm⟩,hgap⟩ := h
  have hcap := fit.base
  dsimp only [Layout.scratch,Layout.supplied] at hcap
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,hp,addressOpFits,addressOp,hinc,hc,hm,
      read _ _ _ (by decide : (64 : Word 8).val ≤ 92),read _ _ _ (by decide : (66 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (69 : Word 8).val ≤ 92),read _ _ _ (by decide : (87 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (92 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (11 : Word 8).val ≤ 92),read _ _ _ (by decide : (7 : Word 8).val ≤ 92)]
    have := fit.control
    have := fit.frame
    have hw : w ≠ 0 := by rintro rfl; simp at this
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  have img : l.Image (readings m) 0 (readings m) := ⟨by simpa [prefixCounts] using zero,by simp,by simp⟩
  simpa (config := {decide := true}) [state,ready,setup,Code.block,Code.fixedEval,Code.evalNat,
    readFrame_fixedEval,NatState.ofWords,hp,addressOp,hraw,hn,hd,hinc,hc,hm,hgap,Layout.scratch,Layout.supplied] using img

set_option maxHeartbeats 1200000 in
private theorem run_step {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.entries)
    (s : Bank w) (m : Memory w) (hs : state l before i (.ofWords s m)) :
    BoundedRun pub macros step s m step.slots (state l before (i+1)) := by
  let z := NatState.ofWords s m
  change state l before i z at hs
  obtain ⟨hr,idx,img⟩ := hs
  obtain ⟨one,two,raw,entries,desc,supplied,scratch,gap⟩ := hr
  let c := l.owner before i
  let n := prefixCounts (l.owner before) l.desc i c
  have owner : z.mem (l.raw+2*i) = c := img.owner_eq fit hi
  have hc : c < l.cells := fit.owners i hi
  have total : z.mem (l.supplied+c) = before (l.supplied+c) := img.supplied_eq fit hi.le hc
  have seen : z.mem (l.scratch+c) = n := img.counters c hc
  obtain ⟨slotFit,nextFit⟩ := fit.values i hi
  change before (l.supplied+c)+l.gap+n < 2^w at slotFit
  change n+l.desc < 2^w at nextFit
  have rawFit := fit.raw
  have countsFit := fit.counts
  have totalFit : l.supplied+c < 2^w := by dsimp only [Layout.scratch] at countsFit; omega
  have safe : step.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,one,two,raw,desc,supplied,scratch,gap,idx,owner,total,seen]
    omega
  apply (step.runFixed pub macros s m safe).mono le_rfl
  rintro u rfl
  have stable (r : Reg) (h : r.val < 10) := step.fixedEval_protected (readings pub) z (by decide) r h
  refine ⟨?_,?_,?_⟩
  · exact ⟨(stable 1 (by decide)).trans one,(stable 2 (by decide)).trans two,
      (stable 3 (by decide)).trans raw,(stable 4 (by decide)).trans entries,
      (stable 5 (by decide)).trans desc,(stable 6 (by decide)).trans supplied,
      (stable 7 (by decide)).trans scratch,(stable 9 (by decide)).trans gap⟩
  · change (step.fixedEval (readings pub) z).reg 10 = i+1
    simp (config := {decide := true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,one,idx]
  · change l.Image before (i+1) (step.fixedEval (readings pub) z).mem
    simpa (config := {decide := true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      one,two,raw,desc,supplied,scratch,gap,idx,owner,total,seen] using img.step fit hi

/-- Starting at an arbitrary register bank with the geometry publisher's zero counters,
the actual pass writes the complete ordered private placement and returns within a
fixed setup charge plus fifteen ticks per original site and the exit guard. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (frame : (pub 0).val = l.frame) (fields : l.Fields (readings m))
    (zero : ∀ c < l.cells, readings m (l.scratch+c) = 0) :
    BoundedRun pub macros program s m (setup.slots + (l.entries*15+1))
      (fun z => l.Image (readings m) l.entries z.mem) := by
  apply (run_setup pub macros l s m fit frame fields zero).seq
  intro u mu init
  apply (run_counted_loop pub macros 10 4 step l.entries step.slots (state l (readings m))
    (fun _ _ h => ⟨h.2.1,h.1.2.2.2.1⟩) (fun _ hi b v h => run_step pub macros l _ fit hi b v h)
    0 (Nat.zero_le _) u mu init).mono
  · simp only [Nat.sub_zero]; exact le_rfl
  · exact fun _ h => h.2.2

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeCallState

/-! # External state after successful private cell calls

A private burst consumes choices and may reject or contribute a negative sign. On any
successful path it has the same effect on the external bank and memory as a no-op. This
lets the native subtotal and residue continuation see one fixed post-dispatch state for
all accepting choices made privately by the cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Erase the external event of a private call for the purpose of comparing post-states. -/
def Code.eraseCalls : Code → Code
  | .call .. => .nop
  | .seq a b => .seq a.eraseCalls b.eraseCalls
  | .ifEq x y a b => .ifEq x y a.eraseCalls b.eraseCalls
  | .ifLt x y a b => .ifLt x y a.eraseCalls b.eraseCalls
  | .choose a b => .choose a.eraseCalls b.eraseCalls
  | .whileLt x y a => .whileLt x y a.eraseCalls
  | c => c

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Erasing successful calls preserves the exact final registers and external words.
The erased program is only used to compare states of already returning native paths. -/
theorem Runs.eraseCalls {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt) :
    ∃ fs, Runs pub mac c.eraseCalls s m fs t mt := by
  induction r with
  | @atom c s m a t z bits hc ha hs =>
    have original := Runs.atom hc ha hs
    cases c <;> try exact ⟨_,original⟩
    case call =>
      obtain ⟨_,rfl,hm,_⟩ := CellDispatch.private_iff.mp original
      rw [hm]
      exact ⟨_,Runs.localStep m rfl rfl⟩
    all_goals simp [Code.isAtom] at hc
  | seq _ _ ih ih' =>
    obtain ⟨fs,a⟩ := ih
    obtain ⟨gs,b⟩ := ih'
    exact ⟨_,a.seq b⟩
  | ifEq _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.ifEq (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | ifLt _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.ifLt (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | choose bit _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.choose bit (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | whileDone h => exact ⟨_,.whileDone h⟩
  | whileStep g _ _ ih ih' =>
    obtain ⟨fs,a⟩ := ih
    obtain ⟨gs,b⟩ := ih'
    exact ⟨_,.whileStep g a b⟩

/-- All private directory outcomes on fixed input yield the same complete continuation
state, even when they have different tapes, runtimes and signs. -/
theorem CellDispatch.same_post {s m es t mt fs z mz} (r : Runs pub mac callOwnedCells s m es t mt)
    (r' : Runs pub mac callOwnedCells s m fs z mz) : t = z ∧ mt = mz := by
  obtain ⟨_,a⟩ := r.eraseCalls
  obtain ⟨_,b⟩ := r'.eraseCalls
  exact (a.unique_of_deterministic (by decide) b).2

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteCellCopies

/-! # Sharing one finite-field cell directory across a bottom bundle

The public box record visits every copy at a stride equal to the number of
original lanes. Only one private list of literal site tables is stored.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing CellSparse
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- The first bank region contains the independent original lanes for every copy. -/
noncomputable def width (copies : ℕ) : ℕ := copies * Fintype.card (Wire N)

/-- Subtotal bits follow the last copy, in bit and then scalar order. -/
noncomputable def claimAddress (copies w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) : ℕ :=
  width N copies + (finProdFinEquiv (i,v)).val

/-- One box directory and one public repeat instruction, independent of the
number of site visits. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) : Directory where
  boxes := [sites.map (factor N table)]
  records := [.box 0 0 copies (Fintype.card (Wire N))]
  reportedCounts := List.ofFn fun j : Fin (Fintype.card F) => List.ofFn (claimAddress N copies w j)

/-- The physical bank containing every copy and an arbitrary suffix. -/
noncomputable def bank {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (j : ℕ) : Bool :=
  if h : j < width N copies then
    let ix := finProdFinEquiv.symm (⟨j,h⟩ : Fin (copies*Fintype.card (Wire N)))
    FieldDirectory.bank N (a ix.1) (x ix.1) (fun _ => false) ix.2.val
  else extra (j - width N copies)

omit [Fintype F] in
private theorem bank_read {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (c : Fin copies) (lane : Fin (Fintype.card (Wire N))) :
    bank N a x extra (c.val * Fintype.card (Wire N) + lane.val) =
      FieldDirectory.bank N (a c) (x c) (fun _ => false) lane.val := by
  have he : c.val * Fintype.card (Wire N) + lane.val = (finProdFinEquiv (c,lane)).val := by simp [Nat.add_comm,Nat.mul_comm]
  rw [he]
  simp only [bank,width,(finProdFinEquiv (c,lane)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

omit [Fintype F] in
private theorem read_word {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (c : Fin copies) (lanes : List ℕ) (fit : ∀ j ∈ lanes, j < Fintype.card (Wire N)) :
    word (bank N a x extra) (lanes.map (c.val * Fintype.card (Wire N) + ·)) =
    word (FieldDirectory.bank N (a c) (x c) (fun _ => false)) lanes := by
  induction lanes with
  | nil => rfl
  | cons j js ih =>
    have h := bank_read N a x extra c ⟨j,fit j (by simp)⟩
    simp only [List.map_cons,word,h,ih (fun k hk => fit k (by simp [hk]))]

/-- A visit at its physical offset observes the original entry of that copy. -/
theorem observe_site {copies : ℕ} (table : N.Tables F) (s : N.Site) (a : Fin copies → N.Assignment)
    (x : Fin copies → Ports bits) (extra : ℕ → Bool) (c : Fin copies) :
    (factor N table s).observe (bank N a x extra) (c.val*Fintype.card (Wire N)) c.val =
      some (false,some (Fintype.equivFin F (N.read table (a c) (x c) s)).val) := by
  have fit : ∀ j ∈ addresses N s, j < Fintype.card (Wire N) := by
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact Fin.isLt _
  have eq := FieldDirectory.observe_factor N table s (a c) (x c) (fun _ => false) c.val
  simp only [factor,Factor.observe,Nat.zero_add] at eq ⊢
  rw [read_word N a x extra c _ fit]
  simpa only [show (fun z : ℕ => z) = id from rfl,List.map_id] using eq

/-- Ordered visits made by the repeat instruction. This is its expanded execution,
with one stored row directory for all its visits. -/
def visits {S : Type} (copies : ℕ) (sites : List S) : List (Fin copies × S) :=
  (List.finRange copies).flatMap fun c => sites.map (Prod.mk c)

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- Occurrences of the real sparse directory have the exact copy number and stride. -/
theorem occurrences (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    (directory N sites table copies w).occurrences = (visits copies sites).map
      fun cs => (⟨factor N table cs.2,cs.1.val * Fintype.card (Wire N),cs.1.val⟩ : Occurrence) := by
  simp only [Directory.occurrences,directory,visits,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.getD_cons_zero,Nat.zero_add,List.map_flatMap,List.map_map,Function.comp_def]
  rw [range_eq,List.flatMap_map]

/-- All actual scalars, in copy, site order. -/
def entries {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) : List F :=
  (visits copies sites).map fun cs => N.read table (a cs.1) (x cs.1) cs.2

/-- Literal positions of the entries visited by all copies of a box. -/
noncomputable def ids {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) : List ℕ :=
  (entries N sites table a x).map fun v => (Fintype.equivFin F v).val

/-- The sparse box observations are exactly the positions selected by all copies,
including repeats and zero scalar values. -/
theorem observations {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (extra : ℕ → Bool) :
    (directory N sites table copies w).observations (bank N a x extra) =
      some ((ids N sites table a x).map fun j => (false,some j)) := by
  rw [Directory.observations,occurrences,ids,entries,List.map_map,List.map_map]
  induction visits copies sites with
  | nil => rfl
  | cons cs rest ih =>
    simp only [List.map_cons,List.mapM_cons,observe_site,ih,Option.pure_def,Option.bind_eq_bind,Option.bind_some,Function.comp_apply]

omit [Fintype P] in
/-- The total number of reported factors is the number of copies times the number of sites. -/
theorem ids_length {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    (ids N sites table a x).length = copies * sites.length := by
  simp [ids,entries,visits,List.length_flatMap,Function.comp_def]

omit [Fintype P] [Fintype F] in
/-- Multiplying the observed scalar entries recovers all independent copies' site products. -/
theorem entries_prod [CommMonoid F] {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    (entries N sites table a x).prod = ∏ c : Fin copies, (sites.map (N.read table (a c) (x c))).prod := by
  simp only [entries,visits,List.map_flatMap,List.map_map,Function.comp_def]
  rw [List.flatMap_def,List.prod_flatten,← List.ofFn_id,List.map_ofFn,List.map_ofFn,List.prod_ofFn]
  rfl

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedAddress

/-! # Executable site-local incidence address columns

Run the cell address circuit with the public site row as its own cell and with
zero staging widths. This reuses the actual endpoint pointers and width
registers and assigns only two additional constant gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open CellAddressCircuit CellAddressPhysical CellAddressViews
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (zero_value)
open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private noncomputable def literals : Frame σ (σ ⊕ Bool) :=
  ((Frame.initial id).step fun b : Bool => .const b).withInput

/-- Reuse the true physical width and pointer fields, setting each virtual cell to its public site. -/
noncomputable def fields : Fields s m n s d d w (σ ⊕ Bool) where
  sites := F.sites
  cells := F.sites
  owner r j := .inr ((numberWords d).symm (F.sites r) j)
  ptr e j := .inl (F.ptr e j)
  edgeWidth e j := .inl (F.edgeWidth e j)
  auxWidth _ _ := .inr false
  portWidth p j := .inl (F.portWidth p j)

/-- Fixed circuit returning both wire ends, all ports and incoming totals in site-local coordinates. -/
noncomputable def frame : Frame σ (View s m n s × Fin w) :=
  (CellAddressViews.frame (fields F)).subst literals

/-- Two shared constant wires suffice in addition to the one-site-per-cell address pass. -/
theorem frame_size : (frame F).size ≤ 2 + gateBound s m n s d d w + labelBound s m n d d +
    Fintype.card (View s m n s)*w*(60*d+16) := by
  have hl := Frame.step_size_le (Frame.initial (id : σ → σ)) (fun b : Bool => .const b) 1 (fun _ => le_rfl)
  simp only [Frame.initial_size,Fintype.card_bool,zero_add,mul_one] at hl
  have hs := CellAddressViews.frame_size (fields F)
  simp only [frame,Frame.subst_size,literals,Frame.withInput_size]
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ v, incoming N v < 2^w)

private theorem eval_literals (x : σ → Bool) (i : σ ⊕ Bool) :
    literals.eval x i = i.elim x id := by
  rcases i with a | b <;> simp [literals,StatementCircuit.Expr.eval]

include h in
omit [Fintype P] in
private theorem represents :
    Represents N siteID (fun _ => 0) siteID edgeID portID (fields F) (literals.eval x) := by
  constructor
  · intro v
    simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using value_encode (F.sites (siteID v))
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.src e
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.dst e
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.attach p
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edge e
  · intro v; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.port p
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edgeHole i hi
  · intro i _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.portHole i hi

include fit in
private theorem capacity (c : Fin s) :
    guessedSize N siteID c + siteSize N siteID c (fun _ => 0) + suppliedSize N siteID c < 2^w := by
  simp only [siteSize,Finset.sum_const_zero,Nat.add_zero]
  by_cases hc : c ∈ Set.range siteID
  · rcases hc with ⟨v,rfl⟩
    rw [guessed_relabel,supplied_relabel]
    exact fit v
  · have hsite (v : N.Site) : siteID v ≠ c := fun h => hc ⟨v,h⟩
    let : IsEmpty (N.InsideEdge siteID c) := ⟨fun e => hsite _ e.property.1⟩
    let : IsEmpty (Supplied N siteID c) := ⟨fun u => by
      rcases u with e | p
      · exact e.property.elim (hsite _) (hsite _)
      · exact hsite _ p.property⟩
    simp [guessedSize,suppliedSize]

include h fit

/-- A source column reads the actual beginning of its incident word in the site's own slab. -/
theorem source_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) =
    wireStart N edgeID portID (N.src e) ⟨e,.inl rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) e).trans
    (wire_relabel N siteID edgeID portID _ _)

/-- A destination column uses the same slot as the source on a self-loop. -/
theorem dest_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) =
    wireStart N edgeID portID (N.dst e) ⟨e,.inr rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) e).trans
    (wire_relabel N siteID edgeID portID _ _)

/-- Each exterior port has the stable start in its site's one-copy incidence array. -/
theorem port_value (p : P) :
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
    portStart N edgeID portID (N.attach p) ⟨p,rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.port_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) p).trans
    (port_relabel N siteID edgeID portID _ _)

/-- Region two is the exact incident storage for a real site, including its attached ports. -/
theorem incoming_value (v : N.Site) :
    value (fun j => (frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) (siteID v) 2
  simpa [frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end
