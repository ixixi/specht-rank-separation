module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0341
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0421
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0416B
public import OAI.Computability.BorderVNP.PlaneProof.S0422B
public import OAI.Computability.BorderVNP.PlaneProof.S0423
public import OAI.Computability.BorderVNP.PlaneProof.S0413
public import OAI.Computability.BorderVNP.PlaneProof.S0139

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSewnStage

/-! # Recomputing the site extent after sewing and grouping the external ports

The previous terminal site's complete extent becomes the new private prefix.
The grouped layout supplies the new incident cable and port area. The gates
below share the previous assignment and scan the updated sparse endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 900000

variable {s m n C d k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C d k w σ) (source : Frame τ σ)

private noncomputable abbrev oldExtent := Frame.initial fun z : Fin s × Fin w => F.auxWidth z.1 z.2

/-- The stored old extent and the live singleton incidence sum of the newly
sewn network feed a binary adder at each sparse site row. -/
noncomputable def sewnExtent : Frame τ (Fin s × Fin w) :=
  (exists_extent F (oldExtent F)).choose.subst source

/-- One pass through the source plus the actual sparse scan and the word additions. -/
theorem sewnExtent_size : (sewnExtent F source).size ≤
    source.size+(Views.frame F).size+1+s*3*(100*(w+1)^2) := by
  let ext := (exists_extent F (oldExtent F)).choose
  have bound : ext.size ≤ (oldExtent F).size+(Views.frame F).size+1+s*3*(100*(w+1)^2) :=
    (exists_extent F (oldExtent F)).choose_spec.1
  have small : ext.size ≤ (Views.frame F).size+1+s*3*(100*(w+1)^2) :=
    bound.trans_eq (by rw [show (oldExtent F).size=0 from rfl,Nat.zero_add])
  exact (Frame.subst_size ext source).le.trans ((Nat.add_le_add_left small source.size).trans_eq (by ac_rfl))

/-- At the processor's common word width this extra pass is sparse-linear
with a cubic word-arithmetic overhead. -/
theorem sewnExtent_cubic (F : Fields s m n C w k w σ) {R W : ℕ} (rows : 1+count s m n s ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (sewnExtent F source).size ≤ source.size+4000*R*(W+1)^3 := by
  have size := sewnExtent_size F source
  have view := Views.frame_size F
  have cost := Prep.charge_cubic rows width depth
  unfold Prep.charge at cost
  omega

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (cell : N.Site → Fin C) (state : N.Site → Site)
variable (runs : N.Site → List SewnField.Interval) (x : τ → Bool)

/-- The original saved word at each site and the true post-sewing pointers
suffice for the extent of the adapted site program. Vacant rows stay zero. -/
theorem sewnExtent_covers (rep : Represents N cell (fun v => (state v).size) siteID edgeID portID F (source.eval x))
    (room : ∀ v, (state v).size + incoming N v < 2^w) :
    Covers siteID (fun v => (SewnField.stage (state v) (incoming N v) (runs v)).size) (sewnExtent F source) x := by
  let adapt := fun v => SewnField.stage (state v) (incoming N v) (runs v)
  have previous : Covers siteID (fun v => (adapt v).work) (oldExtent F) (source.eval x) := by
    constructor
    · intro v
      simpa only [oldExtent,Frame.initial_eval,Function.comp_def,SewnField.stage,adapt] using rep.stage v
    · intro i hi
      simpa only [oldExtent,Frame.initial_eval,Function.comp_def] using rep.stageHole i hi
  have read := extent_covers N F siteID edgeID portID (oldExtent F) (Views.EndpointData.of_rep N F siteID edgeID portID rep)
    adapt (fun _ => rfl) previous room (exists_extent F (oldExtent F)).choose ((exists_extent F (oldExtent F)).choose_spec.2 _)
  constructor
  · intro v; simpa only [sewnExtent,Frame.subst_eval] using read.live v
  · intro i hi; simpa only [sewnExtent,Frame.subst_eval] using read.hole i hi

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryFeeds

/-! # Joining the genuine public tapes and terminal geometric field programs once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork Crossing LiveWords CellSparse Packet
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- The common public source buffer before the site-owner lookup and three stable sorts. -/
abbrev Bundle (R B U V E : Type) (a d t k w : ℕ) :=
  Pins R B d ⊕ (Pins U V t ⊕ ((Fin a × Column k w) ⊕ ((E × Fin w) ⊕ Bool)))

/-- Direct physical pin selection for the joined upstream buffers. -/
def access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w where
  history := Sum.inl
  binding z := .inr (.inl z)
  table s col := .inr (.inr (.inl (s,col)))
  field e := .inr (.inr (.inr (.inl e)))
  valid := .inr (.inr (.inr (.inr true)))
  zero := .inr (.inr (.inr (.inr false)))

/-- Actual producers, all on the same terminal branch. Their finite row and
field layouts remain fixed before this branch is evaluated. -/
structure Feeds (σ R B U V E : Type) [Fintype σ] [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E]
    (a d t k w : ℕ) where
  /-- The chronological site-program producer after public sewing. -/
  history : Frame σ (Pins R B d)
  /-- The absolute terminal wire and port binding producer. -/
  binding : Frame σ (Pins U V t)
  /-- The public cell and two relocation prefixes for each site. -/
  table : Frame σ (Fin a × Column k w)
  /-- The upstream report, pointer, and private-size field producer. -/
  field : Frame σ (E × Fin w)
  /-- The upstream validity bit, shared with the final geometry output. -/
  valid : σ

variable (F : Feeds σ R B U V E a d t k w)

private def flag (good : σ) (b : Bool) : Expr σ := if b then .input good else .const false

/-- Evaluate all the actual producers, retaining one shared constant false for
leading zeroes and unused operands. This is composed outside the two source consumers. -/
noncomputable def Feeds.frame : Frame σ (Bundle R B U V E a d t k w) :=
  parallelFrame F.history (parallelFrame F.binding (parallelFrame F.table (parallelFrame F.field
    ((Frame.initial (id : σ → σ)).step (flag F.valid)))))

theorem Feeds.frame_size : F.frame.size ≤ F.history.size+F.binding.size+F.table.size+F.field.size+2 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (flag F.valid) 1
    (fun b => by cases b <;> simp [flag,StatementCircuit.Expr.size])
  simp only [Frame.initial_size,Fintype.card_bool,mul_one,zero_add] at h
  simp only [Feeds.frame,parallelFrame_size]
  omega

local notation3 "A₀" => (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)

theorem Feeds.history_read (x : σ → Bool) : F.frame.eval x ∘ (A₀).history = F.history.eval x := by
  funext j; simp [Feeds.frame,access]

theorem Feeds.binding_read (x : σ → Bool) : F.frame.eval x ∘ (A₀).binding = F.binding.eval x := by
  funext j; simp [Feeds.frame,access]

theorem Feeds.table_read (x : σ → Bool) (s : Fin a) (col : Column k w) :
    F.frame.eval x ((A₀).table s col) = F.table.eval x (s,col) := by simp [Feeds.frame,access]

theorem Feeds.field_read (x : σ → Bool) (e : E × Fin w) : F.frame.eval x ((A₀).field e) = F.field.eval x e := by
  simp [Feeds.frame,access]

theorem Feeds.valid_read (x : σ → Bool) : F.frame.eval x (A₀).valid = x F.valid := by
  simp [Feeds.frame,access,flag,StatementCircuit.Expr.eval]

theorem Feeds.zero_read (x : σ → Bool) : F.frame.eval x (A₀).zero = false := by
  simp [Feeds.frame,access,flag,StatementCircuit.Expr.eval]

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)
local notation3 "T₀" => template S L boxes sh lh priv rep
variable (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

/-- The complete terminal packet output circuit. The two source consumers use
the same retained history, binding, field and cell-prefix buffers. -/
noncomputable def Feeds.ordered : Frame σ (GeometryFrameEncoding.Outputs
    (Total (T₀).publicDepth (T₀).chunkDepth) w) := by
  let up := source (cap := cap) S L A₀ hd ht room croom hs hl
  let keys := anchors S L A₀ hd ht room
  let outer := Template.orderedFrame (template S L boxes sh lh priv rep) up keys base pointer pad dest H
  exact Frame.subst outer F.frame

/-- Numerical cost from actual generating frames and true native lookup/roster
dimensions. The common earlier terminal frame may be substituted once after
joining this output to the cable and routing output columns. -/
theorem Feeds.ordered_size (W : ℕ) (wk : k≤W) (ww : w≤W) (wq : q≤W)
    (wp : (T₀).publicDepth≤W) (wd : (T₀).chunkDepth≤W) (wb : (T₀).recordDepth≤W)
    (wh : Nat.clog 2 ((roster a S L).length+(C+1))≤W) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).size ≤
      F.history.size+F.binding.size+F.table.size+F.field.size+2+
        siteCost a (roster a S L).length q k w + (roster a S L).length*q*8 +
        16000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have baseCost := frame_size_le_source S L boxes sh lh priv rep
    (source S L A₀ hd ht room croom hs hl) (anchors S L A₀ hd ht room) base pointer pad dest H W wk ww wq wp wd wb wh
  have us := source_size (cap := cap) S L A₀ hd ht room croom hs hl
  have ak := anchors_size S L A₀ hd ht room
  have pre := F.frame_size
  simp only [Feeds.ordered,Frame.subst_size]
  omega

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnPhysicalOperandCost

/-! # The gate and slot charge of both physical exterior operand passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0335 (tile_room)
local notation "room" => tile_room G hV
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)

variable {σ : Type} [Fintype σ] {s C k w : ℕ} (F : Fields s old (groups*V) C w k w σ)
    (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
local notation "B" => FieldExport.fields F params name
local notation "tileRows" => Fragment.Tile.slot count old hg small room

/-- Both the retained cable ends and all six candidate tile fragments fit in the single
post-sew physical row-count budget, including zero-width and unused slots. -/
theorem physicalOperands_slots {s old teams tiles n A : ℕ}
    (after : 1 + CellAddressCircuit.count s (old+4*teams*tiles) n s ≤ A) :
    2*old+6*teams*tiles ≤ A := by
  unfold CellAddressCircuit.count at after
  rw [Nat.mul_assoc 4] at after
  rw [Nat.mul_assoc 6]
  omega

/-- The entire raw source of the exterior emitter has linear row cost and a cubic word
factor, including all four true endpoint scans and all positive or padded row tests. -/
theorem physicalOperands_cubic {A W : ℕ}
    (before : 1+CellAddressCircuit.count s old (groups*V) s ≤ A)
    (after : 1+CellAddressCircuit.count s (old+4*(R+1)*V) ((R+1)*V) s ≤ A)
    (width : w ≤ W) (depth : Nat.clog 2 A ≤ W) :
    (physicalOperands G hV count hg small F name present).size ≤ 13300*A*(W+1)^3 := by
  have oldCost := WireFragments.frame_cubic F B Sum.inl present (WireFragments.retainedRow old (params).slots)
    before after width depth
  have newCost := Fragment.Tile.physicalFrame_cubic F B Sum.inl id le_rfl (.inr false) tileRows before after
    (Fragment.Tile.physical_slot_capacity after) width width depth
  rw [physicalOperands,Fragment.joinFrame_size]
  exact (Nat.add_le_add oldCost newCost).trans_eq (by ring)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOpaqueTerminal

/-! # Reading original description addresses from the shared terminal table

The retained raw site-owner pins identify the receiving cell. The marker pins in
the shared terminal address view supply the actual cell sizes. Neither field
requires a RAM read of the completed private placement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited CellAddressCircuit CellAddresses CellSparse.Packet
open ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {J a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

private def wire (entry : Fin J → Fin a) : Input J C k w → σ ⊕ TerminalTable.Outputs a m n C k w
  | .inl (i,j) => .inl (F.owner (entry i) j)
  | .inr (c,b,j) => .inr (.inl (.inr (.inr (if b then 2 else 1,c)),j))

/-- Pointer producer on the joint input and terminal geometry pins. A caller can
attach it to a shared terminal frame while retaining that frame's other outputs. -/
noncomputable def fromBank (entry : Fin J → Fin a) (arena stride gap desc : ℕ) :
    Frame (σ ⊕ TerminalTable.Outputs a m n C k w) (Fin J × Fin w) :=
  (frame F.cells (fun c => arena+stride*c.val+gap) desc).subst (Frame.initial (wire F entry))

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m)
variable (portID : P ↪ Fin n) {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include physical fit in
/-- Each genuine original key returns its absolute supplied-bank address at the
real retained terminal host, in the native private-placement row order. -/
theorem fromBank_live (boxes : Fin a → List (Source.Box Orig)) (entry : Fin J → Fin a) (host : Fin J → N.Site)
    (sites : ∀ i, entry i=siteID (host i)) (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)
    (arena stride gap desc : ℕ) (hd : desc < 2^w)
    (room : ∀ c : Fin C, (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w)
    (i : Fin J)
    (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w) :
    value (fun j => (fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (i,j)) =
      arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
        PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  let y := (Frame.initial (wire F entry)).eval ((TerminalTable.bank F boxes).withInput.eval x)
  have actual (j : Fin J) : value (fun b => y (.inl (j,b))) = (F.cells (cell (host j))).val := by
    simpa only [y,Frame.initial_eval,wire,Frame.withInput_eval_inl,sites,Function.comp_def] using physical.owner (host j)
  have width (c : Fin C) : extent y c = suppliedSize N cell c := by
    have supply := (SuppliedOffsets.size_value F x c).symm.trans
      (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F physical fit c)
    simpa only [extent,y,Frame.initial_eval,wire,Bool.true_eq,ite_true,Bool.false_eq_true,ite_false,
      Frame.withInput_eval_inr,TerminalTable.bank,parallelFrame_eval_inl] using supply
  let base := fun c : Fin C => arena+stride*c.val+gap
  have within : base (cell (host i))+extent y (cell (host i))+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w := by rw [width]; dsimp [base]; omega
  have out := value_at F.cells base desc y (cell ∘ host) old owners actual hd room i within
  simp only [Function.comp_apply,base,width] at out
  rw [show arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap =
    arena+stride*(cell (host i)).val+gap+suppliedSize N cell (cell (host i)) by omega]
  simpa only [fromBank,Frame.subst_eval,y] using out

/-- Attaching the terminal pin selection costs no gates beyond the pointer frame. -/
theorem fromBank_cubic (entry : Fin J → Fin a) (arena stride gap desc R W : ℕ) (rows : C+J+1 ≤ R)
    (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (fromBank F entry arena stride gap desc).size ≤ 2500*R*(W+1)^3 := by
  simpa only [fromBank,Frame.subst_size,Frame.initial_size,zero_add] using
    frame_cubic (J:=J) (w:=w) F.cells (fun c => arena+stride*c.val+gap) desc R W rows widths

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepReports

/-! # The finite report tape of a native owned-cell traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM

variable {w : ℕ} {l : ReportLayout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Chronological gadget count digits and expanded use flags on the actual owned cells. -/
abbrev ReportTape (cs : List (ReportCell l)) := Fin (reportBits cs).length → Bool

/-- Decode only the finite stream consumed by the stage into the physically ordered cells. -/
def cellsOfTape (cs : List (ReportCell l)) (tape : ReportTape cs) :=
  tapeCells (fun i => if h : i < (reportBits cs).length then tape ⟨i,h⟩ else false) 0 cs

@[simp] theorem cellsOfTape_bits (cs : List (ReportCell l)) (tape : ReportTape cs) :
    reportBits (cellsOfTape cs tape)=List.ofFn tape := by
  rw [cellsOfTape,tapeCells_bits]
  simp [reportSlice]

/-- Physical conditions at the entry of the compiled stage. The recursive input
condition concerns only actual addresses, stored literals and numerical room. -/
structure PreparedReportInput (pub : Arg → Word w) (m : Memory w) (cs : List (ReportCell l))
    (q : ReportCursor) (description : ℕ) : Prop where
  framePointer : (pub 0).val=l.frame
  first : q.prior=0
  seeded : l.seed q cs.length (readings m)
  frameRoom : l.frame+95<2^w
  controlRoom : l.control+27<2^w
  headerRoom : l.headers+6*cs.length<2^w
  rawRoom : l.fieldWidth+l.bodyCap<2^w
  inputs : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 cs) q l.headers (readings m)

variable {m : Memory w} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)

/-- Given a tape, the report stage has a native return whose post-memory contains
the exact guess words, sidecar bindings, physical operand arrays and their count. -/
theorem exists_reportReturn (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (tape : ReportTape cs) :
    ∃ x : Returns prepareCellReports pub mac s m, let rows := cellsOfTape cs tape
      TraceOK x.val.1 (List.ofFn tape) x.val.1.length ∧
      traceCost x.val.1 ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings x.val.2.2=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length := by
  obtain ⟨es,t,mt,r,tr,cost,image⟩ := prepareCellReports_runs pub mac s m l (cellsOfTape cs tape) q description
    seed.framePointer seed.first (by simpa [cellsOfTape] using seed.seeded) seed.frameRoom seed.controlRoom
    (by simpa [cellsOfTape] using seed.headerRoom) seed.rawRoom (seed.inputs _)
  exact ⟨⟨(es,t,mt),r⟩,by simpa only [cellsOfTape_bits] using tr,cost,image⟩

/-- The equivalence includes every native return, with its own chronological event
sequence, final register bank and shared memory. It works for an empty owner too. -/
noncomputable def reportReturnEquiv (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) : ReportTape cs ≃ Returns prepareCellReports pub mac s m := by
  apply Equiv.ofBijective (fun tape => (exists_reportReturn seed mac s tape).choose)
  constructor
  · intro a b same
    have ha := (exists_reportReturn seed mac s a).choose_spec.1.2.1
    have hb := (exists_reportReturn seed mac s b).choose_spec.1.2.1
    dsimp only at same
    rw [same] at ha
    exact List.ofFn_injective (ha.symm.trans hb)
  · intro x
    obtain ⟨a,tr,_,_⟩ := prepareCellReports_cover pub mac s m l cs q description
      seed.framePointer seed.first seed.seeded seed.frameRoom seed.controlRoom seed.headerRoom seed.rawRoom
      seed.inputs x.property
    let tape : ReportTape cs := fun i => a i.val
    have bits : reportBits (tapeCells a 0 cs)=List.ofFn tape := by simp [tape,tapeCells_bits,reportSlice]
    let y := (exists_reportReturn seed mac s tape).choose
    have same := prepareCellReports_unique y.property x.property
      ((exists_reportReturn seed mac s tape).choose_spec.1.2.1.trans (tr.2.1.trans bits).symm)
    exact ⟨tape,Subtype.ext (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))⟩

/-- Exact choice stream, charged native work and post-memory of the forward bijection. -/
theorem reportReturnEquiv_spec (tape : ReportTape cs) :
    let x := reportReturnEquiv seed mac s tape
    let rows := cellsOfTape cs tape
    TraceOK x.val.1 (List.ofFn tape) x.val.1.length ∧
      traceCost x.val.1 ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings x.val.2.2=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length :=
  (exists_reportReturn seed mac s tape).choose_spec

/-- Every finite report path has positive weight, with sparse work charged to its
owned cells, original site metadata, and actual expanded weighted occurrences. -/
theorem reportReturnEquiv_weight_cost (tape : ReportTape cs) :
    let x := reportReturnEquiv seed mac s tape
    let rows := cellsOfTape cs tape
    TeamContraction.pathWeight x.val.1 = 1 ∧
      traceCost x.val.1 ≤ 54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*rows.length+
        129*teamOriginal rows*(l.fieldWidth+1)+131*teamWeighted rows := by
  obtain ⟨tr,cost,_⟩ := reportReturnEquiv_spec seed mac s tape
  refine ⟨?_,cost.trans (prepare_sparse_charge ..)⟩
  apply List.prod_eq_one
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  simp [(tr.2.2 e he),TeamRAM.Sign.value]

/-- Recover the unique finite tape directly from the chronological choices of
any native return, including one obtained by cutting a longer evaluator trace. -/
theorem reportReturnEquiv_recover (x : Returns prepareCellReports pub mac s m) :
    x.val.1.flatMap TeamRAM.Event.choices=List.ofFn ((reportReturnEquiv seed mac s).symm x) := by
  have result := (reportReturnEquiv_spec seed mac s ((reportReturnEquiv seed mac s).symm x)).1.2.1
  simpa only [Equiv.apply_symm_apply] using result

/-- Finiteness of actual report paths follows from their prescribed finite choice count. -/
noncomputable abbrev reportReturnsFintype (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) : Fintype (Returns prepareCellReports pub mac s m) :=
  Fintype.ofEquiv _ (reportReturnEquiv seed mac s)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
