module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0243
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0210
public import OAI.Computability.BorderVNP.PlaneProof.S0250
public import OAI.Computability.BorderVNP.PlaneProof.S0316

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenCensus

/-! # The physical width of the private description prefix in each receiving cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open Directory Directory.PrivateBank
open scoped Classical

variable {D s m n C e k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {σ : Type*} [Fintype σ]
variable (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (F : Fields s m n C e k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (original : Fin J → N.Site) (live : Fin A → P) (frame origin desc gap : ℕ)
variable {mem : ℕ → ℕ} (image : Image F (siteID ∘ original) (portID ∘ live) x origin mem)
local notation "l" => privateLayout frame origin m C J desc gap

/-- The original supplied inputs, the one reserved gap and exactly the
descriptions assigned to this cell occupy the complete compact receiving slab. -/
theorem cell_bank_size (c : Fin C) :
    let slots := fun v : SuppliedWord N cell => v.1
    let getCell := Sum.elim (Sum.elim slots id) (cell ∘ original)
    let widths := Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) (fun _ : Fin J => desc)
    DataSlabs.size getCell widths c =
      suppliedSize N cell c+gap+DataSlabs.size (cell ∘ original) (fun _ => desc) c := by
  intro slots getCell widths
  change (∑ i, if getCell i=c then widths i else 0)=_
  rw [Fintype.sum_sum_type]
  change DataSlabs.size (Sum.elim slots id) (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) c + _=_
  rw [reservedSize,dataSlabs_size]
  rfl

include net codes fit image

/-- The RAM census of every final cell equals the semantic supplied widths
and the original descriptions whose retained hosts lie in this cell. -/
theorem Image.private_census (c : Fin C) :
    mem ((l).supplied+c.val)+gap+PrivatePlacement.prefixCounts ((l).owner mem) desc J c.val =
      suppliedSize N cell c+gap+DataSlabs.size (cell ∘ original) (fun _ => desc) c := by
  have facts := image.placed N cell aux siteID edgeID portID F net codes fit original live origin mem
  have owners (i : Fin J) : (l).owner mem i.val = (cell (original i)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val]
      using congrArg Prod.fst (facts.1 i)
  have supplied : mem ((l).supplied+c.val)=suppliedSize N cell c := by
    simpa only [privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using facts.2.1 c
  rw [supplied]
  apply congrArg (suppliedSize N cell c + gap + ·)
  have loc (i : Fin J) : (cell ∘ original) i=c ↔ (l).owner mem i.val=c.val :=
    Fin.ext_iff.trans (by simp only [owners,Function.comp_apply])
  simp only [DataSlabs.size,loc,PrivatePlacement.prefixCounts]
  exact (Fin.sum_univ_eq_sum_range (fun i => if (l).owner mem i=c.val then desc else 0) J).symm

/-- Actual cell-wise capacity proves all native prefix pointers fit. This only
charges descriptions belonging to the currently addressed cell. -/
theorem Image.privateFit_of_census {stride : ℕ} (fr : frame+92 < 2^w)
    (ctl : mem (frame+92)+8 < 2^w) (arr : (bases origin m C J).livePairs < 2^w)
    (strideFit : stride < 2^w) (room : ∀ c, suppliedSize N cell c+gap+
      DataSlabs.size (cell ∘ original) (fun _ => desc) c ≤ stride) : (l).Fits w mem := by
  have facts := image.placed N cell aux siteID edgeID portID F net codes fit original live origin mem
  have owners (i : Fin J) : (l).owner mem i.val = (cell (original i)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val]
      using congrArg Prod.fst (facts.1 i)
  constructor
  case frame => exact fr
  case control => exact ctl
  case owners => intro i hi; exact (owners ⟨i,hi⟩).trans_lt (cell (original ⟨i,hi⟩)).isLt
  case values =>
    intro i hi
    let c := cell (original ⟨i,hi⟩)
    have key : (l).owner mem i=c.val := owners ⟨i,hi⟩
    have full := (image.private_census N cell aux siteID edgeID portID F net codes fit original live
      frame origin desc gap c).trans_le (room c)
    have mono : PrivatePlacement.prefixCounts ((l).owner mem) desc (i+1) c.val ≤
        PrivatePlacement.prefixCounts ((l).owner mem) desc J c.val :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hi)
    simp only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_true] at mono
    change mem ((l).supplied+(l).owner mem i)+gap+PrivatePlacement.prefixCounts ((l).owner mem) desc i ((l).owner mem i) < _ ∧
      PrivatePlacement.prefixCounts ((l).owner mem) desc i ((l).owner mem i)+desc < _
    rw [key]
    unfold PrivatePlacement.prefixCounts at full ⊢
    omega
  all_goals dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at arr ⊢
  all_goals omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanOwner

/-! # Ownership of the finite-field terms on the true public mean-label placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Diagonal
open scoped Classical

variable {D m d sites : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) (cell : N.Site → Cell)
  (recv : A → Cell) (width : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (distinct : cs.Nodup) (cover : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv width W M (d^(cube.pred+1)))
  {T : N.Tables F} (directory : FieldSiteDirectory N T) (siteID : N.Site ↪ Fin sites)

local notation "blocks" => blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
local notation "label" => meanPackedLabel N cell recv width cs cube.pred d hd
local notation "plan" => meanPlan N cell recv width ord cs distinct cover cube hd budget

/-- The site's real tape enumeration and the native incoming data rows form
the public field frame of the very same mean-labelled cube placement. -/
noncomputable def meanFrame : FieldRawLayout plan directory where
  sites := sites
  siteID := siteID
  Operand := A
  finiteOperand := inferInstance
  recv := recv
  dataWidth := width

/-- The actual selected cube's owner in a field term equals the deterministic
group allocator computed from the selector and its own compact data rows. -/
theorem meanFrame_owners (R : ℕ) (select : Packet cube.pred d blocks → Selector cube.pred cube.copies cube.h) :
    (meanFrame N cell recv width ord cs distinct cover cube hd budget directory siteID).owners R select =
      greedyOwner R cube.b cube.width label recv width select := rfl

/-- The words in the native owner bank name the teams used by the public
finite-field path sum, even when the physical cell numbers are permuted. -/
theorem meanFrame_owner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (cells : Cell ≃ Fin l.cells) (hg : 0 < l.groups)
    (initial : PackedLabelBudget N cell recv width W M (l.groups^(cube.pred+1)))
    (schedule : GroupWeights.ScheduleResult l teams orig mem)
    (select : Packet cube.pred l.groups (blocksFor W (cube.h*cube.b) (l.groups^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h)
    {decl : LengthDeclaration cube.pred l.groups} (pass : passesLengths cube.b cube.width select decl)
    (physical : GroupWeights.PhysicalImage l orig (blocksFor W (cube.h*cube.b) (l.groups^(cube.pred+1)))
      cube.b cube.copies cube.h decl (meanPackedLabel N cell recv width cs cube.pred l.groups hg ∘ cells.symm)
      (cells ∘ recv) width) (g : Fin l.groups) :
    mem (teams.owners+g.val) = ((meanFrame N cell recv width ord cs distinct cover cube hg initial directory siteID).owners teams.r select g).val := by
  have stored := greedyOwner_stored schedule select pass _ _ _ physical g
  rwa [CellEntries.PacketPlacement.greedyOwner_reindex cells] at stored

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTeamLiveDelivery

/-! # Physical split live-field and private-source charges on installed delivery words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open VPVNP.BurstRAM Cube.TeamRowClock RoutingISA Cube.LabelIndex

/-- The native compact directory writer gives the real row count and the two
columns used by the subsequent label and group-weight reads. -/
def RowLocations.ofPublish {w : ℕ} (rows : List Row) (dir : Cube.LabelIndex.Layout) (g : Cube.GroupWeights.Layout)
    (cells : g.cells=dir.cells) (m : Memory w) (head : ℕ) (count : dir.deliveryCount=rows.length)
    (clear : head+9 < dir.deliveries) (fits : ∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2^w)
    (ep : Cube.LabelIndex.Endpoints dir (readings (ISA.publish m head dir.deliveries rows))) :
    let mem := readings (ISA.publish m head dir.deliveries rows)
    RowLocations rows (fun c : Fin g.cells => c.val) (Cube.GroupWeights.directoryRecv cells ep)
      (fun j => (deliveryAt dir mem j.val).2) := by
  intro mem
  exact ⟨(finCongr count.symm).toEmbedding,
    fun i => congrArg Prod.fst (CableTriples.deliveryAt_publish m head dir rows clear i (fits i)),
    fun i => congrArg Prod.snd (CableTriples.deliveryAt_publish m head dir rows clear i (fits i))⟩

/-- One original live literal or substituted pin bit, in true processor order. -/
abbrev Layout.LiveSource (d : Layout) := Fin d.teams × Fin d.processors × Fin d.fields × Fin d.literal

/-- Receiver of an original live source bit after the input has been split into
its initial site blocks and those blocks have acquired final host positions. -/
def Layout.liveReceiver (d : Layout) (lp : ℕ → ℕ × ℕ) (x : d.LiveSource) :=
  let pos := x.2.1.val*d.stride+x.2.2.1.val*(d.literal+(d.teams-1)*d.link)+x.2.2.2.val
  (lp (x.1.val*d.sites+pos/d.block)).1

private theorem live_source (d : Layout) (pp lp : ℕ → ℕ × ℕ) (block : 0<d.block) (x : d.LiveSource) :
    ∃ y : d.RowBit pp lp, let r := (d.directory pp lp).get y.1
      r.cell = d.liveReceiver lp x ∧ (r.team,r.processor,r.field,r.offset+y.2.val) =
        (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val) := by
  obtain ⟨row,hr,j,hj,team,proc,field,offset,cell,_⟩ := d.live_delivered pp lp x.1 x.2.1 x.2.2.1 block x.2.2.2
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hr
  subst row
  exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,cell,by simp only [List.get_eq_getElem,team,proc,field,offset]⟩

/-- Port bits assigned to distinct original live input positions inject into
the native seven-word directory's row offsets, including partially filled
boundary pieces. The original `team/processor/field/offset` tuple is recovered
from the actual row, so the same charge cannot be used twice. -/
noncomputable def Layout.liveBitDelivery {P A C : Type*} (d : Layout) (pp lp : ℕ → ℕ × ℕ) (block : 0<d.block)
    (bits : P → ℕ) (cell : P → C) (key : FieldBit bits ↪ d.LiveSource) (encode : C ↪ ℕ) (recv : A → C) (width : A → ℕ)
    (rows : RowLocations (d.directory pp lp) encode recv width)
    (routed : ∀ x, d.liveReceiver lp (key x) = encode (cell x.1)) :
    BitDelivery cell bits recv width := by
  let get (x : FieldBit bits) := (live_source d pp lp block (key x)).choose
  let row (x : FieldBit bits) := (d.directory pp lp).get (get x).1
  let send (x : FieldBit bits) : FieldBit width :=
    ⟨rows.ordinal (get x).1,Fin.cast (rows.span (get x).1).symm (get x).2⟩
  let coords (x : d.LiveSource) := (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val)
  have source (x : FieldBit bits) :
      (row x).cell=d.liveReceiver lp (key x) ∧
      ((row x).team,(row x).processor,(row x).field,(row x).offset+(get x).2.val) = coords (key x) :=
    (live_source d pp lp block (key x)).choose_spec
  refine ⟨⟨send,?_⟩,fun x => encode.injective ((rows.cell _).trans ((source x).1.trans (routed x)))⟩
  intro x y eq
  have index : (get x).1=(get y).1 := rows.ordinal.injective (congrArg Sigma.fst eq)
  have pos : (get x).2.val=(get y).2.val := congrArg (fun z : FieldBit width => z.2.val) eq
  have hx := (source x).2
  rw [show row x=row y from congrArg (d.directory pp lp).get index,pos,(source y).2] at hx
  exact key.injective (Prod.ext (Fin.ext (congrArg Prod.fst hx).symm)
    (Prod.ext (Fin.ext (congrArg (fun z => z.2.1) hx).symm)
      (Prod.ext (Fin.ext (congrArg (fun z => z.2.2.1) hx).symm) (Fin.ext (congrArg (fun z => z.2.2.2) hx).symm))))

/-- Real retained-bundle ordinals in stable final cell order charge their
original source-site rows, even if two adjacent processor literals share them. -/
noncomputable def Layout.bundleBitDelivery {C N : ℕ} {A Bundle : Type} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (cell : Fin N → Fin C) (bundle : Fin N → Bundle) (bs : Fin C → List Bundle)
    (grouped : ∀ c, bs c = (BundleDirectory.sourceRows cell c.val).map bundle)
    (entry : Fin N ↪ Fin d.entries) (placed : ∀ i, (pp (entry i)).1=(cell i).val)
    (recv : A → Fin C) (width : A → ℕ) (rows : RowLocations (d.directory pp lp) Fin.val recv width)
    (tail : 0<d.literal/2) (short : d.description≤d.literal/2) :
    BitDelivery (fun j : (c : Fin C) × Fin (bs c).length => j.1) (fun _ => d.description) recv width := by
  let changeRow (c : Fin C) : Fin (bs c).length ≃ Fin (BundleDirectory.sourceRows cell c.val).length :=
    finCongr ((congrArg List.length (grouped c)).trans (List.length_map ..))
  let ungroup := (Equiv.sigmaCongrRight changeRow).trans (BundleDirectory.sourceEquiv cell)
  apply d.privateBitDelivery pp lp _ (ungroup.toEmbedding.trans entry) ⟨Fin.val,Fin.val_injective⟩ recv width rows _ tail short
  intro j
  change (pp (entry (ungroup j))).1=j.1.val
  rw [placed]
  exact BundleDirectory.mem_sourceRows.mp (List.get_mem (BundleDirectory.sourceRows cell j.1.val) (changeRow j.1 j.2))

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFundedWriterCableIndex

/-! # Cable indices in the funded writer's native table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical

/-- Casting the entire cable-name table agrees with reindexing each named edge. -/
theorem fundedCableCast_eq {m m' : ℕ} {E : Type*} (same : m = m') (edges : E ↪ Fin m) :
    cast (congrArg (fun count => E ↪ Fin count) same) edges =
      edges.trans (finCongr same).toEmbedding := by
  subst m'
  rfl

/-- The edge in a reindexed cable rectangle has its original numerical name. -/
theorem fundedCableName_val {m m' : ℕ} {E : Type*} (same : m = m')
    (edges : E ↪ Fin m) (e : E) :
    ((edges.trans (finCongr same).toEmbedding) e).val = (edges e).val := rfl

/-- The native geometry, cell numbers, wire bound and routing image use the
same cells and ports when the planner reindexes the cable rows. -/
theorem fundedWriterCableIndex {D s m m' n C d k b J A : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C} {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s}
    {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n} {F : Fields s m n C d k b σ}
    {x : σ → Bool} {old : Fin J → Fin s} {live : Fin A → Fin n} {origin : ℕ} {ram : ℕ → ℕ}
    (same : m = m') (net : Represents N cell aux sites edges ports F x)
    (ids : ∀ c, (F.cells c).val = c.val)
    (width : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^b)
    (image : Image F old live x origin ram) :
    let fields := cast (congrArg (fun count => Fields s count n C d k b σ) same) F
    Represents N cell aux sites (edges.trans (finCongr same).toEmbedding) ports fields x ∧
      (∀ c, (fields.cells c).val = c.val) ∧
      (∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^b) ∧
      Image fields old live x origin ram := by
  subst m'
  exact ⟨net, ids, width, image⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalHostReportRectangles

/-! # Reading original host geometry through the planner's cable rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing CellAddressCircuit CellAddressPhysical VPVNP.VerifierNetwork

variable {s m m' n C d k w : ℕ} {σ : Type*} {F : Fields s m n C d k w σ}
    {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {cell : N.Site → Fin C}
    {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s} {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n}
    {x : σ → Bool}

/-- A native table represented after the checked cable reindexing still
represents the same original sparse identifiers. -/
theorem CellAddressPhysical.Represents.of_castCables (same : m=m')
    (h : Represents N cell aux sites (edges.trans (finCongr same).toEmbedding) ports (F.castRect rfl same) x) :
    Represents N cell aux sites edges ports F x := by
  subst m'
  exact h

namespace RoutingOutputs

open VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

/-- The complete physical geometry image before the canonical placement is
also the image of the original network rectangle. -/
theorem Image.of_castCables [Fintype σ] (same : m=m') {J A : ℕ} {old : Fin J → Fin s}
    {live : Fin A → Fin n} {origin : ℕ} {mem : ℕ → ℕ}
    (h : Image (F.castRect rfl same) old live x origin mem) : Image F old live x origin mem := by
  subst m'
  exact h

end RoutingOutputs
end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedReportPrivateWords

/-! # Word readback of the private views on a report with no trailing outputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit GeometryFrameEncoding VPVNP.BurstRAM VPVNP.VerifierNetwork
open RoutingISA DiagonalResidueRAM ParseBatchSort

variable {s m n C d k w J A W : ℕ} {σ : Type*} [Fintype σ] {F : Fields s m n C d k w σ}
    {old : Fin J → Fin s} {x : σ → Bool} {origin : ℕ} {mem : Memory W}

/-- When all the appended words are private fields, the original native
readback gives the full word array used by the report continuation. -/
theorem privateWords_without_tail (rest : Frame σ (Outputs 0 w))
    (saved : ∀ i : Fin (C+(J+C)), readings mem (origin+m*3+count m C J A+i.val) =
      value (fun j => (privateViews F old).eval x (i,j))) :
    ∀ i : Fin ((C+(J+C))+0), mem (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F old rest).eval x (.inl (i,j))) := by
  intro i
  let j : Fin (C+(J+C)) := i
  change mem (origin+m*3+count m C J A+(j.castAdd 0).val) =
    word W (value fun z => (withPrivateViews F old rest).eval x (.inl (j.castAdd 0,z)))
  simp only [withPrivateViews,GeometryOutput.prepend_first,Fin.val_castAdd]
  rw [←saved j]
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (mem _).isLt).symm

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end
