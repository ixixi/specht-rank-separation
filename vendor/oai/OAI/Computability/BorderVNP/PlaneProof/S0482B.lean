module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0475B
public import OAI.Computability.BorderVNP.PlaneProof.S0458B
public import OAI.Computability.BorderVNP.PlaneProof.S0447
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0476
public import OAI.Computability.BorderVNP.PlaneProof.S0435B
public import OAI.Computability.BorderVNP.PlaneProof.S0461B
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0346
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeInstalledArena

/-! # Actual initialization and group histories in the allocated field arena

The native initializer writes the static Boolean field deck using four primary
frame pointers. It has one return and preserves the scanner and the delivered
shared rows. Prepending that return extends the private assignment dictionary
to the complete installer and traversal, with the actual final cube operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeDeck

open BorderVNP.Cube BorderVNP.Cube.Tally RoutingISA VPVNP.BurstRAM
variable {w n b h K s : ℕ} {F : Type*} [Fintype F] (table : TableEntry n b h K s → F)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r : Bank w} {m : Memory w}

/-- Prepending the actual constant installer is a bijection on the returns of
every subsequent native program, keeping its final bank and memory. -/
noncomputable def prepend (c : Code) (x : Evaluator.Returns (install table) pub mac r m) :
    Evaluator.Returns c pub mac x.val.2.1 x.val.2.2 ≃ Evaluator.Returns (.seq (install table) c) pub mac r m := by
  let J := Evaluator.seqReturnEquiv (install table) c pub mac r m
  apply Equiv.ofBijective (fun y => J ⟨x,y⟩)
  constructor
  · intro y z h
    exact eq_of_heq (Sigma.mk.inj (J.injective h)).2
  · intro q
    obtain ⟨⟨v,y⟩,h⟩ := J.surjective q
    have det (p : Code) (hp : p.unsigned=true) : p.deterministic=true := by
      induction p <;> simp_all [Code.unsigned,Code.deterministic]
    obtain ⟨trace,regs,mem⟩ := v.property.unique_of_deterministic (det _ (CubeConstants.install_unsigned _).1) x.property
    obtain rfl : v=x := Subtype.ext (Prod.ext trace (Prod.ext regs mem))
    exact ⟨y,h⟩

/-- The initializer events precede the traversal, whose terminal memory and
register bank are the result of the actual combined program. -/
theorem prepend_val (c : Code) (x : Evaluator.Returns (install table) pub mac r m)
    (y : Evaluator.Returns c pub mac x.val.2.1 x.val.2.2) :
    (prepend table c x y).val=(x.val.1++y.val.1,y.val.2) := rfl

end FiniteEvaluator.CubeDeck

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (task : Fin (R+1) → TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
variable (regs : Fin (R+1) → Bank w) (initial : Fin (R+1) → Memory w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis (V.owners R (Sigma.fst (Prod.fst raw)))
local notation "fresh" => CubeArena.Layout.stop arena
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "srcRows" => sharedWords decl (Assignment.Routed.physicalShared (V.owners R) (Prod.fst raw))

/-- Complete installer and traversal histories over the physical shared rows.
The fixed scalar deck is produced by the genuine first program from the frame
pointers. Every true return belongs to exactly one compatible private fiber
and supplies the allocated lookup in its own terminal memory. -/
theorem installed_arena_dictionary
    (room : ∀ t, (arena).ReplayRoom w (readings (pub t) 0))
    (scanner : ∀ t, (arena).ScannerWords (readings (pub t) 0) t.val (axis).val number (readings (pub t)) (readings (initial t)) (Prod.snd decl))
    (received : ∀ t, (arena).RawViews (readings (pub t) 0) t.val (axis).val number srcRows (initial t))
    (frameWords : ∀ t, let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
      Frame.resident {f with count:=readings (initial t) ((pub t 0).val+46)} (readings (pub t)) (readings (initial t)))
    (tableWord : ∀ t, readings (initial t) ((pub t 0).val+47)=ptr)
    (dstWord : ∀ t, readings (initial t) ((pub t 0).val+71)=(CubeAllocation.after arena table B (task t) sw bw).ids)
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : ∀ t, (CubeAllocation.after arena table B (task t) sw bw).packed ≤ 2^w)
    (fixed : ∀ p, L.table p=table) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((t : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        (pub t) (mac t) (regs t) (initial t)),
      ∀ f, let next := V.withPrivate R raw f
        let Y := V.allocatedInputs R next header profile cells cables maxRows stride table B task sw bw
        (∀ t, let out := E f t
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 t).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots + V.ownedTicks R raw header profile cells cables maxRows stride pub t ∧
            CubePacket.Prepared (Y t) (pub t) out.val.2.2 ∧
            CubePacket.Sources (Y t) (CubeAllocation.tasks arena table B (task t) sw bw)) ∧
          (∏ t, ∏ i, (Y t).scalar i) = cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2 := by
  let fr (t : Fin (R+1)) := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
  let A := V.bankData R raw (arena).header.packetBase (arena).singleBank
  have space (t : Fin (R+1)) : (pub t 0).val+112 ≤ fresh ∧ CubeConstants.arenaEnd fresh (CubeDeck.entry table) < 2^w := by
    have length := congrArg List.length (V.numbered_pairs R raw t)
    have cap : (V.teamPairs R raw t).length ≤ (arena).vertexCap := length.symm ▸ CubeAllocation.team_count arena axis number t.val
    obtain ⟨lo,ds,_,_,rf,dst,top⟩ := CubeAllocation.rooms arena table B (task t) sw bw A rfl cap (room t).primary (word t)
    exact ⟨lo,ds.trans_lt (by omega)⟩
  have one (t : Fin (R+1)) : ∃ x : Evaluator.Returns (CubeDeck.install table) (pub t) (mac t) (regs t) (initial t),
      DiagonalResidueRAM.TraceOK x.val.1 [] x.val.1.length ∧ traceCost x.val.1 ≤ (CubeDeck.install table).slots ∧
        CubeDeck.At table (fr t) fresh (readings x.val.2.2) ∧ ∀ j < fresh, x.val.2.2 j=initial t j := by
    obtain ⟨_,_,recipes,_,_,zero,one,_,_⟩ := frameWords t
    obtain ⟨es,u,mu,run,cost,deck,keep,clean⟩ := CubeDeck.install_run table (fr t) fresh (pub t) (mac t) (regs t)
      (initial t) (space t).1 (space t).2 wide ⟨zero,one,recipes,tableWord t⟩
    exact ⟨⟨(es,u,mu),run⟩,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,cost,deck,keep⟩
  choose init ok cost boot kept using one
  let loaded (t : Fin (R+1)) := (init t).val.2.2
  have below (t : Fin (R+1)) (j : ℕ) (hj : j < 112) :
      readings (loaded t) ((pub t 0).val+j)=readings (initial t) ((pub t 0).val+j) :=
    congrArg Fin.val (kept t _ (by have := (space t).1; omega))
  have dir : (arena).pairDirectory ≤ fresh :=
    (arena).source_order.2.2.trans ((Nat.le_add_right _ _).trans (arena).separated.2.2.2.2.2)
  have newWords (t : Fin (R+1)) := (scanner t).transfer (room t).axes (room t).primary
    (out := readings (loaded t)) (fun j hj _ => congrArg Fin.val (kept t j (hj.trans_le dir)))
  have newViews (t : Fin (R+1)) : (arena).RawViews (readings (pub t) 0) t.val (axis).val number srcRows (loaded t) := by
    intro p side owned
    apply (received t p side owned).congr
    intro j hj
    have high := hj.2
    change j < (arena).pairBase+(arena).pairStride*(L.alphabet*L.alphabet) at high
    have eqn : (arena).pairBase+(arena).pairStride*(L.alphabet*L.alphabet) = (arena).cellBank := by
      rw [Nat.mul_comm (arena).pairStride,←pow_two]; rfl
    exact kept t j ((high.trans_le eqn.le).trans_le (arena).separated.2.2.2.2.2)
  have newFrame (t : Fin (R+1)) : Frame.resident {(fr t) with count:=readings (loaded t) ((pub t 0).val+46)}
      (readings (pub t)) (readings (loaded t)) := by
    have orig := frameWords t
    dsimp only [Frame.resident] at orig ⊢
    exact ⟨rfl,(below t 78 (by decide)).trans orig.2.1,(below t 79 (by decide)).trans orig.2.2.1,
      (below t 80 (by decide)).trans orig.2.2.2.1,(below t 45 (by decide)).trans orig.2.2.2.2.1,
      (below t 81 (by decide)).trans orig.2.2.2.2.2.1,(below t 82 (by decide)).trans orig.2.2.2.2.2.2.1,
      (below t 83 (by decide)).trans orig.2.2.2.2.2.2.2.1,(below t 84 (by decide)).trans orig.2.2.2.2.2.2.2.2⟩
  obtain ⟨E,cert⟩ := V.arena_dictionary R raw header profile cells cables maxRows stride table B task sw bw pub mac
    (fun t => (init t).val.2.1) loaded room newWords newViews boot newFrame
    (fun t => (below t 47 (by decide)).trans (tableWord t)) (fun t => (below t 71 (by decide)).trans (dstWord t)) word fixed
  let c := ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply
  let J := Equiv.piCongrRight (fun t => CubeDeck.prepend table c (init t))
  refine ⟨E.trans J,fun f => ?_⟩
  obtain ⟨teams,prod⟩ := cert f
  refine ⟨fun t => ?_,prod⟩
  obtain ⟨bits,charge,prepared,sources⟩ := teams t
  change DiagonalResidueRAM.TraceOK ((init t).val.1++(E f t).val.1) _ ((init t).val.1++(E f t).val.1).length ∧ traceCost ((init t).val.1++(E f t).val.1) ≤ _ ∧ _
  exact ⟨by simpa only [List.nil_append,List.length_append] using (ok t).append bits,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add (cost t) charge),prepared,sources⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorMergedOwned

/-! # Independent scalar-report matrices for the real owned host rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited Packing.CellAddresses FiniteDiagonal
open BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment FieldSiteDirectory
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})

/-- The exact fully staged sparse site and its delivered field word at an
owned row ordinal. -/
noncomputable abbrev rowSite (i : Fin rows.length) :=
  site N L.cell (order i).val V.siteID S.edgeID S.portID S.site

/-- Ordered delivered data at the physical source and destination ends,
followed by the genuine external arguments of this host cell. -/
noncomputable abbrev rowInput (i : Fin rows.length) :=
  Placement.endSupply N L.cell (order i).val S.edgeID S.portID bank
    (routedEnds L (V.owners R) (V.readPublic R z))

/-- The true integer signed-validator weight times the true field scalar
return from this particular native row. -/
noncomputable def rowScore (i : Fin rows.length) (claim : Fin (Fintype.card F) → Fin digits → Bool) : F :=
  ((validator (rowSite V R z u rows order i) digits (rowInput V R bank z u rows order i) claim).weight : F) *
    reportScalar digits claim

/-- Summing the genuine bit-major reports independently for all owned
rows produces the exact host factor of the checked global public term. -/
theorem owned_validators (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes)
    (codes : S.values = FieldPowers.entry (Fintype.equivFin F).symm)
    (locality : ∀ i, (rowSite V R z u rows order i).Local)
    (range : ∀ i, let s := rowSite V R z u rows order i
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (rowInput V R bank z u rows order i))=some obs →
        ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ i, let s := rowSite V R z u rows order i
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (rowInput V R bank z u rows order i))=some obs →
        (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ claims : TaskReadback.Matrices F digits rows, ∏ i,
      rowScore V R bank z u digits rows order i (claims i)) =
    ∏ c : {c : L.Cell // V.cellOwner R z c = u},
      ∑ g, S.rawCell L V.siteID (V.owners R) bank (V.readPublic R z) c.val g := by
  rw [← Fintype.prod_sum]
  refine (Finset.prod_congr rfl (fun i _ => validator_raw S L V.siteID (V.owners R) bank (V.readPublic R z) (order i).val
    digits loc schema relative codes (locality i) (range i) (fit i))).trans ?_
  exact order.prod_comp (fun c => ∑ g, S.rawCell L V.siteID (V.owners R) bank (V.readPublic R z) c.val g)

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveCoreAbsent

/-! # Failed genuine original guards exclude every physical report and private return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.AssignedCell

open CellSparse FiniteDiagonal.CellTrace

variable {l : ReportLayout} (s : AssignedCell l)

/-- A failed original guard gives zero integer weight for every reported
count and use field on the same original core. -/
theorem reportWeight_zero (unsigned : s.initial.SignFree)
    (bad : ∀ tail,s.initial.guardedObservations (lookup (s.pre++tail))=none) (r : ReportCell l) :
    s.reportWeight r=0 := by
  have len : s.pre.length=s.privateWires+s.boundary.length := by simp [pre]
  have h := checked_report_absent r s.initial s.pre s.bundles unsigned (bad r.bits)
  dsimp only at h
  rw [len] at h
  exact h

/-- No individual positive or negative return of the real clocked private
macro is possible on a failed original guard, even on an arbitrary report. -/
theorem no_return {w n : ℕ} (unsigned : s.initial.SignFree)
    (bad : ∀ tail,s.initial.guardedObservations (lookup (s.pre++tail))=none)
    (hw : 0<w) (profile : s.initial.ProfileWidths)
    (clock : ∀ x : Fin s.report.tailWidth → Bool,Copied.FitsClock s.augmented w n s.privateWires (s.boundary++List.ofFn x))
    (r : ReportCell l) (len : r.bits.length=s.report.tailWidth) (residual : List Bool × Bool) :
    ¬ s.Returns w n r residual := by
  let x := fun i : Fin s.report.tailWidth => r.bits.get (Fin.cast len.symm i)
  have eq : List.ofFn x=r.bits := by
    apply List.ext_getElem (List.length_ofFn.trans len.symm)
    intro j hj hj'
    simp [x]
  have absent := fixed_native_absent s.report s.initial s.assignment s.boundary s.bundles unsigned bad hw profile clock
  have run := absent x residual.1 residual.2
  simpa only [eq,Returns,augmented] using run

end DiagonalTallyCellReports.AssignedCell

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse

variable {D M np ns C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (c : Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : Site.Programs N)

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "size" => (fun v => (state v).program.size)

/-- The original finite core guard and the genuine native owner-numbered
directory give the same result on every trailing report spelling. -/
theorem finite_guarded_tail (reports : List (List ℕ)) (ho : ∀ v,owner (siteID v)=(cell v).val)
    (hin : ∀ v,(state v).program.incoming=incoming N v) (schema : ∀ v,(state v).program.Schema)
    (locality : ∀ v,(state v).program.Local) (relative : ∀ v,(state v).program.RelativeBoxes)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c size) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (tail : List Bool) :
    let D := directory owner N key siteID edgeID portID progs c.val reports
    let pre := bank N cell c size g a x
    D.guardedObservations (lookup (pre++tail))=D.guardedObservations (lookup pre) := by
  let widths := FinalReports.bank_sizes N cell progs c
  let gn := g ∘ Fin.cast widths.1
  let an := a ∘ Fin.cast widths.2.1
  let xn := x ∘ Fin.cast widths.2.2
  have eq := FinalTies.bank_nat N cell c progs g a x
  change bank N key c.val size gn an xn=bank N cell c size g a x at eq
  have same := guarded_tail N key c.val siteID edgeID portID owner progs reports ho hin schema locality relative gn an xn tail
  change (directory ..).guardedObservations (lookup (bank N key c.val size gn an xn++tail))=
    (directory ..).guardedObservations (lookup (bank N key c.val size gn an xn)) at same
  simpa only [eq] using same

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeJoinedRows

/-! # Joining the real owned call rows of every completed positive team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {dim box lanes selectors symbols w n teams C : ℕ}
    {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (S : Fin teams → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix)

/-- The row owners in global cell order, extended beyond the occupied rows for
the natural-number-indexed native memory. -/
def ownerWord (owner : Fin C → Fin teams) (i : ℕ) :=
  if h : i < C then (owner ⟨i,h⟩).val else 0

/-- The real dispatched cell at its owning team's prefix. In particular, different
teams' bottom report choices are never identified by this construction. -/
noncomputable abbrev cellOfOwner (owner : Fin C → Fin teams) (c : Fin C) :=
  ((S (owner c)).generated (p (owner c))).cell c.val

/-- Recover the true post-serialization roster from the native typed entry that
ends this positive team's actual preparation. -/
theorem ownerTable_at_prefix (u : Fin teams) (f : Frame) (owner : ℕ → ℕ) :
    let T := S u
    let a := p u
    let mac := install gen n T.routines
    let v := (SignedPrep.visitsEquiv id T.pub mac (T.pins a.1).val.2.1 (T.pins a.1).val.2.2).symm a.2
    let cut := SignedPrep.typedParts id T.pub mac v
    ∀ _ : TypedRowsAt gen n T.pub cut.1.val.2.2,
      OwnerTable T.pub cut.1.val.2.2 f owner → OwnerTable T.pub (T.postMemory a) f owner := by
  intro T a mac v cut rows table
  have kept := table.typed rows cut.2
  have state := SignedPrep.typedParts_state id T.pub mac v
  rw [show SignedPrep.visitsEquiv id T.pub mac (T.pins a.1).val.2.1 (T.pins a.1).val.2.2 v = a.2 from
    Equiv.apply_symm_apply _ _] at state
  change OwnerTable T.pub a.2.val.2.2 f owner
  rw [← congrArg Prod.snd state]
  exact kept

/-- A tuple of actual positive preparations enumerates the same finite cells by
physical ordinal. Each cell's logical input is read on its sole owning team.
This applies to every report assignment before the private calls or tally checks. -/
noncomputable def joinOwnedRows (owner : Fin C → Fin teams) (base : Fin teams → ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (ownerWord owner)) :
    JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) p where
  Cell := Fin C
  order u := finCongr (congrArg Frame.count (table u).frame)
  owner := owner
  cells := cellOfOwner S p owner
  teamAt u := congrArg Frame.team (table u).frame
  ownerAt u i := by
    have bound : i.val < C := i.isLt.trans_eq (congrArg Frame.count (table u).frame)
    have word := (table u).atRow i.val bound
    rw [ownerWord,dite_eq_left bound] at word
    change readings _ ((Frame.ofMemory _ _).address i.val) = _
    rw [congrArg (fun f : Frame => f.address i.val) (table u).frame]
    exact word
  cellAt u i own := by
    change ((S u).generated (p u)).cell i.val =
      ((S (owner ((finCongr (congrArg Frame.count (table u).frame)) i))).generated
        (p (owner ((finCongr (congrArg Frame.count (table u).frame)) i)))).cell i.val
    rw [own]

/-- The directory and private/end/report bits on the joined cell are precisely
those of its owning team's native generated row at the original ordinal. -/
theorem joined_owned_input (owner : Fin C → Fin teams) (base : Fin teams → ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (ownerWord owner))
    (c : Fin C) : (joinOwnedRows S p owner base table).cells c = ((S (owner c)).generated (p (owner c))).cell c.val :=
  rfl

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenReaderBounds

/-! # Reader widths on the selected frozen seed and its actual packet volume -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E K₀ Gadget : Type} [Field K] [Field E] [Field K₀]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {σ : Type} [Fintype σ] (x : σ → Bool)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) (Fintype.card (Cube D)) d)
local notation "G₁" => SewnTape.wiring p fit free pins
local notation "M" => plan.compiled.machine
local notation "leaf" => plan.frozenLeaf G₀ order position W code siteID edgeID portID table x
local notation "bank" => canonicalBank (G := G₁) hg (gridRoom G₁ (Fintype.card_pos : 0 < tiles))

variable (cube : FixedCube K₀) {extra E₀ deg Q₀ A B j cut : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (E₀+1) deg Q₀ A B j)
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D := D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))

/-- The row-major finite enumeration used in the assigned packet expansion. -/
noncomputable local instance readerTeamFinite {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

variable (packet : ∀ q, PacketPlacement (Port (fan S) (Fin copies × Unit) T)
      cube.pred (BorderVNP.Cube.alphabet scales.α (k+1)) cube.b cube.h cube.copies (EnrichedTape.network p fit position free count plan.compiled.machine
        (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x) rfl q))
    (cubePos : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
local notation "volume" => ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1) : ℕ)
local notation "alphabet" => BorderVNP.Cube.alphabet scales.α (k+1)
local notation "Paths" => EnrichedTape.assignedPath p fit W position free count M leaf rfl y hy pos hg packet cubePos bank
local notation "terms" => EnrichedTape.assigned p fit W position free count M leaf rfl y hy pos hg packet cubePos bank

include length room batch candidate groups depthEq time small in
/-- Every original assigned path satisfies the four numerical reader tests, using the
actual initial program's expanded bank fields and the common exterior reservation.
The packet equality is the block count of the selected finite cube labeling. -/
theorem frozen_assigned_reader_bounds
    (packed : ∀ q, (packet q).blocks = BorderVNP.Cube.Physical.blocksFor volume (cube.h*cube.b) (alphabet^(cube.pred+1)))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (raw : Fin pins → Bool) (u : Paths raw) (degree : ℕ) :
    let z := terms ord raw u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift z.exponents) ∧
    (∀ l, z.exponents l < 2^b.physical.tally (k+1)) ∧
    (∀ g, (∑ team, z.counts team g) < 2^b.physical.multBits (k+1)) ∧
    (∀ g, (∑ team, z.counts team g) < 2^b.physical.tally (k+1)) := by
  have cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ) := by
    rw [depthEq,batch]
    exact length.cover.2.2.2.1
  have expanded := plan.frozenLeaf_bankCap G₀ order position W code siteID edgeID portID table x
  exact EnrichedTape.assigned_reader_bounds (D := D) (m := m) (k := k) (s := s) (r := r) (R := R)
    («axes» := Fintype.card (Cube D)) (gridDepth := d) (start := d+1) (copies := copies) (T := T)
    (regs := regs) (rw := w) (ec := ec) (width := width) (a := a) (order := order) (pins := pins) (link := link)
    (Gadget := Gadget) (E := E) (K := K) (cs := cube.width) p fit W position free count M leaf rfl y hy pos hg packet cubePos bank
    cube scales b room batch candidate groups rfl rfl _ cover small expanded time.le ord raw u volume le_rfl (packed u.1) degree

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
