module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0496B
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0475B
public import OAI.Computability.BorderVNP.PlaneProof.S0495B
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0469
public import OAI.Computability.BorderVNP.PlaneProof.S0497
public import OAI.Computability.BorderVNP.PlaneProof.S0461
public import OAI.Computability.BorderVNP.PlaneProof.S0482
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0452B
public import OAI.Computability.BorderVNP.PlaneProof.S0492
public import OAI.Computability.BorderVNP.PlaneProof.S0476
public import OAI.Computability.BorderVNP.PlaneProof.S0488

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeArgumentCells

/-! # Logical cells and compressed payloads on every true signed argument return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch TypedTaskBuilder CellPacket.Supplement.Batch CompactMachine CellSparse

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- On the actual native producer prefix, the sparse source's compressed memory
is precisely the last input to the typed serializer. The preceding actual row emitter,
bucket, task producer and both argument writers supply the chronology. -/
theorem beforeTyped_memory (x : Returns SignedPrep.arguments pub mac s m)
    (before : Returns SignedPrep.beforeTyped pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm x
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, before.val.2.2=src.compressed := by
  intro parts src
  let prior := parts.2.1.val.2.2
  let patched := written prior src.merge src.count
  obtain ⟨es,t,merge,_,_,_⟩ := entry_run (pub:=pub) (mac:=mac) parts.2.1.val.2.1 prior src.merge src.frame src.pointer
    src.length src.base src.indirect src.taskRoom src.controlRoom src.source src.apart
  obtain ⟨bs,u,mt,pack,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) t patched src.layout src.owned
    src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have same : mt=src.compressed := funext fun a => Fin.ext (congrFun (effect.trans src.image.symm) a)
  have tail := parts.2.1.property.seq (merge.seq pack)
  have total := (Runs.block_append_iff (a := [FragmentRows.program,FragmentBucket.program])
    (b := [TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mpr (parts.1.property.seq tail)
  exact ((before.property.unique_of_deterministic (by decide) total).2.2).trans same

/-- Genuine stored sparse arguments for one returning preparation. Every claimed
logical cell below is tied to an occupied native compact row at its owning team.
Cells assigned elsewhere can contain arbitrary non-read data in this local memory. -/
structure SparseArgumentCells (n : ℕ) (src : SparseCallInput pub m) where
  /-- Original immutable site slots appearing in the typed packet. -/
  Slot : Type
  /-- Public sorted descriptors and one-copy private box bodies. -/
  placed : ℕ → CellPacket.Placed Slot
  /-- Physically emitted original-site equality and padding records. -/
  extra : ℕ → List Record
  /-- The compacted genuine spans followed by the actual guessed report tail. -/
  field : ℕ → SparseExterior.Field
  /-- The machine's private burst budget uses this input length. -/
  length : src.n=n
  /-- Every occupied global directory row fits. -/
  extent : let f := Frame.ofMemory pub src.compressed
    f.base+3*f.count ≤ 2^w
  /-- Byte-for-byte identification of the actual physical packet named by the task. -/
  source : ∀ i < (Frame.ofMemory pub src.compressed).count,
    readings src.compressed ((Frame.ofMemory pub src.compressed).address i)=(Frame.ofMemory pub src.compressed).team →
    src.cells i = ⟨(SparseExterior.logicalCell (placed i) (extra i) (field i)).directory,
      (placed i).privateWires,(field i).bytes⟩
  /-- The private interpreter decodes these real bytes and finishes within its assigned budget. -/
  paid : ∀ i < (Frame.ofMemory pub src.compressed).count,
    readings src.compressed ((Frame.ofMemory pub src.compressed).address i)=(Frame.ofMemory pub src.compressed).team →
    let c := SparseExterior.logicalCell (placed i) (extra i) (field i)
    c.directory.ProfileWidths ∧ SparseExterior.clock w c.directory c.privateWires (field i) ≤ n^25

/-- Restore the logical cell at every global ordinal, preserving its physical compact
payload and the exact packed-row witnesses from the real native serializer. -/
noncomputable def SparseArgumentCells.rows {n : ℕ} {src : SparseCallInput pub m} (data : SparseArgumentCells n src) :
    TypedRowsAt SparseExterior.driver n pub src.compressed := by
  let D i := (SparseExterior.logicalCell (data.placed i) (data.extra i) (data.field i)).directory
  let k i := (data.placed i).privateWires
  have placed : TypedBatch.PlacedRows pub src.compressed src.tasks src.count n (fun i => ⟨D i,k i,(data.field i).bytes⟩) := by
    refine ⟨?_,data.length ▸ src.typed.placed.cap⟩
    intro i hi belongs
    have receipt := src.typed.placed.task i hi belongs
    rw [data.source i hi belongs] at receipt
    exact receipt
  exact TypedRowsAt.ofSparseRows pub src.compressed src.tasks D k data.field src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
    src.typed.control data.extent placed data.paid

/-- The real logical input and physical bytes on the actual state preceding the
last typed writer. This can be passed to the positive packet theorem on every
native prefix, including every inconsistent claimed count or reported use. -/
theorem typedRows_on_arguments {n : ℕ} (x : Returns SignedPrep.arguments pub mac s m)
    (before : Returns SignedPrep.beforeTyped pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm x
    ∀ (src : SparseCallInput pub parts.2.1.val.2.2) (data : SparseArgumentCells n src),
      ∃ rows : TypedRowsAt SparseExterior.driver n pub before.val.2.2,
        rows.cells=(fun i => SparseExterior.logicalCell (data.placed i) (data.extra i) (data.field i)) ∧
        rows.payload=(fun i => CellSparse.Packet.input
          (SparseExterior.logicalCell (data.placed i) (data.extra i) (data.field i)).directory (data.placed i).privateWires
          (data.field i).bytes) := by
  intro parts src data
  rw [beforeTyped_memory x before src]
  exact ⟨data.rows,rfl,rfl⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExteriorParsedPrefixes

/-! # Parsing physical exterior and substituted-index fields before the private validation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "X" => {ext : Exterior R r link → Bool // PositiveExterior G args live w ext}
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (S : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (S x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

/-- Actual per-team native preparations at one specified substituted raw
word. The prepared local pins are numbered in the physically booted width. -/
abbrev pinnedPreps (id : TableEntry axes box lanes selectors symbols → ℕ) (x : X) (i : Fin d → Bool) :=
  (u : Fin (R+1)) → SignedPreps id (S x u).pub (S x u).routines gen n (S x u).bank (S x u).memory (S x u).pins
    ((Equiv.arrowCongr (finCongr (pinWidth x u).symm) (Equiv.refl Bool)) ((G.jointGuess ib hb sb).symm i u))

/-- Recover one substituted raw word and one full parsed public header from every
joint pre-call history. Its other external bits and every native preparation are retained. -/
noncomputable def parsedPrefixEquiv :
    ((x : X) × ((u : Fin (R+1)) → (S x u).Prefix id)) ≃
      Σ i : Fin d → Bool, Σ p : Fields, Σ ext : HeaderExterior L p.bits,
        pinnedPreps G args live S ib hb sb pinWidth id ((headers).symm ⟨p,ext⟩) i := by
  let E := headers
  let split (i : Fin d → Bool) :=
    (Equiv.sigmaCongrLeft' (β:=fun x : X => pinnedPreps G args live S ib hb sb pinWidth id x i) E).trans
      (Equiv.sigmaAssoc fun p ext => pinnedPreps G args live S ib hb sb pinWidth id (E.symm ⟨p,ext⟩) i)
  let sectionMap (x : X) := G.jointPrefixes ib hb sb fun u digits =>
    SignedPreps id (S x u).pub (S x u).routines gen n (S x u).bank (S x u).memory (S x u).pins
      ((Equiv.arrowCongr (finCongr (pinWidth x u).symm) (Equiv.refl Bool)) digits)
  let retitle (x : X) := Equiv.piCongrRight fun u => (Equiv.sigmaCongrLeft
    (β:=SignedPreps id (S x u).pub (S x u).routines gen n (S x u).bank (S x u).memory (S x u).pins)
    (Equiv.arrowCongr (finCongr (pinWidth x u).symm) (Equiv.refl Bool))).symm
  let swap : (Σ x : X, Σ i : Fin d → Bool, pinnedPreps G args live S ib hb sb pinWidth id x i) ≃
      (Σ i : Fin d → Bool, Σ x : X, pinnedPreps G args live S ib hb sb pinWidth id x i) :=
    ⟨fun a => ⟨a.2.1,a.1,a.2.2⟩,fun a => ⟨a.2.1,a.1,a.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact ((Equiv.sigmaCongrRight fun x => (retitle x).trans (sectionMap x)).trans swap).trans (Equiv.sigmaCongrRight split)

end TeamContraction

namespace TeamContraction.JointHeader.PositiveFields

open Cube.Physical
variable {reserve axes groups cap teams dim tally : ℕ} {Hist : Type}
    (code : Hist ↪ (Fin reserve → Bool))
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally
local notation "Cube" => Broadcast axes groups cap
local notation "Claim" => (Fin (teams*dim*tally) → Bool)

/-- A successful physical preparation fixes its genuine geometry history;
the cube declaration and subtotal digits are retained verbatim. -/
noncomputable def historyFieldsEquiv (F : Fields → Type) (recognized : ∀ p, F p → ∃ q, code q=p.profile) :
    (Σ p : Fields, F p) ≃ (Σ q : Hist, Σ cube : Cube, Σ claim : Claim, F ⟨code q,cube,claim⟩) := by
  let source := Σ q : Hist, Σ cube : Cube, Σ claim : Claim, F ⟨code q,cube,claim⟩
  let restore (a : source) : Σ p : Fields, F p := ⟨⟨code a.1,a.2.1,a.2.2.1⟩,a.2.2.2⟩
  refine (Equiv.ofBijective restore ⟨?_,?_⟩).symm
  · rintro ⟨q,c,d,x⟩ ⟨q',c',d',y⟩ same
    obtain ⟨fields,vals⟩ := Sigma.mk.inj same
    obtain rfl : q=q' := code.injective (congrArg PositiveFields.profile fields)
    obtain rfl : c=c' := congrArg PositiveFields.cube fields
    obtain rfl : d=d' := congrArg PositiveFields.subtotals fields
    obtain rfl := eq_of_heq vals
    rfl
  · rintro ⟨⟨p,c,d⟩,x⟩
    obtain ⟨q,eq⟩ := recognized ⟨p,c,d⟩ x
    change code q=p at eq
    subst p
    exact ⟨⟨q,c,d,x⟩,rfl⟩

end TeamContraction.JointHeader.PositiveFields

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "Cube" => Physical.Broadcast axes groups cap
local notation "Claim" => (Fin ((R+1)*dim*tally) → Bool)
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (S : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (S x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

local notation3 (prettyPrint := false) "runs(" i "," p ")" => ((ext : HeaderExterior L (PositiveFields.bits p)) ×
  pinnedPreps G args live S ib hb sb pinWidth id ((headers).symm ⟨p,ext⟩) i)

private def swapFields {A B : Type} (F : A → B → Type) :
    (Σ a : A, Σ b : B,F a b) ≃ (Σ b : B, Σ a : A,F a b) :=
  ⟨fun x => ⟨x.2.1,x.1,x.2.2⟩,fun x => ⟨x.2.1,x.1,x.2.2⟩,fun _ => rfl,fun _ => rfl⟩

/-- Compose the actual substituted pin and parsed exterior with the genuine
profile checker and the pre-call route/report reconstruction at each fixed
profile and subtotal bank. All candidate subtotal words remain in this
unfiltered prefix domain. -/
noncomputable def jointPreparedFields {Hist : Type} {Route : Hist → Type}
    {Report : (i : Fin d → Bool) → (q : Hist) → Route q → Type}
    (code : Hist ↪ (Fin reserve → Bool))
    (valid : ∀ i (p : Fields), runs(i,p) → ∃ q, code q=p.profile)
    (routed : ∀ i q (claim : Claim), (Σ c : Cube,runs(i,(⟨code q,c,claim⟩ : Fields))) ≃
      Σ v : Route q,Report i q v) :
    ((x : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext}) × ((u : Fin (R+1)) → (S x u).Prefix id)) ≃ PreparedFields (Fin d → Bool) Hist Claim Route Report := by
  let parse := parsedPrefixEquiv (id:=id) G args live L fixed hw size base fit width S ib hb sb pinWidth
  refine parse.trans (Equiv.sigmaCongrRight fun i => ?_)
  let profile := PositiveFields.historyFieldsEquiv code (fun p : Fields => runs(i,p)) (valid i)
  refine profile.trans (Equiv.sigmaCongrRight fun q => ?_)
  let swap := swapFields (fun (c : Cube) (claim : Claim) => runs(i,(⟨code q,c,claim⟩ : Fields)))
  exact ((swap.trans (Equiv.sigmaCongrRight (routed i q))).trans (swapFields (fun (_ : Claim) v => Report i q v))).trans
    (Equiv.sigmaCongrRight fun v => Equiv.sigmaEquivProd Claim (Report i q v))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedLookupPointers

/-! # Lookup pointers decoded from the signed task extension

The ordinary boot installs the allocated lookup arrays and the fixed cube deck
operands at their addressed frame positions. The end of the allocation bounds
the addresses and both dimensions of the fixed recipe.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open DiagonalTallyPacketEmit

/-- A pass preserving the five lookup words preserves the allocated lookup pointers. -/
theorem LookupPointers.transfer {f : Frame} {dst base : ℕ} {m m' : ℕ → ℕ}
    (ptr : LookupPointers f dst base m)
    (keep : ∀ j ∈ [45, 71, 80, 83, 84], m' (base + j) = m (base + j)) :
    LookupPointers f dst base m' :=
  ⟨(keep 45 (by decide)).trans ptr.descriptors, (keep 71 (by decide)).trans ptr.destination,
    (keep 80 (by decide)).trans ptr.references, (keep 83 (by decide)).trans ptr.width,
    (keep 84 (by decide)).trans ptr.vertices⟩

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit
open DiagonalTallyAllocation TeamContraction
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0469 (lookup_order)

variable {w : ℕ} (l : Layout)

local notation "digits" => argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s
local notation "idBase" => CubeConstants.idBase l.cube.stop l.cube.n l.cube.b l.cube.h l.cube.K
  l.cube.s

private theorem deck_room (room : l.after.packed ≤ 2 ^ w) :
    idBase + 2 ^ digits < 2 ^ w := by
  obtain ⟨_, _, _, _, _, before, after⟩ := lookup_order l
  have h : l.after.lookupRows < l.after.packed := by
    dsimp only [AfterTasks.packed, AfterTasks.ids, AfterTasks.lookupRefs]
    omega
  have deck := (before.trans after).trans_lt (h.trans_le room)
  simpa only [CubeConstants.arenaEnd, CubeConstants.ids, List.length_ofFn] using deck

private theorem read_field (frame raw team subtotal : ℕ) (mem : Memory w)
    (old : Fin 81 → Word w) (i : Fin 81) {value : ℕ}
    (encoded : (l.extension raw team subtotal old i).val = value % (2 ^ w))
    (fit : value < 2 ^ w) :
    readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))
      (frame + (31 + i.val)) = value := by
  rw [← Nat.add_assoc, readings, ExtendedFrame.installed_at, encoded, Nat.mod_eq_of_lt fit]

/-- The ordinary extension supplies the actual descriptor, destination and reference
bases and the two finite lookup dimensions, for every choice of untouched frame words. -/
theorem Layout.lookupPointers_at_boot (count frame raw team subtotal : ℕ) (mem : Memory w)
    (old : Fin 81 → Word w) (room : l.after.packed ≤ 2 ^ w) :
    LookupPointers (l.lookupFrame count) l.after.ids frame
      (readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))) := by
  have ids : l.after.ids < 2 ^ w := by
    dsimp only [AfterTasks.packed] at room
    omega
  have refs : l.after.lookupRefs < 2 ^ w := (Nat.le_add_right ..).trans_lt ids
  have rows : l.after.lookupRows < 2 ^ w := (Nat.le_add_right ..).trans_lt refs
  have bound : 2 ^ digits < 2 ^ w := (Nat.le_add_left ..).trans_lt (deck_room l room)
  have width : digits < 2 ^ w := Nat.lt_two_pow_self.trans bound
  have vertex : Fintype.card (Vertex (l.cube.n + 1)) < 2 ^ w :=
    (Nat.le_pow_clog (by decide) _).trans_lt ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.clog 2 (Fintype.card (Vertex (l.cube.n + 1))) ≤ digits by
        unfold argumentWidth
        omega)).trans_lt bound)
  exact ⟨read_field l frame raw team subtotal mem old 14 rfl rows,
    read_field l frame raw team subtotal mem old 40 rfl ids,
    read_field l frame raw team subtotal mem old 49 rfl refs,
    read_field l frame raw team subtotal mem old 52 (Nat.mod_mod ..) width,
    read_field l frame raw team subtotal mem old 53 (Nat.mod_mod ..) vertex⟩

/-- The same extension supplies the four input pointers used by the native
constant installer for the fixed field deck. -/
theorem Layout.constantFields_at_boot (template : Frame) (frame raw team subtotal : ℕ)
    (mem : Memory w) (old : Fin 81 → Word w) (room : l.after.packed ≤ 2 ^ w) :
    CubeConstants.Fields
      (CubeConstants.inArena template l.cube.stop l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s)
      frame idBase
      (readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))) := by
  have deck := deck_room l room
  have base : idBase < 2 ^ w := (Nat.le_add_right ..).trans_lt deck
  have lo : l.cube.stop + 2 ≤ idBase := Nat.le_add_right ..
  dsimp only [CubeConstants.Fields, CubeConstants.inArena]
  exact ⟨read_field l frame raw team subtotal mem old 50 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 51 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 48 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 16 (Nat.mod_mod ..) base⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteReject

/-! # Zero field contribution when the shared routing words cannot be decoded

A shared route may return before any team runs the private owned-group
instructions. Every complete family of subsequent returns must reproduce
a genuine checked declaration and the exact received shared rows. If this
pair is absent, at least one team's sum over owned-group returns is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical

variable {Team : Type*} [Fintype Team] {n b h K s w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry n b h K s → F) (length : ℕ) (codec : Cells.Codec) (prep : Code)
variable (pub : Team → Arg → Word w) (regs : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "head" => CubeTriple.installGroups table
local notation "whole" => Code.seq (openCells table) (Code.seq prep privateReturns)

/-- If the actual private prefixes cannot all return, one of the local
bounded sums has no terms. This applies for every choice of residual clocks. -/
theorem zero_of_no_tuple (empty : ((u : Team) → Evaluator.Returns head (pub u) mac (regs u) (mem u)) → False) :
    (∏ u, boundedWeight (pub u) lib ret fuel whole (regs u) (mem u) (ticks u) burst clock) = 0 := by
  have miss : ¬ ∀ u, Nonempty (Evaluator.Returns head (pub u) mac (regs u) (mem u)) :=
    fun complete => empty (fun u => Classical.choice (complete u))
  obtain ⟨u,none⟩ := not_forall.mp miss
  apply Finset.prod_eq_zero (Finset.mem_univ u)
  rw [group_sum_stage table length codec prep (pub u) (regs u) (mem u) (ticks u) burst clock]
  exact Finset.sum_eq_zero (fun p _ => (none ⟨p.val⟩).elim)

end FiniteEvaluator.OwnedContinuation

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open TeamRows FiniteEvaluator RoutingISA TeamContraction VPVNP.BurstRAM
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (header profile cells cables maxRows stride : ℕ)
local notation "ar" => planArena L R header profile cells cables maxRows stride
variable (decl : LengthDeclaration L.dimension L.alphabet) (group : Fin L.alphabet → Fin (R+1))
variable (shared : Symbols L.alphabet → List Bool)

omit [Fintype F] in
/-- The declaration and shared words read by a genuine complete joint family
belong to the exact finite received class of the selected field network. -/
theorem observed_received (family : TeamRows.Returns (Fin (R+1)) ar w)
    {q : NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)}
    (actual : ObservedOwned ar decl group family (V.owners R) shared q) :
    (decl,shared) ∈ Set.range (V.receivedWords R) := by
  let z := Assignment.Routed.wordsEquiv (V.owners R) L.bitWidth L.supply q
  have all := (Assignment.Routed.realizes_iff (V.owners R) Fin.valEmbedding (family.layout ar Fin.valEmbedding decl)
    (fun _ => (ar).header.packetBase) (fun _ => (ar).singleBank) (fun _ => rfl) (fun _ => rfl) q (family.observed ar decl shared)).mp actual.observed
  exact ⟨z,congrArg (fun z => (z.declaration,z.shared)) all⟩

variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (length : ℕ) (codec : Cells.Codec) (prep : Code)
variable (pub : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
variable (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "head" => CubeTriple.installGroups table
local notation "whole" => Code.seq (openCells table) (Code.seq prep privateReturns)

/-- A fixed physical broadcast absent from the received public fibers has
zero weight. The reconstructed histories supply both their observed words
and their actual decoded assignments. -/
theorem invalid_received_zero
    (recover : ((u : Fin (R+1)) → Evaluator.Returns head (pub u) mac (regs u) (mem u)) →
      ∃ family : TeamRows.Returns (Fin (R+1)) ar w, ∃ q, ObservedOwned ar decl group family (V.owners R) shared q)
    (invalid : (decl,shared) ∉ Set.range (V.receivedWords R)) :
    (∏ u, boundedWeight (pub u) lib ret fuel whole (regs u) (mem u) (ticks u) burst clock)=0 := by
  apply OwnedContinuation.zero_of_no_tuple table length codec prep pub regs mem ticks burst clock
  intro paths
  obtain ⟨family,q,observed⟩ := recover paths
  exact invalid (V.observed_received R header profile cells cables maxRows stride decl group shared family observed)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorOwnedSources

/-! # Source words for the returned owned-cell evaluator

The opening uses the actual task, report, and supplemental regions. The
native row sources below identify the cell packet, the supplied end bits,
and the scalar stream that is shared by the validator and scalar routines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped Classical BigOperators

variable {w n b h K s : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The authenticated opening, report, and task tables of one physical team. -/
structure Opening (pub : Arg → Word w) (mem : Memory w) (Y : CubePacket.Inputs n b h K s F) where
  /-- The physical pin tests, cell copies and bundle-control writer. -/
  stage : OpenSuffix.Inputs
  /-- Addresses of the received packet, cell and selector banks. -/
  arena : CubeArena.Layout
  /-- The task allocation following the fragment and fixed-field storage. -/
  reserved : DiagonalTallyAllocation.BeforeTasks
  /-- Exclusive end of the constant field table. -/
  deckEnd : ℕ
  /-- Pointers to the report rows and subtotal counters. -/
  report : Reports.Layout
  /-- Owned report rows in native visit order. -/
  rows : List Reports.Row
  /-- Shared call table and local task source pointers. -/
  tasks : TypedTaskBuilder.Layout
  /-- The supplemental row metadata for each owned ordinal. -/
  supp : ℕ → Batch.Cell
  /-- Number of supplemental cells physically visited. -/
  count : ℕ
  /-- Base of the four-word supplemental controls. -/
  controls : ℕ
  ready : OpenSuffix.Ready stage (pub 0).val (readings mem) w
  openPlace : OpenSuffix.Placement stage arena reserved (pub 0).val (readings mem)
  writePlace : TaskReadback.Placement pub Y report rows tasks supp count arena.header.packetBase arena.cellBank arena.stop deckEnd
  gap : deckEnd ≤ reserved.start
  source : ∀ out : Memory w, readings out=stage.image (pub 0).val (readings mem) →
    TaskReadback.Setup pub out report rows tasks supp count controls
  scalarCount : report.scalars=Fintype.card F

private theorem written_congr (middle : Memory w) (a b : ℕ → Batch.Cell) {count : ℕ}
    (same : ∀ i < count, a i=b i) : Batch.written middle a count=Batch.written middle b count := by
  induction count with
  | zero => rfl
  | succ i ih => rw [Batch.written,Batch.written,same i i.lt_succ_self,ih (fun j hj => same j (hj.trans i.lt_succ_self))]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  {pub : Arg → Word w} {mem : Memory w} {Y : CubePacket.Inputs n b h K s F} (A : Opening pub mem Y)
  (order : Fin A.rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  {Orig : Type} (codec : Cells.Codec) (raw : ℕ → ℕ) (c : TaskReadback.Matrices F A.report.digits A.rows)
  (X : Cells.Inputs F) (owned : ℕ → Batch.Owned Orig)

/-- The genuine geometry and delivered logical bits at the image before the
supplemental splice. The field scanner's physical reports are read from the
same real task bank. -/
structure PacketSources (out : Memory w) (length : ℕ) : Prop where
  prepared : Cells.Prepared X pub out length codec
  cube : CubePacket.Sources Y X.layout
  /-- Owned report rows in native visit order. -/
  rows : Merged.RowInputs V R bank z u A.report.digits A.rows order X c
  layout : X.layout=A.tasks
  publicMem : X.publicMem=raw
  /-- Number of supplemental cells physically visited. -/
  count : A.count=X.count
  same : ∀ i < A.count, A.supp i=(owned i).cell
  apart : Reports.MetaOutside X.layout X.count owned

/-- Numerical field weight of these physically delivered rows, from their
actual decoded directories, their endpoint bits, and their scalar stream. -/
theorem PacketSources.host_rows {out middle : Memory w} {length : ℕ}
    (H : PacketSources V R bank z u A order codec raw c X owned out length)
    (published : readings middle=A.tasks.published raw) (splice : out=Batch.written middle A.supp A.count) :
    X.hostFactor pub out=∏ i, Merged.rowScore V R bank z u A.report.digits A.rows order i (c i) := by
  have post := splice.trans (written_congr middle _ _ H.same)
  rw [H.count] at post
  refine (congrArg (X.hostFactor pub) post).trans ?_
  exact Merged.hostFactor_rowScore_for V R bank z u A.report.digits A.rows order X c H.rows codec pub middle owned
    (by rw [H.layout,H.publicMem]; exact published) H.apart (post ▸ H.prepared)

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end
