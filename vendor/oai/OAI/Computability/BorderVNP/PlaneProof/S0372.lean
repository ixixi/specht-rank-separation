module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0312
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0363
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0316
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0294

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBottomRetainedReports

/-! # Physical offsets and retained prefixes of bottom report operands

The supplemental equalities have one translated base for the staged reports
and another for the compact cursor. The old site's private bits retain their
addresses through every shortening layer. Final placement appends incoming
words and puts the whole site at its real prefix within the cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse Inherited

private theorem links_shift (off base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    (links base stride copies cursor ps).map (fun r => r.shift off) =
      links (off+base) stride copies (off+cursor) ps := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨tag,k⟩
    simp only [links,List.map_cons]
    rw [ih]
    simp only [Record.shift,stagedPort,usePort,Port.shift,Nat.add_assoc]

/-- Relocating a complete supplemental block shifts both bank addresses and
preserves all strided copy/width fields and the final zero-padding command. -/
theorem reportRows_shift (off base orig cap copies cursor : ℕ) (fs : List Factor) :
    (reportRows base orig cap copies cursor fs).map (fun r => r.shift off) =
      reportRows (off+base) orig cap copies (off+cursor) fs := by
  simp only [reportRows,List.map_append,links_shift,List.map_cons,List.map_nil]
  simp only [padding,Record.shift,stagedPort,Port.shift,Nat.add_assoc]

/-- The actual translated supplemental block checks the original private
coordinates against the translated bank, including the unused suffix. -/
theorem reportRows_valid_shift (bank : ℕ → Bool) (boxes : List (List Factor))
    (off base orig cap copies cursor : ℕ) (fs : List Factor) :
    (∀ r ∈ reportRows (off+base) orig cap copies (off+cursor) fs,r.Valid boxes bank) ↔
      ∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes (fun k => bank (off+k)) := by
  rw [← reportRows_shift]
  simp only [List.forall_mem_map,Record.valid_shift]

/-- Source-major name lookup commutes with a translated use cursor. -/
theorem namedAt_shift (bank : ℕ → Bool) (use : Port → Bool) (off copies copy cursor : ℕ) (ps : List (Port × ℕ)) :
    NamedAt bank use copies copy (off+cursor) ps ↔
      NamedAt (fun k => bank (off+k)) use copies copy cursor ps := by
  rw [namedAt_iff,namedAt_iff]
  simp only [Nat.add_assoc]

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_left)

/-- The original complete work tape is read unchanged from any intrinsic
retained bank; input staging added at later cuts lies after that tape. -/
theorem complete_read {a s : Site} (p : a.Retention s) (x : Fin s.incoming → Bool)
    (g : Fin a.work → Bool) (k : ℕ) (hk : k < a.work) :
    bits (p.complete x g) x k = bits g (p.readInput x) k :=
  (bits_left (p.complete x g) x (Fin.castLE p.work_le ⟨k,hk⟩)).trans
    ((p.complete_prefix x g ⟨k,hk⟩).trans (bits_left g (p.readInput x) ⟨k,hk⟩).symm)

private theorem copyLane_lt {copies stride : ℕ} (i : Fin copies) (k : Fin stride) :
    i.val*stride+k.val < copies*stride := by
  have h := Nat.mul_le_mul_right stride i.isLt
  rw [Nat.succ_mul] at h
  have := k.isLt
  omega

/-- For a passing physical site, simultaneously recover a passing birth tape
and every selected/staged relative lane of every original copy. -/
theorem accepted_copy_reads {a s : Site} (p : a.Retention s) (loc : a.Local)
    (x : Fin s.incoming → Bool) (raw : Fin s.work → Bool) (obs : List (Bool × Option ℕ))
    (ok : s.observe (bits raw x) = some obs) (copies stride : ℕ) (room : copies*stride ≤ a.work) :
    ∃ g : Fin a.work → Bool, a.observe (bits g (p.readInput x)) = some obs ∧ p.complete x g = raw ∧
      ∀ (i : Fin copies) (k : Fin stride), bits raw x (i.val*stride+k.val) =
        bits g (p.readInput x) (i.val*stride+k.val) := by
  obtain ⟨g,hg,eq⟩ := (p.observe_iff loc x obs raw).mp ok
  refine ⟨g,hg,eq,?_⟩
  intro i k
  rw [← eq]
  exact complete_read p x g _ ((copyLane_lt i k).trans_le room)

end Packing.BottomReports

namespace Packing.Inherited.Placement

open Crossing CellSparse CellAddresses BottomReports
open CellMacro
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0345 (sizes off capacity region read_prefix off_fits)
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {ext : P → ℕ} (N : Network D P ext)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site) (hs : ∀ v,(state v).incoming = incoming N v)
    (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (work : Work N cell c state)

local notation "installed₀" => install N cell c siteID edgeID portID state hs g x work
local notation "bank₀" => bank N cell c (Site.size ∘ state) g installed₀ x

/-- Read any private retained lane from the actual merged cell, with an
arbitrary supplemental bit suffix after the supplied inputs. -/
theorem installed_work_at (v : {v : N.Site // cell v = c}) (k : Fin (state v.val).work) (tail : List Bool) :
    lookup (bank₀++tail) (siteBase N cell c siteID (fun u => (state u).size) v+k.val) = work v k := by
  let j : Fin (state v.val).size := k.castAdd (state v.val).incoming
  have bound := (Nat.add_lt_add_left j.isLt (off N cell c siteID state v)).trans_le
    (off_fits N cell c siteID state v)
  have pre := read_prefix N cell c state g installed₀ x tail _ bound
  apply pre.trans
  apply (site_at N cell c (fun u => (state u).size) siteID g installed₀ x v j).trans
  have read := congrFun (read_install N cell c siteID edgeID portID state hs g x work v) j
  exact read.trans (Fin.append_left ..)

/-- The physical cell address of any original selected or staged bit after
installation reads exactly the same birth work bit, at its old relative address. -/
theorem installed_birth_at (v : {v : N.Site // cell v = c}) {a : Site} (p : a.Retention (state v.val))
    (input : Fin (state v.val).incoming → Bool) (birth : Fin a.work → Bool)
    (completed : work v = p.complete input birth) (k : Fin a.work) (tail : List Bool) :
    lookup (bank₀++tail) (siteBase N cell c siteID (fun u => (state u).size) v+k.val) = birth k := by
  apply (installed_work_at N cell c siteID edgeID portID state hs g x work v (k.castLE p.work_le) tail).trans
  rw [completed]
  exact p.complete_prefix input birth k

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_left)

/-- A passing staged birth row and the actual supplemental equality force the
final compact use, final staged bit and final selected fine wire to equal the
same original private bit. The compact cursor can lie anywhere in the owning
cell's report area, independently of the retained site's work base. -/
theorem installed_selected_report (v : {v : N.Site // cell v = c}) {a : Site}
    (p : a.Retention (state v.val)) (input : Fin (state v.val).incoming → Bool) (birth : Fin a.work → Bool)
    (completed : work v = p.complete input birth) (original : List Factor) (orig cap copies cursor : ℕ)
    (room : copies*bottomStride orig cap ≤ a.work) (marksFit : count original ≤ cap)
    (i : Fin copies) (r : Fin (count original)) (tail : List Bool) (boxes : List (List Factor))
    (wireFits : (selectedWires original)[r.val]'(by simpa only [selectedWires_length] using r.isLt) < bottomStride orig cap)
    (stagePass : ∀ f ∈ stage orig original, (f.observe (bits birth (p.readInput input))
      (i.val*bottomStride orig cap) i.val).isSome = true)
    (suppPass : ∀ row ∈ reportRows (siteBase N cell c siteID (fun u => (state u).size) v)
      orig cap copies cursor original, row.Valid boxes (lookup (bank₀++tail))) :
    let off := siteBase N cell c siteID (fun u => (state u).size) v
    let bank := lookup (bank₀++tail)
    let stride := bottomStride orig cap
    let wire := (selectedWires original)[r.val]'(by simpa only [selectedWires_length] using r.isLt)
    bank (cursor+r.val*copies+i.val) = bits birth (p.readInput input) (i.val*stride+wire) ∧
      bank (off+i.val*stride+orig+r.val) = bank (off+i.val*stride+wire) := by
  intro off bank stride wire
  have hr : orig+r.val < stride := by
    have h := r.isLt
    dsimp only [stride,bottomStride]
    omega
  have lane (k : Fin stride) : bank (off+i.val*stride+k.val) =
      bits birth (p.readInput input) (i.val*stride+k.val) := by
    let t : Fin a.work := ⟨i.val*stride+k.val,(BottomReports.copyLane_lt i k).trans_le room⟩
    rw [Nat.add_assoc]
    exact (installed_birth_at N cell c siteID edgeID portID state hs g x work v p input birth completed t tail).trans
      (bits_left birth (p.readInput input) t).symm
  have staged := lane ⟨orig+r.val,hr⟩
  have selected := lane ⟨wire,wireFits⟩
  have originalEq := ((stage_pass (bits birth (p.readInput input)) _ i.val orig original).mp stagePass).2 r
  have eq : bank (off+i.val*stride+orig+r.val) = bits birth (p.readInput input) (i.val*stride+wire) := by
    rw [Nat.add_assoc (off+i.val*stride)]
    apply staged.trans
    simpa only [Nat.add_assoc] using originalEq
  have linked := (reportRows_valid bank boxes off orig cap copies cursor original marksFit).mp suppPass
    i.val i.isLt r.val (r.isLt.trans_le marksFit)
  rw [stageValue,ite_eq_left r.isLt] at linked
  exact ⟨linked.symm.trans eq,eq.trans selected.symm⟩

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomWeightedFiber

/-! # Observation fibers of unlinked weighted original boxes

The positive native observation sequence has one physical work assignment for
each passing fine-wire tuple. The equivalence exposes the exact canonical
completion and its prescribed selected bits at all physical copy offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0345 (checked_lane)

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)
variable (copies capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "s" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules capFine capReport hf hc
local notation "state" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules copies capFine capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v copies
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies
local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

variable (input : Fin (incoming (BottomRepeat.wide
  (grouped (src := src) (dst := dst) (H := H) N cell position width owner) copies) v) → Bool)

set_option maxHeartbeats 450000 in
/-- Passing original guesses are precisely the inputs yielding the actual positive
native observation sequence. The inverse decodes just the fine-wire prefix of
each original copy. -/
noncomputable def weightedFiberEquiv :
    {g : Fin copies → Fin (guessedSize N cell v) → Bool //
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (g i) (fine₀ input i)} ≃
      (state).Fiber input (List.replicate (copies*(box).length) (false,none)) := by
  let uses (g : Fin copies → Fin (s).guessed → Bool) (i : Fin copies) := select₀ (g i) (fine₀ input i)
  let E := (s).dynamicGuessEquiv copies (fine₀ input) (slice₀ input) uses
  let ok := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v rules copies capFine capReport hf hc input
  have decode (g : Fin copies → Fin (s).guessed → Bool) :
      (s).decodeWork copies (E g).val = g :=
    (s).decode_checked copies (fine₀ input) (slice₀ input) (uses g) g
  have passing (w : (state).Fiber input (List.replicate (copies*(box).length) (false,none))) :
      (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses w.val ∧
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ ((s).decodeWork copies w.val i) (fine₀ input i) := by
    apply (ok w.val).mp
    exact congrArg Option.isSome w.property
  refine ⟨fun g => ⟨(E g.val).val,?_⟩,fun w => ⟨(s).decodeWork copies w.val,(passing w).2⟩,
    fun g => Subtype.ext (decode g.val),?_⟩
  · apply weighted_observations N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
    apply (ok (E g.val).val).mpr
    exact ⟨(E g.val).property,g.property.1,fun i =>
      (congrArg (fun h => pass₀ (h i) (fine₀ input i)) (decode g.val)).mpr (g.property.2 i)⟩
  · intro w
    apply Subtype.ext
    let good := (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses
    let w' : {work // good work} := ⟨w.val,(passing w).1⟩
    exact congrArg (fun q : {work // good work} => q.val) (E.apply_symm_apply w')

set_option maxHeartbeats 450000 in
/-- Every represented private work bit belongs to the actual one-copy completion
of its fine guesses, the packed input and the selected report values. -/
theorem weightedFiber_lane (g : {g : Fin copies → Fin (guessedSize N cell v) → Bool //
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (g i) (fine₀ input i)})
    (i : Fin copies) (k : Fin (s).stride) :
    ((weightedFiberEquiv N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      rules copies capFine capReport hf hc input g).val) (finProdFinEquiv (i,k)) =
      (s).complete (g.val i) (fine₀ input i) (slice₀ input i) (select₀ (g.val i) (fine₀ input i)) k :=
  checked_lane (s) copies (fine₀ input) (slice₀ input) (fun i => select₀ (g.val i) (fine₀ input i)) g.val i k

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridCompactRead

/-! # Native repeated bottom-bank addresses read the actual conditioned seed factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses Diagonal.CellEntries Inherited BottomGridBank
open scoped Classical
variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
    (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
    (pack : (N.cellNetwork cell position).ChannelPacking src dst H) (hidden : ∀ i, N.InsideAssignment cell i)
    (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
    (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
    {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (c : C)
local notation "G" => grouped (H := H) (src := src) (dst := dst) N cell position width owner

omit [Fintype Q] in
/-- The guarded one-copy test in the native compact fine bank checks precisely
the Boolean base factors on the chosen hidden and exposed grid words. -/
theorem finePass_cellRead (rules : ∀ v, Rule N v) (a x) :
    finePass N cell edgeID portID c (fun v => rules v.val)
      ((guessedWords N cell c edgeID).symm (hidden c))
      ((suppliedWords N cell c edgeID portID).symm (publicWords cell position pack c a x)) ↔
      ∀ v, cellRead cell position hidden pack (baseTable rules) c v a x = true := by
  let bits := physicalBits cell position hidden pack edgeID portID c a x
  let bank (j : ℕ) := if h : j < stride N cell c then bits ⟨j,h⟩ else false
  have hb (i : Fin (stride N cell c)) : bank (0+i.val) = bits i := by simp [bank,i.isLt]
  apply forall_congr'
  intro v
  let baseRules (v : N.Site) : Rule N v := .truth (rules v).base
  have hr := accepts_cellRead cell position hidden pack edgeID portID baseRules c v a x bank 0 0 hb
  change (rules v.val).base (fun l => bits (GridBoxes.lane N cell c edgeID portID v l)) = true ↔ _
  change (rules v.val).base (fun l => bank (0+(GridBoxes.lane N cell c edgeID portID v l).val)) =
    cellRead cell position hidden pack (baseTable rules) c v a x at hr
  simp only [hb] at hr
  exact (congrArg (· = true) hr).to_iff

/-- The grouped word's true argument lane is read at each exposed fine input. -/
abbrev argumentWords (x : ∀ p : {p : A // owner p = c}, Fin (width p.val) → Bool)
    (p : {p : P // cell (N.attach p) = c}) (_ : Fin 1) : Bool :=
  x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2

/-- On an actual one-copy grouped input, the fine address lookup is exactly
the inverse of the compact supplied-word encoding. -/
theorem supplied_pull (a : Incident G c → Fin H → Bool) (x : ∀ p : Attached G c, Fin (width p.val) → Bool) :
    (fun k => inputWords G channelID groupID c a x
      (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID c k)) =
    (suppliedWords N cell c edgeID portID).symm
      (publicWords cell position pack c a (argumentWords N cell width owner lane aligned c x)) := by
  apply (suppliedWords N cell c edgeID portID).injective
  rw [Equiv.apply_symm_apply]
  funext u k
  change inputWords G channelID groupID c a x
    (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID c
      (suppliedOrdinal N cell c edgeID portID u k)) = _
  rw [publicIndex_supplied]
  cases u with
  | inl e => exact inputWords_wire G channelID groupID c a x _ _
  | inr p => exact inputWords_port G channelID groupID c a x _ _

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0354 (slice_words)

/-- Each copy of the real wide grouped input reads the true compact boundary
vector of its own seed-grid term. -/
theorem copy_supplied_pull (copies : ℕ) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G copies) c → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) c, Fin (copies*width p.val) → Bool) :
    scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID c copies
      (inputWords (BottomRepeat.wide G copies) channelID groupID c a x) i =
    (suppliedWords N cell c edgeID portID).symm (publicWords cell position pack c
      (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N cell width owner lane aligned c
        (fun p k => x p (finProdFinEquiv (i,k))))) := by
  unfold scalarFine
  rw [slice_words]
  exact supplied_pull N cell position pack width owner lane aligned edgeID portID channelID groupID c _ _

omit [Fintype P] in
/-- The public grouped padding check sees the original unused directed cable
lanes of the copy and tests each at its true address. -/
theorem copy_publicPad (copies : ℕ) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G copies) c → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) c, Fin (copies*width p.val) → Bool) :
    publicPad N cell position pack width owner channelID groupID c
      (scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID c copies
        (inputWords (BottomRepeat.wide G copies) channelID groupID c a x) i) ↔
      padOK pack c (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N cell width owner lane aligned c
        (fun p k => x p (finProdFinEquiv (i,k)))) := by
  rw [slice_words]
  simp only [publicPad,padOK,inputWords_wire]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteBottomPaidDictionary

/-! # One field dictionary for original and paid factors in a physical history

Fine rows and paid factors use their true field-element codes. Equal
scalars share one tally position. The one dictionary used by the finite
field processor realizes the initial programs and all later paid births.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing Shortening Inherited BottomGridBank
open scoped Classical

variable (F : Type*) [Field F] [Fintype F] {E : Type*}

/-- The real finite tally slot for a paid identity entry. Equal field values
use the same position throughout the history. -/
noncomputable def scalarPaidCode (paid : E → F) (t : E) : ℕ := (Fintype.equivFin F (paid t)).val

/-- The finite scanner's dictionary returns the true paid value. -/
theorem scalarPaidCode_value (paid : E → F) (t : E) : scalarValue F (scalarPaidCode F paid t) = paid t :=
  scalarValue_code (paid t)

omit [Field F] in
/-- Every paid table row lies inside the actual field processor's report vector. -/
theorem scalarPaidCode_lt (paid : E → F) (t : E) : scalarPaidCode F paid t < Fintype.card F :=
  (Fintype.equivFin F (paid t)).isLt

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa)
variable (T : N.Tables F) (copies capFine : ℕ) (fit : ∀ v, GridBoxes.stride N cell v ≤ capFine)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "birth" => finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID

/-- The genuine bottom pack at the input of a normalized history. -/
noncomputable abbrev bottomPack : Pack D A (fun a => copies*width a) F :=
  ⟨BottomRepeat.wide G copies,repeatedTable N cell position pack width owner lane aligned T copies⟩

/-- The private lineages begin at the actual sparse field directories and
carry their concrete incidence sizes. -/
noncomputable def bottomPrograms : Site.Programs (BottomRepeat.wide G copies) :=
  fun v => Site.Lineage.start (birth v T copies capFine (fit v)) rfl

/-- Every bottom lineage satisfies the joint field invariant used by the
stage installation theorem, with all original and paid codes realized. -/
theorem bottomPrograms_models :
    Site.Programs.FieldModels (bottomPack F N cell position pack width owner lane aligned T copies)
      channelID groupID (bottomPrograms F N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID T copies capFine fit) (scalarValue F) := fun v =>
  ⟨finiteBorn_local N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v T copies capFine (fit v),
    finiteBorn_models N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v T copies capFine (fit v)⟩

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedBornCompilerFields

/-! # Compiler fields of the physical prewired batch at the initial history

Every emitted seed uses its selected Boolean verifier, actual Cayley cables
and grouped external lanes. The published one-copy box capacity bounds every
relative field independently of the number of copies or the global ID range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
    {K : Type*} [Field K] {b : ℕ} (e : PaidIdentity K D b)

/-- Equality of the finite deck positions used in the prewired batch's physical bank. -/
noncomputable local instance seedFieldsDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "V₀" => GridHosts.tileCount q depth
local notation3 "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation3 "S₀" => seedSiteCapacity n r q depth
local notation3 "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation3 "rules₀" => fun v => W.routedRules position (sidecarReport code) (Subtype.val v)

set_option maxHeartbeats 2000000 in
/-- The genuine initial program satisfies the complete compiler invariant at any
relative scale containing its eight-row Boolean tables and public one-copy
capacity. Its private input includes the actual report suffix and every zero row. -/
theorem seedBorn_compilerFields (copies V U : ℕ) (h8 : 8 ≤ V) (room : K₀ ≤ V) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).CompilerFields e V U := by
  have tri := W.routedFine_trivalent position
  have extent := W.seedBorn_room position c
  have relative : 3*S₀ + incoming (W.seedGrouped position) c + S₀ ≤ V :=
    ((Nat.le_add_left _ _).trans extent).trans room
  refine ⟨born_compilerRows (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀ e tri,?_⟩
  exact born_splitFields (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀ V U
    (fun v => ((W.routedFine position).lane_count_le tri.1 v).trans (tri.2 v)) h8
    (W.seed_stride_le position c) (W.seed_sites_le position c) relative

/-- The published seed capacity, enlarged only to accommodate an eight-entry
gate, gives the invariant without a field-size assumption on the caller. -/
theorem seedBorn_compilerFields_canonical (copies U : ℕ) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).CompilerFields e (max 8 K₀) U :=
  W.seedBorn_compilerFields position code siteID edgeID portID channelID groupID c e copies (max 8 K₀) U
    (le_max_left ..) (le_max_right ..)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedSignFree

/-! # The initial physical verifier batch stores only positive factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- All private factors emitted by the prewired original seed bank at a genuine
Cayley cell, for any copy count, have a positive local observation. -/
theorem seedBorn_signFree (copies : ℕ) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).SignFree := by
  apply born_signFree

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnFieldSchema

/-! # Exterior sewing preserves the site's private compiler formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing CellSparse Inherited

/-- Relative factor addresses at every true birth are retained verbatim. -/
theorem stage_relativeBoxes (s : Site) (n : ℕ) (runs : List Interval) (relative : s.RelativeBoxes) :
    (stage s n runs).RelativeBoxes := relative

/-- Every newly appended zero or equality interval meets the existing row
and profile-width schema, without adding any box reference. -/
theorem stage_schema (s : Site) (n : ℕ) (runs : List Interval) (schema : s.Schema) :
    (stage s n runs).Schema := by
  intro r hr
  rw [stage_rows] at hr
  rcases List.mem_append.mp hr with old | extra
  · exact schema r old
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp extra
    cases h : p.source <;> simp only [Interval.record,h] <;> exact ⟨trivial,trivial⟩

/-- The longest new exterior staging row is one nine-word equality.
All prior row/table/code/relative-address bounds therefore continue
to hold on the complete exterior-sewn compiler input. -/
theorem stage_compilerFields {D m : ℕ} {F : Type*} [Field F] (e : PaidIdentity F D m)
    (s : Site) (n : ℕ) (runs : List Interval) (L U : ℕ) (before : s.CompilerFields e L U) :
    (stage s n runs).CompilerFields e L U := by
  refine ⟨⟨stage_schema s n runs before.1.1,?_,before.1.2.2⟩,before.2⟩
  intro r hr
  rw [stage_rows] at hr
  rcases List.mem_append.mp hr with old | extra
  · exact before.1.2.1 r old
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp extra
    cases h : p.source with
    | none =>
      rw [Interval.record,h]
      change 6 ≤ 16*(e.count+1)
      omega
    | some j =>
      rw [Interval.record,h]
      change 9 ≤ 16*(e.count+1)
      omega

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalPassGuard

/-! # Native zero-padding and original site checks for a physical cube path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries
open scoped Classical BigOperators

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} {Param Gadget : Type*}
    [Fintype Cell] [DecidableEq Cell] (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
    (ports : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- The two real endpoint pins on all padded physical slots, including
every unused slot of the common packet capacity. -/
def Path.Pins (a : Path N cell n d blocks b h K s) : Prop :=
  ∀ i ∉ Set.range slot, readEnd a.2.1 a.2.2.1 false i = false ∧ readEnd a.2.1 a.2.2.1 true i = false

/-- The physical path's tagged guard consists exactly of all native
padding pins and all original site checks. Each selected cube table
address is a passing scalar occurrence, irrespective of its field value. -/
theorem pathTag_nonzero_iff (a : Path N cell n d blocks b h K s) :
    pathTag N cell slot tags ports pos a ≠ 0 ↔ Path.Pins N cell slot a ∧
      ∀ v, tags v (pathEdges slot a v) (fun p => ports p.val) ≠ 0 := by
  unfold pathTag globalEntry
  have cubes : ∏ i, assignmentEntry (packetNetwork D b s (a.2.2.2.1 i))
      (packetTables (fun p => gadget (Param:=Param) (pos i p)) D (a.2.2.2.1 i))
      (a.2.2.2.2 i) (a.2.2.1 i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact WithZero.coe_ne_zero
  rw [mul_ne_zero_iff]
  refine (and_iff_left cubes).trans ?_
  unfold host
  split_ifs with pad
  · change (∏ c, ∏ v : {v : N.Site // cell v=c}, _) ≠ 0 ↔ _
    constructor
    · intro nz
      refine ⟨pad,fun v => ?_⟩
      have hc := Finset.prod_ne_zero_iff.mp nz (cell v) (Finset.mem_univ _)
      exact Finset.prod_ne_zero_iff.mp hc ⟨v,rfl⟩ (Finset.mem_univ _)
    · rintro ⟨_,sites⟩
      exact Finset.prod_ne_zero_iff.mpr fun c _ => Finset.prod_ne_zero_iff.mpr fun v _ => sites v.val
  · exact ⟨fun h => (h rfl).elim,fun h => (pad h.1).elim⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentCover

/-! # Exact coverage of the live literal and secondary-pin fragment pass

The compact delivery scan visits every genuinely used free lane. Its surviving
rows cover only these lanes: reserved private metadata, exterior-field gaps,
and the unused suffix of the last site block supply no fragment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses BorderVNP.Cube RoutingISA RoutingISA.SparseExterior
open scoped Classical

/-- Logical bit position in the final cell's supplied interval. -/
def Quad.atBit (q : Quad) (i : Fin q.width) : ℕ × ℕ := (q.cell,q.start+i.val)

variable {R r w link V g entries desc : ℕ}
local notation "D" => freeDirectory R r w link V g entries desc

/-- The third pass of the physical stream, after removing private descriptions. -/
def liveQuads (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ) :=
  (d.directory pp lp).filterMap (live supplied base)

private theorem cover_field (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) :
    ∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width,
      q.atBit i = laneAddress lp (freeLane hg room (fromField t p f j)) := by
  let a := freeLane hg room (fromField t p f j)
  let dest := lp (a.1.1.val*V+a.1.2.val)
  obtain ⟨row,member,e,he,_,_,_,_,hc,hs⟩ := freeLane_delivered hg room entries desc pp lp t p f j
  change row.cell = dest.1 at hc
  change row.slot+e = dest.2+a.2.val at hs
  have fits : dest.2+g ≤ supplied dest.1 := fit a.1
  have hslot : row.slot < supplied row.cell := by
    rw [hc]
    have := a.2.isLt
    omega
  let q : Quad := ⟨row.cell,row.slot,base row.cell+row.slot,row.width⟩
  have accepted : live supplied base row = some q := ite_eq_left ⟨hslot,Nat.zero_lt_of_lt he⟩
  exact ⟨q,List.mem_filterMap.mpr ⟨row,member,accepted⟩,⟨e,he⟩,Prod.ext hc hs⟩

/-- The compact scan contains a fragment for every original surviving argument. -/
theorem cover_free (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (z : FreePort R r w) :
    ∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width,
      q.atBit i = laneAddress lp (freeLane hg room z) := by
  rcases z with ⟨t,p,j|j⟩
  · exact cover_field hg room pp lp supplied base fit t p 0 j
  · exact cover_field hg room pp lp supplied base fit t p 1 j

/-- An address is emitted by the populated delivery pass exactly when it is
the address of a surviving literal or pin bit. -/
theorem liveQuads_atBit_iff (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (y : ℕ × ℕ) :
    (∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width, q.atBit i = y) ↔
      ∃ z : FreePort R r w, laneAddress lp (freeLane hg room z) = y := by
  constructor
  · rintro ⟨q,hq,i,rfl⟩
    obtain ⟨row,member,accepted⟩ := List.mem_filterMap.mp hq
    obtain ⟨index,hi,hrow,_⟩ := ((D).mem_directory_iff pp lp row).mp member
    let n : Fin (D).candidates := ⟨index,hi⟩
    have eq : (D).row pp lp n = row := hrow
    have h := retained_live_candidate D pp lp supplied base privateAfter n (eq ▸ accepted)
    obtain ⟨t,p,f,k,_,source⟩ := h
    obtain rfl := (eq.symm.trans source)
    unfold live at accepted
    split at accepted
    · obtain rfl := Option.some.inj accepted
      obtain ⟨j,_,pos⟩ := live_row_lane (entries := entries) (desc := desc) hg room lp t p f k i
      exact ⟨fromField t p f j,pos.symm⟩
    · cases accepted
  · rintro ⟨z,rfl⟩
    exact cover_free hg room pp lp supplied base fit z

variable {dim C m n : ℕ} (N : Network dim (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)

/-- At the true live placement even a padded grouped word that shares a cell
with many other words has fragments precisely on the lanes in the free-port
embedding. -/
theorem liveQuads_lane_iff (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (place : LivePlacement N cell edgeID portID lp)
    (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c) (a : Σ _ : FreeBlock R V, Fin g) :
    (∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width, q.atBit i = laneAddress lp a) ↔
      ∃ z : FreePort R r w, freeLane hg room z = a := by
  rw [liveQuads_atBit_iff hg room pp lp supplied base privateAfter
    (live_base_fits N cell edgeID portID place supplied counts)]
  exact exists_congr fun z => (laneAddress_injective N cell edgeID portID place).eq_iff

/-- Specialization to the actual native private-table image. Its owner and slot words
supply the separation required by the filter. -/
theorem liveQuads_native_lane_iff {W : ℕ} (l : PrivatePlacement.Layout) (before after : ℕ → ℕ)
    (image : l.Image before l.entries after) (valid : l.Fits W before)
    (oldCell : Fin l.entries → Fin C)
    (owners : ∀ j : Fin l.entries, l.owner before j.val = (oldCell j).val)
    (stored : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize N cell c)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (place : LivePlacement N cell edgeID portID lp)
    (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c) (a : Σ _ : FreeBlock R V, Fin g) :
    (∃ q ∈ liveQuads (freeDirectory R r w link V g l.entries l.desc) (ISA.placement after l.raw) lp supplied base,
      ∃ i : Fin q.width, q.atBit i = laneAddress lp a) ↔ ∃ z : FreePort R r w, freeLane hg room z = a := by
  exact liveQuads_lane_iff N cell edgeID portID hg room _ lp supplied base
    (private_after_of_image l before after supplied image valid (fun j => by rw [owners j,stored,counts]))
    place counts a

/-- Every used free lane occurs in the stable per-cell span list extracted from
the full three-pass stream. Its fragment reads the addressed bit of the dense
received data at the cell's actual absolute bank pointer. -/
theorem spans_free_lane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (l : HostScatter.Layout) (m : ℕ → ℕ) (data : ℕ → ℕ → Bool) (z : FreePort R r w) :
    let pos := laneAddress lp (freeLane hg room z)
    ∃ s ∈ spans (stream l m supplied ((D).directory pp lp)) data pos.1, ∃ i : Fin s.bits.length,
      s.start+i.val = pos.2 ∧ s.source+i.val = m (l.cells+2*pos.1+1)+pos.2 ∧
      s.bits[i.val] = data pos.1 pos.2 := by
  intro pos
  let base := fun c => m (l.cells+2*c+1)
  obtain ⟨q,hq,i,he⟩ := cover_free (entries := entries) (desc := desc) hg room pp lp supplied base fit z
  change q.atBit i = pos at he
  have mem : q ∈ stream l m supplied ((D).directory pp lp) := List.mem_append_right _ hq
  have located := (stream_located l m supplied _ q mem).2
  have hc : q.cell = pos.1 := congrArg Prod.fst he
  have hs : q.start+i.val = pos.2 := congrArg Prod.snd he
  have len : (q.span data).bits.length = q.width := by simp [Quad.span]
  refine ⟨q.span data,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨mem,by simp [hc]⟩,rfl⟩,
    ⟨i.val,i.isLt.trans_eq len.symm⟩,hs,?_,?_⟩
  · change q.source+i.val = _
    rw [located,hc,Nat.add_assoc,hs]
  · simp [Quad.span,hc,hs]

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryChosenReservedGeometry

/-! # The chosen timed processor starts the gate-padded geometry circuit

The selected finite-ring reference packet carries the addresses of the history circuit.
The actual team literal installs its gate list, and the real boot prefix copies the trial
profile from the common exterior header. Every returning path of the pin and history
prefix is accounted for, including its private substituted bits, clock and emitted rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b gap : ℕ}
variable (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fits : active ≤ reserve)
variable (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool)
variable (gateCeiling : ℕ) (gateFit : (geometryTable history order fits emit x).size ≤ gateCeiling)
local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + gap
local notation "table" => reservedGeometryTable history order fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (D : Packing.Directory.Layout) (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

private theorem profilePaths_eq {w count size : ℕ} {body : Code} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w}
    {resident : (Fin count → Bool) → Memory w → Prop} {p q : Prop} {t t' d d' : ℕ} {f g : Fin size → ℕ}
    (run : ProfilePaths body count pub mac bank mem p t d f resident)
    (guard : p ↔ q) (clock : t=t') (base : d=d') (words : f=g) :
    ProfilePaths body count pub mac bank mem q t' d' g resident := by
  rw [← propext guard,← clock,← base,← words]
  exact run

include gateFit in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- On any exterior carrying this common broadcast, the native pin and geometry
reader returns exactly at the accepted padded words. The other wires are arbitrary. -/
theorem ChosenReader.profile_startupReservedCommonWith (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks gateCeiling reserve o b W))
      (Allocation.dest fresh reserve gateCeiling o b) (emittedWords history order fits emit x word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  intro T B p pub G exterior F f initial ok
  have size : (table).size=gateCeiling := (geometryTable history order fits emit x).reserve_size gateCeiling gateFit
  have endFits' : Allocation.stop fresh reserve (table).size o b W < 2^W := by rw [size]; exact endFits
  have run := reader.profile_startupTableCommonWith physical P S fit valuation entry totals old L table
    D boot bootBits strings word decl countBits extra claims length wire common u pin mac bank regions copies width endFits'
  obtain ⟨guard,rows⟩ := reserved_semantics history order fits emit x gateCeiling word
  change (GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true ↔ ok) at guard
  exact profilePaths_eq run guard
    (congrArg (fun k => jointBudget p.bits.length W+f.readTicks+2+
      ((pinSetup.slots+17*B.layout.count+1)+GeometryAdviceRate.ticks k reserve o b W)) size)
    (congrArg (fun k => Allocation.dest fresh reserve k o b) size) rows

include gateFit in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The complete startup, evaluation-mode dispatch, fresh substituted-index guess and guarded
history reader on the true joint signed site. The geometry is placed above the reserved
`gap` words, which accommodate the seven-word demand records. The statement starts with that site's genuine
RAM input image and accounts for every returning path of this evaluation prefix. -/
theorem ChosenReader.profile_startupReservedWith (length : (hdr).length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := JointHeader.exterior L hdr length payload
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks gateCeiling reserve o b W))
      (Allocation.dest fresh reserve gateCeiling o b) (emittedWords history order fits emit x word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  exact reader.profile_startupReservedCommonWith physical P S fit valuation entry totals old L history
    order fits emit x gateCeiling gateFit D boot bootBits strings word decl countBits extra claims length
    (JointHeader.exterior L hdr length payload) (JointHeader.exterior_header L hdr length payload)
    u pin mac bank regions copies width endFits

end Diagonal

end BorderVNP
end Computability
end OAI

end
