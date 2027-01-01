module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0444
public import OAI.Computability.BorderVNP.PlaneProof.S0477B
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0476
public import OAI.Computability.BorderVNP.PlaneProof.S0404B
public import OAI.Computability.BorderVNP.PlaneProof.S0284

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockControls

/-! # The owned and control prefix at one returning processor

The scheduling guard bounds the incidence and declared tails actually seen
by this team. Its native owned rows are charged using the received bits, and
the subsequent padding, cable scatter, bundle and control passes begin at
the same returned memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Physical TeamRowClock TeamRowSources Finset VPVNP.BurstRAM
open BorderVNP.FiniteEvaluator.OpenSuffix
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0443 (returning_test_cost)

/-- The owned loop consults the owner word only at a valid symbol ordinal. -/
theorem ownerTicks_congr (l : TeamRowPrepare.Layout) (owner other cost : ℕ → ℕ)
    (agree : ∀ u : Fin l.d, owner u.val=other u.val) : TeamRows.ticks l owner cost=TeamRows.ticks l other cost := by
  unfold TeamRows.ticks
  congr 2
  apply sum_congr rfl
  intro j hj
  let q : Fin (l.d*l.d) := ⟨j,mem_range.mp hj⟩
  have eq := agree q.divNat
  change owner (j/l.d)=other (j/l.d) at eq
  rw [eq]

variable {w r X width : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a : CubeArena.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration a.n a.header.d} {team : Fin (r+1)}
    {A : Type*} [Fintype A] {label : Fin a.cells → Label (a.n+1) a.header.d} {recv : A → Fin a.cells} {incoming : A → ℕ}
    {initial middle final : Memory w} {s u t : Bank w} {es fs : List (TeamRAM.Event w)}

set_option quotPrecheck false

local notation "head" => (pub 0).val
local notation "weights" => LocalRow.weightLayout a head D.1.val
local notation "teams" => LocalRow.teamLayout a r
local notation "owner" => (fun z : Fin a.header.d => assigned (a.ownerBase+z.val))
local notation "host" => HostScatter.Layout.fromFrame head (readings middle)
local notation "pad" => Padding.Layout.fromFrame head (readings middle)

/-- The two real returning fragments fit the local cube window, plus the
public six-word bundle and owned-control arrays. The source premises concern
only this processor's incoming intervals and the public schedule. -/
theorem ownedControls_charge (copies : 1 ≤ a.K) (room : a.ReplayRoom w head)
    (words : a.ScannerWords head team.val D.1.val owner (readings pub) (readings initial) D.2)
    (views : LocalReceived a head team.val D owner initial)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (positive : 0 < a.h*a.b) (alphabet : 0 < a.header.d)
    (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned) (used : ℕ → ℕ)
    (tail : Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) team.val pad (readings middle) used
      a.header.blocks a.b a.h a.K a.s)
    (site : (host).team=team.val) (cables : (host).ScheduledCables (readings middle) (a.header.blocks*(a.h*a.b)) D.1 owner)
    (H : Inputs) (ready : Ready H head (readings middle) w)
    (groups : Runs pub mac (TeamRows.ownedGroups a.n a.b a.h a.K a.s) s initial es u middle)
    (control : Runs pub mac code u middle fs t final) :
    traceCost es+traceCost fs ≤
      82*(host).count+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1)+
        (Packing.BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1)+
        (CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots) ∧
      readings final=H.image head (readings middle) := by
  let l := a.scanner head team.val D.1.val a.rowSelectorBits
  let role := TeamRows.physicalCostAt l a.header.blocks a.b a.h a.K a.s D.1
  have owned := rawOwnedGroups_of_words a head team.val D copies owner room words views groups
  change traceCost es ≤ 4+(TeamRows.ticks l (TeamRows.wordOwner owner) role+11) at owned
  have same := ownerTicks_congr l (TeamRows.wordOwner owner) (fun j => assigned (a.ownerBase+j)) role
    (fun j => by have hj : j.val < a.header.d := j.isLt; simp only [TeamRows.wordOwner,dite_eq_left hj])
  rw [same] at owned
  have native := BorderVNP.FiniteEvaluator.OpenSuffix.run H (pub:=pub) (mac:=mac) (s:=u) ready
  have cap := returning_test_cost native (by decide) control
  have body := cubeTicks_le schedule image team l rfl rfl X a.s width positive alphabet pass pad (readings middle) used tail
    host (readings middle) site cables
  dsimp only at body
  rw [HostScatter.program_ticks] at body
  change 4+(TeamRows.ticks l (fun j => assigned (a.ownerBase+j)) role+11)+(pad).budget (readings middle)+
    (68+82*(host).count+22*(host).incident (readings middle))+_+_ ≤
    82*(host).count+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1) at body
  dsimp only [Inputs.cost] at cap
  exact ⟨by omega,(native.sound control).2⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocalTapeDirectory

/-! # The native private tape in a single returned directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA TypedTaskBuilder
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0476 (tapeCells_get)

variable (dir : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (host : Fin dir.bundles → Fin dir.cells) (sources : Fin dir.bundles → ReportBundle)
    (loaded : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

local notation3 (prettyPrint := false) "cs" => directoryCells dir rows l host sources loaded digits

/-- Position of this global cell in the team's chronological choice tape. -/
noncomputable def localTapePosition (first c : ℕ) : ℕ :=
  first+(((cs).take (rows.before loaded c)).map ReportCell.tailWidth).sum

/-- The local scanner's actual grouped cell with its private selected bits. -/
noncomputable def localTapedCell (tape : ℕ → Bool) (first c : ℕ) : ReportCell l :=
  (directoryCell dir rows l host sources loaded digits c).withTape tape
    (localTapePosition dir rows l host sources loaded digits first c)

/-- The private row at the returned global ordinal uses exactly the bits
following all preceding local rows. No other team's ownership enters. -/
theorem localTapedCell_at (tape : ℕ → Bool) (first : ℕ) (i : Fin (rows.before loaded rows.cells)) :
    localTapedCell dir rows l host sources loaded digits tape first (globalCell rows.toLayout loaded i.val) =
      (tapeCells tape first cs)[i.val]'(by simpa only [tapeCells_length,directoryCells,List.length_ofFn] using i.isLt) := by
  let j : Fin (cs).length := ⟨i.val,by simpa only [directoryCells,List.length_ofFn] using i.isLt⟩
  have which := (global_spec rows.toLayout loaded i.isLt).2.2
  change rows.before loaded (globalCell rows.toLayout loaded i.val)=i.val at which
  rw [localTapedCell,localTapePosition,which,tapeCells_get tape first cs j]
  simp only [directoryCells,List.getElem_ofFn,j]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentHostWords

/-! # End-bank reads at the canonical supplied addresses of each native host owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0274 (ordinal_val)

variable {D C m n M dim d blocks b h K s W : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (il : NativeIntervals.Layout)
    (ord : N.CrossingEdge cell ≃ Fin M) (row : Fin M ↪o Fin il.count)
    (label : Fin C → Label (dim+1) d) (axis : Fin (dim+1)) (group : Fin d → Team) (num : Team ↪ ℕ)
    (pub : Team → Arg → Word W) (initial : Team → Memory W) (origin stride : ℕ)

/-- The native chooser, bin scan, cell owner and actual host cable rows used
by the source readback. There are no assumptions on the values at the written
crossing-word destinations. -/
structure HostTables (before scan : Team → ℕ → ℕ) (hz : d^(dim+1)=il.alphabet) : Prop where
  resident : ∀ t, ResidentRows (hostLayout pub initial t) il (before t) (scan t) (readings (initial t)) dim d blocks b h K s
  physical : ∀ t, PhysicalRows N cell il (before t) ord row Fin.valEmbedding label (productCode dim d il.alphabet hz)
  image : ∀ t, il.Image (before t) il.count (scan t)
  teamID : ∀ t, (hostLayout pub initial t).team = num t
  cellOwner : ∀ t c, readings (initial t) ((hostLayout pub initial t).cells+2*c.val) = num (group (label c axis))
  cables : ∀ t, CableRows N cell edgeID portID (hostLayout pub initial t) (readings (initial t))
  rowID : ∀ e, (row (ord e)).val = (edgeID e.val).val
  bases : ∀ t (c : Fin C), readings (initial t) ((hostLayout pub initial t).cells+2*c.val+1) = origin+c.val*stride
  room : ∀ c, suppliedSize N cell c ≤ stride

variable {before scan : Team → ℕ → ℕ} {hz : d^(dim+1)=il.alphabet}
    (tab : HostTables (blocks := blocks) (b := b) (h := h) (K := K) (s := s)
      N cell edgeID portID il ord row label axis group num pub initial origin stride before scan hz)
    {single : SingleSlot dim d blocks (h*b) → Bool} {ends : Packet dim d blocks → Ends dim → Fin (h*b) → Bool}
    (banks : EndBanks axis group (fun t => (hostLayout pub initial t).packets) (fun t => (hostLayout pub initial t).singles)
      (fun t => readings (initial t)) single ends K s)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

/-- The per-cell natural-word memory after the native owner has scattered its
packet and singleton bits, before writing the compact bundle and control rows. -/
def hostWords (c : Fin C) : ℕ → ℕ :=
  let t := group (label c axis)
  let l := hostLayout pub initial t
  l.prefix (readings (initial t)) l.count

include tab banks in
/-- The actual owner's host image contains the selected `readEnd` of the physical
packet assignment at the correct directed supplied-word address. -/
theorem host_crossing_word (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let c := endpointCell N cell side e
    let slot := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    hostWords label axis group pub initial c (origin+c.val*stride+endpointRow N cell edgeID portID side e+j.val) =
      (readEnd single ends side slot).toNat := by
  intro c slot
  let t := group (label c axis)
  have owners : endOwner axis group side slot.1 = t := by
    have pair := (packedSlot_address N cell ord label blocks (h*b) cap e j).1
    change slot.1 = _ at pair
    unfold endOwner
    rw [pair]
    cases side <;> rfl
  let l := hostLayout pub initial t
  let u : Boundary N cell c := ⟨e,by cases side; exact Or.inl rfl; exact Or.inr rfl⟩
  have h := crossing_after_host (pub := pub) (initial := initial) (number := num) (cells := Fin.valEmbedding)
    cap e j side tab.resident tab.physical tab.image tab.teamID tab.cellOwner
    (fun t => separate_destinations (tab.cables t) origin stride (tab.bases t) tab.room) banks
  dsimp only at h
  change (hostLayout pub initial (endOwner axis group side slot.1)).prefix
    (readings (initial (endOwner axis group side slot.1))) (hostLayout pub initial (endOwner axis group side slot.1)).count
    ((hostLayout pub initial (endOwner axis group side slot.1)).dest (readings (initial (endOwner axis group side slot.1)))
      (row (ord e)).val side+j.val) = _ at h
  rw [owners] at h
  have dest := chosen_dest_lane (tab.cables t) ord row tab.rowID c u side rfl j
  rw [tab.bases t c] at dest
  have idx := ordinal_val N cell edgeID portID c (.inl u) j
  change (suppliedOrdinal N cell c edgeID portID (.inl u) j).val =
    endpointRow N cell edgeID portID side e+j.val at idx
  rw [idx,←Nat.add_assoc] at dest
  change l.prefix (readings (initial t)) l.count (l.dest (readings (initial t)) (row (ord e)).val side+j.val) = _ at h
  change l.prefix (readings (initial t)) l.count _ = _
  rw [←dest]
  exact h

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
