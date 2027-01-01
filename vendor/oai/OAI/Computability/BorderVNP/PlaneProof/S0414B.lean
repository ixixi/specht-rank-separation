module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0406B
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0401
public import OAI.Computability.BorderVNP.PlaneProof.S0408
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0407
public import OAI.Computability.BorderVNP.PlaneProof.S0333

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkNodeRectangle

/-! # Size and address width of one selected private-width scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The site and cable arrays, supplied port arguments, and birth histogram slots charged
by one selected width computation. -/
noncomputable def widthScanRows (start t j ports : ℕ) : ℕ :=
  let next := before S start t (j+1)
  1 + CellAddressCircuit.count next.sites next.edges ports next.sites + seedCount S start t j

/-- The fixed sewing template determines the overhead per row of the joined input. -/
noncomputable def widthScanFactor := 4*sewFactor e (bins S)+bins S+2

/-- At a grouped public input with at most one port slot per site, the successor histogram
and stable width scan occupy a constant multiple of the joined rectangle. -/
theorem widthScanRows_volume {start t j ports V : ℕ}
    (seeds : seedCount S start t j ≤ V*bins S)
    (hp : ports ≤ ((before S start t j).parallel S.fanIn).sites) :
    widthScanRows S start t j ports ≤ widthScanFactor S*((before S start t j).parallel S.fanIn).volume V := by
  let sub := (before S start t j).parallel S.fanIn
  let next := before S start t (j+1)
  have sew : next.volume V ≤ sewFactor e (bins S)*sub.volume V := by
    rw [show next = sub.sew e (seedCount S start t j) from before_next S start t j]
    exact sub.sew_volume e _ _ _ seeds
  have hv : V ≤ sub.volume V := by unfold Shape.volume; omega
  have hs := seeds.trans (Nat.mul_le_mul_right (bins S) hv)
  change ports ≤ sub.sites at hp
  have hp' : ports ≤ sub.volume V := hp.trans (by unfold Shape.volume; omega)
  have one : 1 ≤ sub.volume V := by unfold Shape.volume; omega
  change 1+CellAddressCircuit.count next.sites next.edges ports next.sites+seedCount S start t j ≤ widthScanFactor S * sub.volume V
  rw [CellAddressCircuit.count,widthScanFactor,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,mul_comm (bins S) _]
  change next.sites+next.edges+V+1 ≤ _ at sew
  omega

/-- The full scan, including its seed input, is sortable with 64 processor address logs.
This follows from the actual padded site, cable and guess ranges at this stage. -/
theorem widthScanRows_log {r n start t ports den cut : ℕ} {i : Fin S.rounds}
    (range : Ranges S r n start t i den cut) (hl : 1 ≤ logWidth r n)
    (hp : ports ≤ ((before S start t i).parallel S.fanIn).sites) :
    Nat.clog 2 (widthScanRows S start t i ports) ≤ 64*logWidth r n := by
  let L := logWidth r n
  let w := 60*L
  obtain ⟨_,_,_,site,_,seed,site',edge',_⟩ := range.words
  have port : ports ≤ 2^w := hp.trans site
  have h : widthScanRows S start t i ports ≤ 16*2^w := by
    dsimp only [widthScanRows,CellAddressCircuit.count]
    have h1 : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
    change _ ≤ 2^w at site' edge' seed
    omega
  have hpow : 16*2^w = 2^(4+w) := by rw [pow_add]; rfl
  have word := Nat.clog_le_of_le_pow (h.trans_eq hpow)
  exact word.trans (by dsimp only [w,L]; omega)

/-- Word operations linear in this scan and cubic in its address length fit the
paper's row-cost convention with a coefficient fixed across all lengths and processors. -/
theorem widthScanRows_cubic {r n start t j ports V : ℕ} (A : ℕ) (hl : 1 ≤ logWidth r n)
    (hs : seedCount S start t j ≤ V*bins S) (hp : ports ≤ ((before S start t j).parallel S.fanIn).sites) :
    A*(widthScanRows S start t j ports)*(64*logWidth r n+1)^3 ≤
      rowWork (A*widthScanFactor S*65^3) V (logWidth r n) 3 ((before S start t j).parallel S.fanIn) := by
  let L := logWidth r n
  have hw : 64*L+1 ≤ 65*L := by dsimp only [L]; omega
  calc
    _ ≤ A*(widthScanFactor S*((before S start t j).parallel S.fanIn).volume V)*(65*L)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A (widthScanRows_volume S hs hp)) (Nat.pow_le_pow_left hw _)
    _ = _ := by dsimp only [rowWork,L]; ring

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster

/-! # The public box roster on every return of a compiled outer epoch

The native histogram consumes the subdivided child array and fills the fixed
rectangles of its paid templates. Its returned site numbers preserve this
array across the final port flattening.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.StaticRows Packing Packing.Inherited CellSparse
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem returnedRoster {D : ℕ} {K : Type*} {P : Type} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout)
    {body : p.layout.Site → List (List Factor)} {known : Fin s.sites → List (List Factor)}
    (h : BoxRoster.Realizes rows.site body known) :
    BoxRoster.Realizes (returnedRows (p := p) hs rows).site body (known ∘ finCongr (congrArg Shape.sites hs)) := by
  subst s'
  exact h

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "d" => offset S start t
local notation "counts" => SourcePath.NamedRun.rosterSeeds S.source S.last (S.high d)

/-- Every actual histogram of the compiled outer epoch returns the same public
roster when all children realize the given padded input roster. -/
theorem epochBoxRoster (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (rect : ∀ i : Fin S.rounds, V (i.val+1) = siteCapacity e (S.fanIn*V i.val) (counts i))
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (known : Fin (shape t).sites → List (List Factor))
    (hprev : ∀ i, BoxRoster.Realizes (c i).val.rows.site (fun v => (old i v).program.boxes) known)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) :
    BoxRoster.Realizes (A.epoch.term c q).val.rows.site
      (fun v => (A.epoch.privatePrograms rows c old number q v).program.boxes)
      (SourcePath.NamedRun.boxRoster (src := S.source) (last := S.last) (high := S.high d)
        (k := S.fanIn) (V := V) number rect
        (BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth) S.rounds
        ∘ finCongr (congrArg Shape.sites endShape)) := by
  let flat := (A.epoch.run c).flat
  let initial := A.epoch.installedPrivatePrograms rows c old
  let input := BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth
  have leaf := fun i => A.installedBoxRoster rows c old i known (hprev i)
  have root := A.program.flatPrivatePrograms_roster rows number rect input flat initial leaf q
  let p := flattenPack S.rounds (A.epoch.F.terminal flat q).pack
  let dir := ((A.returned c).run.root q).val.names
  let nativeRows : Rows ⟨V S.rounds,E S.rounds⟩ p.layout := (Terminal.boundaryRows dir).flatten
  change BoxRoster.Realizes ((A.returned c).rows q).site _ _
  rw [(A.returned c).rows_eq q]
  exact returnedRoster p endShape nativeRows root

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalDescriptionPayload

/-! # Compiled private selectors charge the payload of the actual retained box

The row used by the delivery directory and the original-site injection
used by the physical record bound agree on each complete packing history.
Its original description length is consequently paid at the same receiving
vertex that the native placement program reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Shortening Shortening.Adaptive Shortening.PublicCapacity Packing
open BorderVNP.Epoch BorderVNP.Epoch.Round Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Normalized EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
    {start T w : ℕ} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (dir : Directory.Layout) {pw : Fin dir.sites → ℕ}
    (compiled : SelectedSchedule.Compiled pw deep budget cap w)
    (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=SelectedSchedule.boundaryShape S start)
      (w:=w) (bits:=pw) budget) 0)
    (count : dir.entries=(fan S)^T*dir.sites) (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)
    (initial : ∀ i, bottom.val.pack.layout.attach i = order i)
    (named : ∀ i, (bottom.val.rows.site (order i)).val = i.val)
    (q : (packHistory bottom compiled.machine.epoch T).Index)

local notation "sh" => SelectedSchedule.boundaryShape S start T
local notation "off" => flatOffset (compiledOffset S start) T

include initial named in
/-- The checked public slot for each original private description equals
the true stable site number of the physical retained-box injection. -/
theorem originalDescription_selector (positive : 0<(sh).sites) (j : Fin dir.entries) :
    let s := ((packHistory bottom compiled.machine.epoch T).term q).val
    let old := originalDescriptionRows compiled.machine bottom q dir count order
    originalPins positive off ((finCongr count) j) = s.rows.site (old j) := by
  intro s old
  let z : Fin ((fan S)^T) × Fin dir.sites := finProdFinEquiv.symm ((finCongr count) j)
  let h := enrichedOuterHosts compiled.machine bottom q
  have id : s.rows.site ((flattenPack T s.pack).layout.attach z) = s.rows.site (old j) :=
    congrArg s.rows.site ((h.attach z).trans (congrArg (fun v => h.site ⟨z.1,v⟩) (initial z.2)))
  have row := compiledPack_gridRow compiled bottom (fun i => (congrArg (fun v => (bottom.val.rows.site v).val) (initial i)).trans (named i))
    T le_rfl q z
  have oi := originalPin_value positive off z _ row.symm
  rw [show finProdFinEquiv z = (finCongr count) j from finProdFinEquiv.apply_symm_apply _] at oi
  exact oi.trans id

include initial named in
/-- The native selector's identified receiver carries the charged original
description. This combines the schedule's true numeric lookup with the
preserved scalar fields of the same physical packing history. -/
theorem originalDescription_charged (positive : 0<(sh).sites) (base : RecordData bottom.val.pack.layout)
    (room : ∀ v, dir.description ≤ base.payload v) :
    let s := ((packHistory bottom compiled.machine.epoch T).term q).val
    let old := originalDescriptionRows compiled.machine bottom q dir count order
    (∀ j, originalPins positive off ((finCongr count) j) = s.rows.site (old j)) ∧
    ∀ j, dir.description ≤ (compiled.machine.historyFields bottom base T q).payload (old j) :=
  ⟨originalDescription_selector dir compiled bottom count order initial named q positive,
   originalDescriptionRows_payload compiled.machine bottom q dir count order base room⟩

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end
