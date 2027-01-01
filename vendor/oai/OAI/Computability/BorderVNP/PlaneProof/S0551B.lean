module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0470B
public import OAI.Computability.BorderVNP.PlaneProof.S0454B
public import OAI.Computability.BorderVNP.PlaneProof.S0480B
public import OAI.Computability.BorderVNP.PlaneProof.S0545
public import OAI.Computability.BorderVNP.PlaneProof.S0524B
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0536B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalReceivedReportReaders

/-! # The operand readers on the native report tape for a single path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Diagonal.CellEntries DiagonalTallyCellReports NativeLedger
open scoped Classical

/-- The report tape supplies the operands in the physical cell order and native
vertex order of the given path, at the actual cursors for every team. -/
noncomputable def pathReportReaders {D C n d blocks b h K s T B : ℕ} {P : Type} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {l : ReportLayout}
    (R : ReceivedRows (fun _ : Fin T => l) C)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s)
    (hosted : ∀ j,pathCellOwner label team a (R.order j)=j.1)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ) (t : Fin T) : Type :=
  let o := R.ledgerOrder (N:=N) (cell:=cell) (H:=l.parameters) (U:=l.gadgets) (B:=B) tags words label team a hosted t
  ReportReaders (N:=N) (cell:=cell) (l:=l) (B:=B) slot tags x words label team a t
    (Orders.withNativeVertices (N:=N) (cell:=cell) (B:=B) tags words label team a t o) (R.reportedWithTape tape start)

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedReceivedBounds

/-! # The true fixed signed compiler at each physically received report row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

open InheritedBank

open BottomReports DiagonalTallyCellReports CellSparse BorderVNP.Cube.Physical.NativeAssignments

set_option maxHeartbeats 3200000 in
/-- On a genuine selected public history the complete private compiler supplies
all the local load, scalar, table, guard and range obligations of each physical
report. The inputs identify just its actual packet layout and original bundle
inventory. None depend on the report bits or on an acceptance assumption. -/
theorem signedSewn_receivedBounds (hm : 0 < m) (dB : ℕ)
    (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
    {cells teams : ℕ} (code : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (short : inputBlockWidth r n axes d ≤ link) {M ext width gadgets limit : ℕ}
    (gp : 0 < gadgets) (fits : ∀ z, number z ≤ gadgets-1) {J : Type} [Fintype J]
    {lay : Fin teams → ReportLayout} (Rcv : ReceivedRows lay cells)
    (bundle : J → Bundle) (origins : Fin cells → List J) :
    let degree := Fintype.card (Direction axes)
    let K₀ := seedBoxCapacity n r axes d degree
    let mass := baseMass degree K₀ (seedChannelWidth n r axes d) copies dB
    let length := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies K₀ coeff length
    let st := ((packHistory leaf C.machine.epoch T).term q).val
    let cell := fun v => code (reduceMove (depth S (d+1) T) (st.route.origin v))
    let N := enrichedSewnLayout real axes d order pos count C.machine leaf placed q
    let pr := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q)
    SignedReceivedScale M ext width gadgets length (max (tableLimit e) (max 8 K₀)) Z limit →
    ∀ {slots : ℕ} (site : N.Site ↪ Fin slots) (owner : Fin slots → ℕ) (host : J ↪ N.Site),
    (∀ v, owner (site v)=(cell v).val) →
    (∀ t, (lay t).gadgets=gadgets ∧ (lay t).countWidth=width) →
    RetainedBirths N (fun v => (cell v).val) (fun v => (pr v).program) site host bundle →
    (∀ c,(origins c).Nodup) → (∀ c j,j ∈ origins c → (cell (host j)).val=c.val) →
    (∀ c j, j ∈ origins c → 0<(bundle j).header.copies ∧ 0<(bundle j).header.stride) →
    (∀ u i,(((Rcv.cells u).get i).bundles.map ReportBundle.useCount).sum=
      (((origins (Rcv.order ⟨u,i⟩)).map bundle).map Bundle.useBits).sum) →
      ReceivedBounds Rcv N cell site owner pr host bundle origins M ext Z (gadgets-1) (tableLimit e) (16*(e.count+1)) limit := by
  intro degree K₀ mass length coeff Z st cell N pr scale slots site owner host owned layout retained unique belongs copiesPos uses
  have numeric := signedSewn_sourceNumbers W pos tag sites edges ports table C words good seeds ids number real count hp placed
    hm dB q code short
  have structural := signedSewn_wellFormed W pos tag sites edges ports table C words good seeds ids number real count hp placed q
  have compiler := signedSewn_compilerFields W pos tag sites edges ports table C words good seeds ids number real count hp placed
    (gadgets-1) fits q
  have charge (c : Fin cells) (ex : Bool) :
      localRecords N ex pr.fullFields.prior pr.fullFields.payload (fun v => (cell v).val=c.val) ≤ M := by
    simpa only [Fin.val_inj] using (numeric.1 c ex).trans scale.program
  refine ⟨owned,fun v => (pr v).size,fun v => (structural v).2.1,
    fun v => (pr v).retention.locality (structural v).1,fun v => (structural v).2.2.1,fun v => (structural v).2.2.2,
    fun c => charge c false,fun c => charge c true,fun t => (layout t).1 ▸ scale.gadgetsFit,
    fun t => (layout t).2 ▸ scale.wordFit.trans (Nat.le_succ _),fun t => (layout t).2 ▸ scale.digits,
    fun t => (layout t).2 ▸ scale.digitFit,?_,numeric.2,fun v => (compiler v).1.2.1,
    fun v => (compiler v).1.2.2,?_,?_,retained,unique,belongs,copiesPos,uses⟩
  · intro t; rw [(layout t).1,(layout t).2]; exact scale.space
  · intro v fs hf f h
    obtain ⟨low,high⟩ := (compiler v).2 fs hf f h
    exact ⟨low.mono scale.relative,high⟩
  · intro t i v _ fs hf f h
    rw [(layout t).1]
    exact ((compiler v).2 fs hf f h).2.range gp

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom

/-! # True source-supplied and report widths at every final physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open RoutingISA DiagonalTallyCellReports

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)

include bound in
/-- The native call compiler's received bounds control the actual supplied wires and full
expanded report on every cell, including cells outside this team's output and empty cells.
The sparse input used to measure the two lengths may have arbitrary report bits. -/
theorem ReceivedBounds.report_supply_room {j : ℕ} (homes : Fin j → Fin C) (source : Fin j → ReportBundle)
    (g w : ℕ) (parameters : ∀ t,(layout t).gadgets=g ∧ (layout t).countWidth=w)
    (grouped : ∀ u i,((R.cells u).get i).bundles=(BundleDirectory.sourceRows homes (R.order ⟨u,i⟩).val).map source)
    (c : Fin C) :
    suppliedSize N (fun v => (cell v).val) c.val+
      (g*w+weightedCopies ((BundleDirectory.sourceRows homes c.val).map source))≤E := by
  let z := R.order.symm c
  let v := R.order z
  have toCell : v=c := R.order.apply_symm_apply c
  let row := (R.cells z.1).get z.2
  let field : SparseExterior.Field := ⟨suppliedSize N (fun s => (cell s).val) v.val,[],List.replicate row.tailWidth false⟩
  have limit := (ReceivedBounds.fieldInputs R N cell siteID owner state host bundle origins bound (u:=z.1) (i:=z.2)
    field rfl List.length_replicate).2.1
  change suppliedSize N _ v.val+(List.replicate row.tailWidth false).length≤E at limit
  rw [List.length_replicate] at limit
  have b : row.bundles=(BundleDirectory.sourceRows homes v.val).map source := grouped z.1 z.2
  change suppliedSize N _ v.val+((layout z.1).gadgets*(layout z.1).countWidth+(row.bundles.map ReportBundle.useCount).sum)≤E at limit
  simpa only [b,toCell,(parameters z.1).1,(parameters z.1).2,weightedCopies] using limit

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalScheduledGuardedReports

/-! # Original unsigned cell reports on the selected true native schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports TeamScales RoutingISA RoutingISA.TypedBatch
open scoped Classical

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- Every guarded original route has passing private reports at exactly its
receiving sites. The ordinary cell allowance comes from the same physical
schedule as the sparse input driver, and covers every possible report tail. -/
theorem scheduled_guarded_reports {order r M E w Z high table rows B j coeff k : ℕ}
    (scheduled : Diagonal.PrivateCellBudgetAt 3076 table (B+10) (j+1) rows coeff k order r)
    (hn : 1 ≤ order) (hr : 1≤r) (enough : 9≤rows)
    (hM : M≤TeamScales.width order (1/5)) (hE : E≤TeamScales.width order (1/4))
    (hw : 0<w) (hwn : w≤order) (hhigh : high.size+1≤B*(logWidth r order+1)^j)
    (hz : 3*M+Z≤4*(M+E+1)^3) :
    ∀ {T C D ns ne np n d blocks b h K s : ℕ} {P J Team : Type} [Fintype P] [Fintype J]
        {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
        (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
        (portID : P ↪ Fin np) (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
        (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits) (owner : Fin ns → ℕ)
        (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J),
      ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows (coeff*(logWidth r order+1)^k) →
      ∀ (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool),
      GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) q raw →
      ∀ u A, A ∈ R.assigned N cell siteID edgeID portID state owners slot ports owner (fun c => (origins c).map bundle)
        q raw u → A.Passing w order := by
  intro T C D ns ne np n d blocks b h K s P J Team instP instJ bits layout R N cell siteID edgeID portID state owners slot ports owner host bundle origins good q raw guard u A inList
  let bottom := fun c => (origins c).map bundle
  let key := fun v => (cell v).val
  let progs := fun v => (state v).program
  let row := R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
  change A ∈ List.ofFn (row u) at inList
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inList
  let c := R.order ⟨u,i⟩
  let widths := FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.1
  let a := privateStaging N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.2.1
  let x := pathSupply N cell edgeID portID owners slot ports q c ∘ Fin.cast widths.2.2
  have sg := sortedDirectory_signFree N key siteID edgeID portID owner progs c.val
    (countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth) good.unsigned
  have observed := R.assignedAt_observed N cell siteID edgeID portID state owners slot ports owner bottom q raw u i (guard.2 c)
  have pre : CellAddresses.bank N key c.val (fun v => (progs v).size) g a x = (row u i).pre := by
    change List.ofFn g ++ (List.ofFn a ++ List.ofFn x)=List.ofFn (Fin.append g a)++List.ofFn x
    rw [List.ofFn_fin_append,List.append_assoc]
  let bs := (origins c).map bundle
  let report := (R.cells u).get i
  let start := FinalCell.countBase N key progs c.val+(layout u).gadgets*(layout u).countWidth
  let reps := countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth
  let reg := CellAddresses.bank N key c.val (fun v => (progs v).size) g a x
  have seen := pre.symm ▸ observed
  have targets := FinalCell.retained_use_cores N key siteID edgeID portID owner good.ownerID progs c.val reps reg
    (origins c) host bundle (fun j => (good.retained j).2.choose) (good.belongs c)
    (fun j _ => (good.retained j).2.choose_spec.1) (fun j _ => (good.retained j).2.choose_spec.2)
    (fun j _ => (good.retained j).1) (by simp [reg,CellAddresses.bank]) seen
  obtain ⟨sum,tail,boxes⟩ := retained_call_bounds N key progs siteID host bundle good.retained c.val M E
    (layout u).gadgets (layout u).countWidth (origins c) (good.unique c) (good.belongs c) (good.copies c)
    good.incoming (good.publicLoad c) (good.expandedLoad c) (good.space u)
  have sizes := FinalCell.supplement_resources N progs key good.incoming (good.expandedLoad c) bs sum tail boxes
  apply FinalCell.assigned_passing N key c.val siteID edgeID portID owner progs report g a x bs (row u i).observations
    w order M hw good.ownerID good.incoming good.schema good.locality good.relative sg seen (good.ids u i)
    (good.expandedLoad c) (good.digitFit u) targets (good.uses u i)
  intro proposed
  let ext := List.ofFn x ++ List.ofFn proposed
  have length : ext.length ≤ E := by
    rw [show ext.length = suppliedSize N key c.val+report.tailWidth by simp [ext,key]]
    simpa only [ReportCell.tailWidth,report,good.uses u i,Nat.add_assoc] using tail
  let task := FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
    (layout u).countWidth ext) (supplements start bs)
  have cert := FinalCell.wiring_clock_format hn hr enough hM hE hhigh hz N key siteID edgeID portID owner progs
    c.val (layout u).gadgets (layout u).countWidth ext good.ownerID good.incoming good.schema
    (good.publicLoad c) (good.expandedLoad c) (good.gadgetCount u) (good.countWidth u) (good.widthBound u)
    (fun v _ => good.scalars v) (fun v _ => good.rowSize v) good.tableSize good.split (supplements start bs)
    sizes.1 sizes.2.1 sizes.2.2
  exact (scheduled M E w _ hM hE hw hwn task length cert.static cert.compact cert.records cert.reports
    cert.mass cert.raw cert.rawDigits cert.format cert.tables cert.digits cert.widths).2.1

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalWiredReturnedReportRows

/-! # The checked retained source bundles of the prewired named verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ)

attribute [local instance] reportDeckEq
variable {l : ReportLayout} {C T w n₀ : ℕ} (rows : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (assigned : ((t : Fin T) × Fin (rows.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(rows.cells j.1).get j.2) (passes : ∀ j,(assigned j).Passing w n₀)
    (returns : ∀ j, ∃ ret,(assigned j).Returns w n₀ (rows.reportedWithTape tape start (rows.order j)) ret)
    (home : Fin N → Fin C) (prior : Fin N → ℕ → Bool)
local notation3 (prettyPrint := false) "cores" => fun i => W.seedCoreBundle position code sites edges ports
  (origin i).2 (slot i) (base i) copies
local notation3 (prettyPrint := false) "payloads" => fun i => W.seedStored position code sites edges ports channels groups (origin i).2

include same passes returns in
/-- For any returned report tape, the complete chronological source list
used by the numbered operand theorem is the actual retained bundle array
read on those same private bits. It carries the original stable source ordinals. -/
theorem returned_seed_rows
    (inventory : ∀ j,(assigned j).bundles=(BundleDirectory.sourceRows home (rows.order j).val).map cores)
    (stored : ∀ j,(assigned j).report.bundles=(BundleDirectory.sourceRows home (rows.order j).val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base prior))
    (c : Fin C) :
    (rows.reportedWithTape tape start c).bundles=(BundleDirectory.sourceRows home c.val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base
        (rows.reportSourceBank assigned home)) :=
  rows.reportedWithTape_bundles tape start assigned same passes returns home cores payloads prior inventory stored c

end Packing.DeckGrid.WiredWitness

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical
variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "key" => (fun v => (cell v).val)
local notation3 (prettyPrint := false) "progs" => (fun v => (state v).program)
local notation3 (prettyPrint := false) "size" => placedSize N state
local notation3 (prettyPrint := false) "guessed" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "staged" c => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 (prettyPrint := false) "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)


/-- The bank in which the reported seed uses are looked up is exactly the
received private staging, wire, and supplied endpoint vector of the seed's
current host cell on this same complete routed assignment. -/
theorem sourceBank_assignedAt {J : ℕ} (home : Fin J → Fin C) (j : Fin J) :
    R.reportSourceBank (fun i => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2) home j =
      lookup (originalBank (home j)) := by
  let i := R.order.symm (home j)
  have read := R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2
  have hc : R.order i=home j := R.order.apply_symm_apply _
  refine congrArg lookup (read.trans ?_)
  exact congrArg (fun c => originalBank c) hc

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedReportGuard

/-! # The initial source guard and bit extent of an actual received cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical

variable {D n d blocks b h K R symbols w order : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
  {N : Network D P bits} (B : CoreDirectory N n d blocks b h K R) {chart : Fin (R+1) → ReportLayout}
  (rc : ReceivedRows chart B.cells) {l : ReportLayout} (rows : ReceivedRows (fun _ : Fin (R+1) => l) B.cells)
  (pin : Ports bits) (bundles : Fin B.cells → List Bundle)
  (v : B.Route symbols × B.Bank)

local notation3 (prettyPrint := false) "assigned" => rc.assignedAt N B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot pin B.owner bundles v.1.val v.2

/-- Every passing received cell satisfies its original guard on the actual private
bank. Together with both routed endpoint checks this gives the source guard. -/
theorem CoreDirectory.guard_of_received_passing
    (pass : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length, (assigned j.1 j.2).Passing w order) :
    B.Guard pin v := by
  apply (B.guard_iff_received pin B.owner B.owner_site v (rc.countReports N B.cell B.programs)).mpr
  refine ⟨(routedPins_iff N B.cell B.edgeID B.programs B.owners B.slot v.1.val v.2).mp v.1.property,?_⟩
  intro c
  obtain ⟨j,rfl⟩ := rc.order.surjective c
  obtain ⟨t,i⟩ := j
  refine ⟨(assigned t i).observations,?_⟩
  have observed := (pass ⟨t,i⟩).seen []
  simp only [List.append_nil] at observed
  rw [rc.assignedAt_directory,rc.assignedAt_pre] at observed
  exact observed

/-- The private and supplied widths stored in the published row account for the
entire pre-report bit vector, including the immutable staging words. -/
theorem CoreDirectory.received_extent (t : Fin (R+1)) (i : Fin (rc.cells t).length)
    (widths : let c := (rc.order ⟨t,i⟩).val
      let row := (rc.cells t).get i
      row.supplied = suppliedSize N (fun x => (B.cell x).val) c ∧
        row.privateWires = guessedSize N (fun x => (B.cell x).val) c +
          siteSize N (fun x => (B.cell x).val) c (placedSize N B.programs)) :
    ((rc.cells t).get i).privateWires+((rc.cells t).get i).supplied =
      (assigned t i).privateWires+(assigned t i).boundary.length := by
  rw [widths.1,widths.2]
  simp only [ReceivedRows.assignedAt, FinalCell.assignedReport, FinalCell.privateBits, List.length_ofFn]

open Site.Programs Diagonal.CellEntries

/-- On the passing received rows, the native staged bank itself supplies
the complete path guards for the given model of its site programs. -/
theorem CoreDirectory.corePassed_of_received {J Param Gadget : Type} (host : J ↪ N.Site) (slabs : J → Slab)
    (mult : J → ℕ) (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N B.edgeID B.portID B.programs (tags z) number
      (carryPred host (birthPredicate slabs mult z)))
    (birthLocal : ∀ x, (B.programs x).birth.Local) (schema : ∀ x, (B.programs x).program.Schema)
    (relative : ∀ x, (B.programs x).program.RelativeBoxes)
    (pass : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length, (assigned j.1 j.2).Passing w order) :
    CorePassed N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths
      B.owners B.slot pin number tags model v.1.val v.2 := by
  exact (guardedCores_iff N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths B.owners
    B.slot pin number tags model B.owner (fun _ => []) B.owner_site birthLocal schema relative v.1.val v.2).mp
    (B.guard_of_received_passing rc pin bundles v pass)

section CommonChart

local notation3 (prettyPrint := false) "sourceAt" => rows.assignedAt N B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot pin B.owner bundles v.1.val v.2
local notation3 (prettyPrint := false) "originalSize" => placedSize N B.programs
local notation3 (prettyPrint := false) "originalBank" c => bank N B.cell c originalSize
  (privateWires N B.cell originalSize c (v.2 c)) (privateStaging N B.cell originalSize c (v.2 c))
  (pathSupply N B.cell B.edgeID B.portID B.owners B.slot pin v.1.val c)

/-- Loading the report tape preserves every private and supplied bit extent
at the exact global numeral of its published team-local row. -/
theorem CoreDirectory.returnedBank_extent
    (tape : Fin (R+1) → ℕ → Bool) (start : Fin (R+1) → ℕ)
    (extent : ∀ j : (t : Fin (R+1)) × Fin (rows.cells t).length,
      ((rows.cells j.1).get j.2).privateWires+((rows.cells j.1).get j.2).supplied =
        (sourceAt j.1 j.2).privateWires+(sourceAt j.1 j.2).boundary.length) (c : Fin B.cells) :
    (originalBank c).length = (rows.reportedWithTape tape start c).privateWires +
      (rows.reportedWithTape tape start c).supplied := by
  obtain ⟨⟨t,i⟩,rfl⟩ := rows.order.surjective c
  have pre := rows.assignedAt_pre N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
    pin B.owner bundles v.1.val v.2 t i
  rw [←pre, rows.reportedWithTape_at]
  have len : (sourceAt t i).pre.length=(sourceAt t i).privateWires+(sourceAt t i).boundary.length := by
    simp only [AssignedCell.pre,List.length_append,List.length_ofFn]
  exact len.trans (extent ⟨t,i⟩).symm

end CommonChart

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end
