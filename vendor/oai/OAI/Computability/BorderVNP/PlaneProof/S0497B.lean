module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0482B
public import OAI.Computability.BorderVNP.PlaneProof.S0476
public import OAI.Computability.BorderVNP.PlaneProof.S0446B
public import OAI.Computability.BorderVNP.PlaneProof.S0403B
public import OAI.Computability.BorderVNP.PlaneProof.S0492B
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0491
public import OAI.Computability.BorderVNP.PlaneProof.S0346

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPreparedOwnedJoin

/-! # The actual shared dispatch on a decoded pre-call prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PreparedOwned

open TeamContraction TeamContraction.ProcessorSlots CellDispatch CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist Claim : Type} {Route : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist Claim Route Report)
    (cells : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (cells q) → Fin (R+1))
    (base : PreparedFields Raw Hist Claim Route Report → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist Claim Route Report) u,
      let z := prep.symm f
      OwnerTable (S z.1 u).pub ((S z.1 u).postMemory (z.2 u)) ⟨u.val,base f u,cells f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)))

local notation "Fields" => PreparedFields Raw Hist Claim Route Report

/-- The dispatch indexed by its actual public prefix. Its row order and
private call memory are obtained from the teams' true returns. -/
abbrev At (z : JointBeforeCells S) :=
  JoinedCells (fun u => (S z.1 u).pub) (fun u => (S z.1 u).postMemory) (fun u => (S z.1 u).generated) z.2

/-- The same dispatch, first built on the real native prefix recovered by
the inverse decoder. Its cells and owners already have their bounds and
identities from the decoded public history and route. -/
noncomputable def observed (f : Fields) : At S (prep.symm f) :=
  PositiveTeam.joinOwnedRows (S (prep.symm f).1) (prep.symm f).2 (owner f.2.1 f.2.2.1) (base f) (table f)

/-- Join an arbitrary returning exterior and complete preparation tuple
before extending it with any private bank. The attained history supplies
the number of cells, and the route supplies the owner column. -/
noncomputable def join (x : X) (p : (u : Fin (R+1)) → (S x u).Prefix) : At S ⟨x,p⟩ :=
  (Equiv.piCongrLeft' (At S) prep).symm (observed S prep cells owner base table) ⟨x,p⟩

/-- Restoring any full set of prepared fields gives the very dispatch
originally built on that state's physical owner table. -/
theorem join_symm (f : Fields) :
    join S prep cells owner base table (prep.symm f).1 (prep.symm f).2 = observed S prep cells owner base table f :=
  congrFun ((Equiv.piCongrLeft' (At S) prep).apply_symm_apply (observed S prep cells owner base table)) f

local notation3 (prettyPrint := false) "restored(" f ")" =>
  join S prep cells owner base table (prep.symm f).1 (prep.symm f).2

/-- Restore the global ordinal of a cell on this particular decoded history. -/
noncomputable def cellIndex (f : Fields) : Fin (cells f.2.1) ≃ (restored(f)).Cell :=
  Equiv.cast (congrArg JoinedCells.Cell (join_symm S prep cells owner base table f)).symm

/-- Both the route owner and its true native generated cell are in the
original ordinal of this history. Different prefixes may have different
cell counts, owners and private wire widths. -/
theorem cellIndex_read (f : Fields) (c : Fin (cells f.2.1)) :
    let z := prep.symm f
    let j := cellIndex S prep cells owner base table f c
    let u := owner f.2.1 f.2.2.1 c
    (restored(f)).owner j = u ∧ (restored(f)).cells j = ((S z.1 u).generated (z.2 u)).cell c.val := by
  let keep (A B : At S (prep.symm f)) (eqn : A=B) (v : B.Cell) :
      let j := Equiv.cast (congrArg JoinedCells.Cell eqn).symm v
      A.owner j=B.owner v ∧ A.cells j=B.cells v := by
    subst B
    exact ⟨rfl,rfl⟩
  exact keep _ _ (join_symm S prep cells owner base table f) c

variable (size : ∀ q, Fin (cells q) → ℕ)
    (width : ∀ (f : PreparedFields Raw Hist Claim Route Report) (c : Fin (cells f.2.1)), let z := prep.symm f
      let u := owner f.2.1 f.2.2.1 c
      (((S z.1 u).generated (z.2 u)).cell c.val).privateWires=size f.2.1 c)

/-- The bank of the real dispatched owner vectors, at the independent private
size of each cell of the public history. The prefix has already been joined
when the later private bits are chosen. -/
noncomputable def bank (f : Fields) : (restored(f)).Private ≃ ((c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool) :=
  let eqn := join_symm S prep cells owner base table f
  (Equiv.cast (congrArg JoinedCells.Private eqn)).trans
    ((observed S prep cells owner base table f).bankEquiv (Equiv.refl _) (size f.2.1) (width f))

private theorem castPrivate_read {z : JointBeforeCells S} {A B : At S z}
    (same : A=B) (p : B.Private) (c : B.Cell) :
    List.ofFn (((Equiv.cast (congrArg JoinedCells.Private same)).symm p)
      (Equiv.cast (congrArg JoinedCells.Cell same).symm c)) = List.ofFn (p c) := by
  subst B
  rfl

/-- The inverse bank map places every digit of its source cell verbatim in
the actual private-call vector at the restored cell ordinal. -/
theorem bank_symm_bits (f : Fields) (raw : (c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool) (c : Fin (cells f.2.1)) :
    List.ofFn ((bank S prep cells owner base table size width f).symm raw
      (cellIndex S prep cells owner base table f c)) = List.ofFn (raw c) := by
  let J := observed S prep cells owner base table f
  let e := J.bankEquiv (Equiv.refl _) (size f.2.1) (width f)
  refine (castPrivate_read S (join_symm S prep cells owner base table f) (e.symm raw) c).trans ?_
  have digits : e.symm raw c = raw c ∘ Fin.cast (width f c) := by
    funext j
    have seen := J.bankEquiv_read (Equiv.refl _) (size f.2.1) (width f) (e.symm raw) c j
    change e (e.symm raw) c (Fin.cast (width f c) j)=e.symm raw c j at seen
    exact seen.symm.trans (congrFun (congrFun (e.apply_symm_apply raw) c) _)
  rw [digits]
  have ofCast {m n : ℕ} (h : m=n) (v : Fin n → Bool) : List.ofFn (v ∘ Fin.cast h)=List.ofFn v := by
    subst n
    rfl
  exact ofCast (width f c) (raw c)

/-- The signed product of the private checks is the product over the
decoded history's actual dispatch. This holds on every proposed bank,
even when a check rejects it. -/
theorem bank_symm_weight (f : Fields) (raw : (c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool) :
    let J := observed S prep cells owner base table f
    (restored(f)).privateWeight ((bank S prep cells owner base table size width f).symm raw) =
      J.privateWeight ((J.bankEquiv (Equiv.refl _) (size f.2.1) (width f)).symm raw) := by
  let keep (A B : At S (prep.symm f)) (eqn : A=B) (v : B.Private) :
      A.privateWeight ((Equiv.cast (congrArg JoinedCells.Private eqn)).symm v) = B.privateWeight v := by
    subst B
    rfl
  exact keep _ _ (join_symm S prep cells owner base table f) _

open DiagonalTallyCellReports

/-- Any actual comparison of the received owner reports on the source-indexed
dispatch supplies the report image on the unmodified native pre-call prefix.
Its private vector is the inverse image of the very same bank. -/
noncomputable def reportImage (f : Fields) (raw : (c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool)
    {layout : Fin (R+1) → ReportLayout} (ss : ∀ u, List (AssignedCell (layout u)))
    (rr : ∀ u, ReportAssignments ((ss u).map AssignedCell.report)) :
    let J := observed S prep cells owner base table f
    J.ReportImage ((J.bankEquiv (Equiv.refl _) (size f.2.1) (width f)).symm raw) ss rr →
    (restored(f)).ReportImage ((bank S prep cells owner base table size width f).symm raw) ss rr := by
  intro J image
  let keep (A B : At S (prep.symm f)) (eqn : A=B) (v : B.Private) (view : B.ReportImage v ss rr) :
      A.ReportImage ((Equiv.cast (congrArg JoinedCells.Private eqn)).symm v) ss rr := by
    subst B
    exact view
  exact keep _ J (join_symm S prep cells owner base table f) _ image

end RoutingISA.Evaluator.PreparedOwned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenSiteRealization

/-! # The charged reader on one physical site table and one initialized signed seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing Packing.DeckGrid Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew GridHosts TeamContraction ProcessorSlots TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator ResiduePins ResidueIndex ResidueBox
open VPVNP.BurstRAM
open scoped Classical BigOperators
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K K₀ : Type} [Field K] [Field K₀] {paid : PaidIdentity K D m}
    {schedule : SiteSchedule paid} (cube : FixedCube K₀) (φ : K₀ →+* K)
    {extra E deg Q₀ A B j cut : ℕ} (scales : EpochScales schedule (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (E+1) deg Q₀ A B j)
    {R r k link rw ec a s copies T d header Q pinWidth pc char : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {common : CommonField paid (φ ∘ cube.table) char k s ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits (k+1)) (b.physical.tally (k+1)) rw pinWidth)
    (plan : SeedPlan schedule (k+1) r d T copies header Q)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
    (data : SiteData R r 64 32 rw a)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "h" => pairedTableParameters (k+1) s
local notation "pins" => (h+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit pins
local notation3 (prettyPrint := false) "free" => data.enrichedFree physical P (k+1) ec link
local notation3 (prettyPrint := false) "G₁" => wiringWith physical P data pins link (k+1) ec fit

variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw)
      (e:=ec) (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
      physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fintype.card (Cube D)) d order position copies).Tables K) {σ : Type} [Fintype σ] (x : σ → Bool)
    (count : (fan schedule)^T*copies=R+1) (hg : 0 < inputBlockWidth r (k+1) (Fintype.card (Cube D)) d)

local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ order position W code sites edges ports table x
local notation3 (prettyPrint := false) "net" => EnrichedTape.network physical fit position free count plan.compiled.machine leaf rfl
local notation3 (prettyPrint := false) "bank" => canonicalBank (G:=G₁) hg (gridRoom G₁ (Fintype.card_pos : 0<tiles))
local notation3 (prettyPrint := false) "codec" => boxPinCodec h reader.rankFits reader.boxFits
local notation "Idx" => Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "alphabet" => BorderVNP.Cube.alphabet scales.α (k+1)
local notation "volume" => ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1) : ℕ)
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
/-- Team numbering of the original algebraic expansion. -/
noncomputable local instance runTeams {j : ℕ} : Fintype (Port (fan schedule) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan schedule) (Fin copies × Unit) j

/-- The expansion uses the chosen frozen verifier, the actual RAM literal and
the canonical substituted bank. On this same site, the two startup modes and
the weighted physical run give the complete residue column. All four numeric
reader conditions follow from the selected seed and the cube packet count. -/
noncomputable def realizationOfDeployedSite
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D:=D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))
    (packet : ∀ q, PacketPlacement (Port (fan schedule) (Fin copies × Unit) T)
      cube.pred alphabet cube.b cube.h cube.copies (net q))
    (packed : ∀ q, (packet q).blocks = BorderVNP.Cube.Physical.blocksFor volume (cube.h*cube.b) (alphabet^(cube.pred+1)))
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros rw 8)
    (modes : ∀ j : Idx, signedContraction (G₁).slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G₁ (signedBody (cube.cubeID paid)) mac data.publicWords data.registers args
          ((codec).encode j) data.limit.val data.burst.val ((k+1)^25) ext u)
    (reject : ∀ (j : Idx) ext, ¬ PositiveExterior G₁ args ((codec).encode j) rw ext →
      (∏ u, positiveMaskedNativeValue G₁ (signedBody (cube.cubeID paid)) mac data.publicWords data.registers args
        ((codec).encode j) data.limit.val data.burst.val ((k+1)^25) ext u)=0)
    (runs : ∀ j : Idx, reader.WiredPinExecution (cube.cubeID paid) SparseExterior.driver G₁ args mac
      data.publicWords data.registers data.limit.val data.burst.val
      (EnrichedTape.assignedPath (cs:=cube.width) physical fit W position free count plan.compiled.machine leaf rfl Y
        chart.preserves_paid Sum.inl hg packet Sum.inr bank)
      (EnrichedTape.assigned (cs:=cube.width) physical fit W position free count plan.compiled.machine leaf rfl Y
        chart.preserves_paid Sum.inl hg packet Sum.inr bank ord) j) :
    reader.Realization (TeamContraction.cutWidth (k+1)+tail) link (Wires.innerWidth r 64 rw ec (rw+1))
      (Wires.Edge r 64 rw ec (rw+1)) := by
  apply EnrichedTape.realizationOfWiredRuns cube φ ord chart reader physical fit W position free count
    plan.compiled.machine leaf rfl hg packet bank (canonical_read (G:=G₁) hg (gridRoom G₁ Fintype.card_pos))
    (cube.cubeID paid) SparseExterior.driver args mac data.publicWords data.registers data.limit.val data.burst.val modes reject runs
  intro raw u
  exact plan.frozen_assigned_reader_bounds physical fit W position code sites edges ports table x free count
    Y chart.preserves_paid Sum.inl hg cube scales b length room batch candidate groups depthEq time small packet
    Sum.inr packed ord raw u chart.degreeSum

local notation3 (prettyPrint := false) "frozenWords" => (plan.execute G₀ order position σ).choose.eval x

/-- The mean packet is the actual selected directory on the prewired rows.
Every later installed literal reads that same row network. The joint history,
substituted pin bank, source ownership and block count are shared. -/
noncomputable def realizationOfFrozenPacketRuns
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D:=D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) scales.α ((scales.τ:ℝ)/5))
    (lit : (G₀).program.length+(TeamContraction.cutWidth (k+1)+tail) = literal scales.α (k+1))
    (hd : 0 < alphabet) (hp : (fieldSewParams G₀ axes d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth schedule (d+1) T+1)) ≃ Fin cells) (gap : ℕ)
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros rw 8) :=
  let physicalPackets := plan.signedPackets count G₀ order position W code sites edges ports table frozenWords (leaf).property
    cube scales.α ((scales.τ:ℝ)/5) calibrated lit hd hp number gap
  plan.realizationOfDeployedSite cube φ scales b ord chart reader physical P fit data W position code sites edges ports
    table x count hp.block length room batch candidate groups depthEq time small (fun q => physicalPackets q)
    (fun q => plan.signedPackets_blocks count G₀ order position W code sites edges ports table frozenWords (leaf).property
      cube scales.α ((scales.τ:ℝ)/5) calibrated lit hd hp number gap q) args mac

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedSignedTerms

/-! # Equation (11.2) on the same chart-specific terms decoded by the signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

/-- The source indexes a tuple of independent original copies under each outer history. -/
noncomputable local instance selectedBatchFinite {fan copies T : ℕ} : Fintype (Port fan (Fin copies × Unit) T) :=
  Replay.batchFinite fan (Fin copies × Unit) T

local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local notation3 (prettyPrint := false) "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation3 (prettyPrint := false) "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

/-- A single term in the selected row and history. Its original witnesses,
public packet, substituted free lanes and table-entry coordinates are those
of the one compiler installation used by the physical evaluator. -/
noncomputable abbrev selectedSignedTerms (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist) : Type :=
  Σ z : Fin ((fan S)^T) → Fin copies → W.Hidden position, (packets q).Passing (tags q z) (banks raw) put

local notation3 (prettyPrint := false) "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

/-- Each selected history has a genuine finite set of passing assignments on its actual packet. -/
@[instance_reducible] noncomputable def selectedSignedTermFinite (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist) :
    Fintype (Term raw q) := by
  letI (z : Fin ((fan S)^T) → Fin copies → W.Hidden position) :
      Fintype ((packets q).Passing (tags q z) (banks raw) put) := (packets q).passingFintype (tags q z) (banks raw) put
  unfold selectedSignedTerms
  infer_instance

/-- Decode on the selected chart with the canonical raw substitution and the
same integer coordinate for each paid or cube scalar, including a zero entry. -/
noncomputable def selectedSignedDecode (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist) :
    let B := dir q cube α ξ calibrated lit hd number gap
    {v : B.Route cube.width × B.Bank // B.Guard (banks raw) v} ≃ Term raw q :=
  signedPinnedPaths plan p fit W position code sites edges ports table words good seeds free count Y chart.preserves_paid
    Sum.inl num hp q cube α ξ calibrated lit hd number gap put (banks raw)

/-- The tally is the original numbered coefficient in the row expansion,
including every selected scalar occurrence and every parameter power. -/
noncomputable def selectedSignedAssigned (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ q : Hist, Term raw q) :=
  EnrichedTape.assigned (Gadget := scalarIDs) p fit W position free count M leaf rfl Y chart.preserves_paid
    Sum.inl hp.block packets put banks ord raw path

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
