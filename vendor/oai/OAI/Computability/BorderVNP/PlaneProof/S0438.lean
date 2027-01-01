module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0239
public import OAI.Computability.BorderVNP.PlaneProof.S0365
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0433B
public import OAI.Computability.BorderVNP.PlaneProof.S0392
public import OAI.Computability.BorderVNP.PlaneProof.S0426B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClock

/-! # Physical clock of the public grouping passes of Section 8

All cable and delivery rows are charged, including the vacant rows in the
producer's rectangle. Only the compact declaration reader and its installer
depend on the binary word widths. The threshold for the entire grouping
stage is independent of the number of processors and of the stored words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Filter TeamScales

/-- Charges for the descriptor scans in `scheduleGroups`, in native execution
order, excluding the two compact binary header passes. -/
def descriptorTicks (l : LabelIndex.Layout) (m : ℕ → ℕ) (z axes : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) :=
  LabelIndex.directoryTicks l z m +
    (NativeIntervals.setup.slots+(4*l.labels^2+2)+(2+l.cableCount*(NativeIntervals.cableStep.slots+1))) +
    (16+5*axes) +
    (CubeLengths.minSetup.slots+CubeLengths.pivot.slots+axes*(CubeLengths.minBody.slots+1)+2) +
    GroupWeights.checkedTicks g t + (CellBanks.setup.slots+l.cells*15+1) +
    (30+(l.labels*l.labels)*(24+27*axes)) +
    (Transmission.DataWriter.setup.slots+l.deliveryCount*(Transmission.DataWriter.step.slots+1)+5) +
    SharedRows.budget g.groups

/-- The native scalar header installer, compact field decoder and dense column
totals use these two binary widths of the physical header. -/
def declarationTicks (p : HeaderDecode.Layout) (dimension selectorBits : ℕ) :=
  (95+dimension+selectorBits+4*p.cw+4*p.rw) +
    (HeaderDecode.cost p+HeaderTotals.cost p.a (p.d*p.d))

/-- The entire descriptor charge is bounded at the original grid size. The
argument only needs the total number of reserved source rows, even when many
final cells are empty. -/
theorem descriptorTicks_le_envelope (l : LabelIndex.Layout) (m : ℕ → ℕ) (z a B V M : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) (hz : l.labels=z+1)
    (cells : g.cells=l.cells) (groups : t.groups=g.groups) (teams : t.r+1 ≤ g.groups)
    (alphabet : g.groups ≤ l.labels) (rows : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1)) :
    descriptorTicks l m z a g t ≤ MeanChoice.scanEnvelope (2048*(a+1)*B) V M l.labels := by
  let N := 1+l.cells+l.cableCount+l.deliveryCount
  let P := (l.labels+1)^6
  let H := (a+1)*N*P
  have np : 1 ≤ N := by dsimp [N]; omega
  have pp : 1 ≤ P := pow_pos (Nat.zero_lt_succ _) _
  have base : N*P ≤ H := by dsimp [H]; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have nH : N ≤ H := (Nat.le_mul_of_pos_right _ pp).trans base
  have pH : P ≤ H := (Nat.le_mul_of_pos_left _ np).trans base
  have sq : (l.labels+1)^2 ≤ P := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have cube : (l.labels+1)^3 ≤ P := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have lsq : l.labels*l.labels ≤ P := (Nat.mul_self_le_mul_self (Nat.le_succ _)).trans (by simpa only [pow_two] using sq)
  have gsq : g.groups*g.groups ≤ H := (Nat.mul_self_le_mul_self alphabet).trans (lsq.trans pH)
  have gteam : g.groups*(t.r+1) ≤ H := (Nat.mul_le_mul_left _ teams).trans gsq
  have gd : g.groups ≤ H := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans gteam
  have td := teams.trans gd
  have one := np.trans nH
  have ap : (a+1)*P ≤ H := by
    dsimp only [H]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ np)
  have aH : a ≤ H := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pp).trans ap)
  have pA : l.labels*l.labels*a ≤ H := by
    rw [Nat.mul_comm _ a]
    exact (Nat.mul_le_mul (Nat.le_succ _) lsq).trans ap
  have label := (LabelIndex.directoryTicks_le l m z hz).trans
    ((Nat.mul_le_mul_right _ (Nat.le_refl (600*N))).trans (Nat.mul_le_mul_left (600*N) cube))
  have labH : LabelIndex.directoryTicks l z m ≤ 600*H := by
    rw [Nat.mul_assoc] at label
    exact label.trans (Nat.mul_le_mul_left 600 base)
  have sh := SharedRows.budget_le g.groups
  change SharedRows.budget g.groups ≤ 91*(g.groups+1)^2 at sh
  have shH := sh.trans (Nat.mul_le_mul_left 91 ((Nat.pow_le_pow_left (Nat.succ_le_succ alphabet) 2).trans (sq.trans pH)))
  have lc : l.cells ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have le : l.cableCount ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have ld : l.deliveryCount ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have ls := lsq.trans pH
  unfold descriptorTicks
  rw [GroupWeights.checkedTicks_eq _ _ groups,cells,pow_two]
  change LabelIndex.directoryTicks l z m + (28+(4*(l.labels*l.labels)+2)+(2+l.cableCount*23)) +
    (16+5*a)+(24+2+a*11+2)+
    (124+13*g.groups+21*(g.groups*g.groups)+13*l.cells+13*(t.r+1)+12*(g.groups*(t.r+1)))+
    (52+l.cells*15+1)+(30+(l.labels*l.labels)*(24+27*a))+(41+l.deliveryCount*43+5)+
    SharedRows.budget g.groups ≤ _
  have expand : (l.labels*l.labels)*(24+27*a) = 24*(l.labels*l.labels)+27*(l.labels*l.labels*a) := by ring
  rw [expand]
  calc
    _ ≤ 2048*H := by omega
    _ ≤ MeanChoice.scanEnvelope (2048*(a+1)*B) V M l.labels := by
      unfold H MeanChoice.scanEnvelope
      have h := Nat.mul_le_mul_left (2048*(a+1)) (Nat.mul_le_mul_right P rows)
      dsimp only [N,P]
      simpa only [Nat.mul_assoc] using h

/-- Binary work is linear in the installed field width and quadratic in the
symbol alphabet, including every lower-triangle padding cell. -/
theorem declarationTicks_le (p : HeaderDecode.Layout) (n bits w : ℕ) (hn : n ≤ p.a)
    (cw : p.cw ≤ w) (rw : p.rw ≤ w) :
    declarationTicks p n bits ≤ 256*(p.a+bits+1)*(p.d+1)^2*(w+1) := by
  change 95+n+bits+4*p.cw+4*p.rw+
    (77+(4+p.cw*12+1+3+(4+((p.d*p.d*p.a)*(3+(4+p.rw*12+1+3+1+1)+3+1)+1)))+
      (3+p.a*(7*(p.d*p.d)+7))) ≤ _
  calc
    _ ≤ 95+p.a+bits+4*w+4*w+
      (77+(4+w*12+1+3+(4+((p.d*p.d*p.a)*(3+(4+w*12+1+3+1+1)+3+1)+1)))+
        (3+p.a*(7*(p.d*p.d)+7))) := by gcongr
    _ ≤ _ := by
      simp only [pow_two]
      ring_nf
      omega

/-- Simultaneous public and word-dependent bounds. Each term is the sum of
actual native pass allowances. The public part uses the original tile and
reserved-row counts and the local part uses the width of the machine word. -/
theorem eventually_scheduleTicks {α ξ : ℝ} (hα : 0 < α) (a bits B C D : ℕ) (small : α*a < 1/10^6) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V M z w : ℕ) (l : LabelIndex.Layout) (m : ℕ → ℕ)
      (g : GroupWeights.Layout) (t : TeamNative.Layout) (p : HeaderDecode.Layout),
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) → (M:ℝ) ≤ (n:ℝ)^(1/100:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → g.cells=l.cells → t.groups=g.groups →
      t.r+1 ≤ g.groups → g.groups ≤ l.labels → p.d=g.groups → p.a=a →
      p.cw ≤ w → p.rw ≤ w → w ≤ logWidth r n ^ D →
      (descriptorTicks l m z a g t:ℝ) ≤ publicWork a α r n R ∧
      (declarationTicks p (a-1) bits:ℝ) ≤ (512*(a+bits+1):ℕ)*localWork a D α ξ r n R := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small (2048*(a+1)*B) C,eventually_ge_atTop 1] with n bound hn
  intro r R V M z w l m g t p hr hR Vcap Mcap rows Z hz cells groups teams alph d axes cw rw width
  constructor
  · have h := descriptorTicks_le_envelope l m z a B V M g t hz cells groups teams alph rows
    rw [Z] at h
    have cap := (Nat.cast_le (α:=ℝ)).mpr h |>.trans (bound r V M hr Vcap Mcap).le
    unfold publicWork
    norm_num1 at cap ⊢
    linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  · have cap := declarationTicks_le p (a-1) bits w (by omega) cw rw
    let L := logWidth r n^D
    have lp : 1 ≤ L := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
    have wp : w+1 ≤ 2*L := by change w ≤ L at width; omega
    have dz : p.d+1 ≤ Routing.labelCount a α n+R := by omega
    have pos : 1 ≤ Routing.labelCount a α n+R := by omega
    have top := (Nat.pow_le_pow_left dz 2).trans (Nat.pow_le_pow_right pos (by decide : 2≤10))
    have b := cap.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ top) wp)
    rw [axes] at b
    have cast := (Nat.cast_le (α:=ℝ)).mpr b
    push_cast at cast ⊢
    unfold localWork
    dsimp only [L] at cast
    push_cast at cast
    nlinarith only [cast,show 0 ≤ ((512:ℝ)*(a+bits+1))*(exterior ξ r n:ℝ)*(logWidth r n:ℝ)^D by positivity]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedProgram

/-! # The fixed signed team program of Sections 8 and 11 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0131 (scan Indexing Indexing.lookup Indexing.advance ownerCode)

private theorem mode_program_returns (xs : List Mode) : (program xs).withoutAccept = true := by
  have hc (a : Mode) : a.code.withoutAccept=true := by cases a <;> rfl
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [program,Code.withoutAccept,hc,ih,Bool.and_self]

private theorem scan_returns (key : Reg) (advance : Code) (ha : advance.withoutAccept=true)
    {k : ℕ} (branches : Fin k → Code) (hb : ∀ j,(branches j).withoutAccept=true) :
    (scan key advance branches).withoutAccept=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scan,Code.withoutAccept,hb,ha,ih (branches ∘ Fin.succ) (fun j ↦ hb j.succ),Bool.and_self]

private theorem lookup_returns (idx : Indexing) {k : ℕ} (branches : Fin k → Code)
    (hb : ∀ j,(branches j).withoutAccept=true) : (Indexing.lookup idx branches).withoutAccept=true := by
  have ha : (Indexing.advance idx).withoutAccept=true := by cases idx <;> rfl
  simp only [Indexing.lookup,Code.withoutAccept,scan_returns _ _ ha _ hb,Bool.and_self]

/-- Every compiled packet layout and the full selector dispatch return to the
enclosing group scan, including the final selector comparison. -/
theorem ownedPacket_returns (n b h K s : ℕ) : (ownedPacket n b h K s).withoutAccept=true := by
  have dp : (scatterPacket n b h K s).withoutAccept=true := by
    unfold scatterPacket dispatch
    apply lookup_returns
    intro k
    apply lookup_returns
    intro i
    simp only [ownerCode,Code.withoutAccept,mode_program_returns,Bool.and_self]
  simp only [ownedPacket,ownedPrefix,copySelectors,Code.withoutAccept,dp,mode_program_returns,
    show startPacket.withoutAccept=true by decide,show decodeOwner.withoutAccept=true by decide,Bool.and_self]

end Cube.Scatter

namespace Cube.TeamRows

open RoutingISA BorderVNP.Cube.Scatter
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0114 (singleTail)

/-- The complete two-sided traversal contains only returning or rejecting
instructions, regardless of the dimension and the fixed finite cube tables. -/
theorem ownedGroups_returns (n b h K s : ℕ) : (ownedGroups n b h K s).withoutAccept=true := by
  have pf (k : ℕ) : (Owned.packetFilter k).withoutAccept=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && ((Owned.packetFilter k).withoutAccept && true))=true; rw [ih]; rfl
  have sf (k : ℕ) : (singleTail k).withoutAccept=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && (true && (singleTail k).withoutAccept))=true; rw [ih]; rfl
  have pc : (Owned.packetCandidate n).withoutAccept=true := by
    change (true && (Owned.packetFilter n).withoutAccept) = true
    rw [pf]; rfl
  have sc : (Owned.singleCandidate n).withoutAccept=true := by
    change (true && (true && (singleTail n).withoutAccept)) = true
    rw [sf]; rfl
  have lit (x : ℕ) : (Constants.literal (Constants.digits x)).withoutAccept=true :=
    (Constants.literal_unsigned _).2
  have pa : (OwnedRowSetup.parameters n b h K s).withoutAccept=true := by
    simp only [OwnedRowSetup.parameters,Code.block,Code.withoutAccept,lit,Bool.and_self]
  have ph (x : ℕ) : (LocalRow.pushLiteral x).withoutAccept=true := by
    simp only [LocalRow.pushLiteral,Code.withoutAccept,lit,show (LocalRow.push 58).withoutAccept=true by decide,Bool.and_self]
  simp only [ownedGroups,startVertices,finishVertices,scan,body,select,strictRole,diagonalRole,
    OwnedStages.strictSide,OwnedStages.diagonalSide,OwnedStages.strictScatter,OwnedStages.packetStage,
    OwnedStages.doubleStage,OwnedStages.singleStage,OwnedRowSetup.packet,OwnedVertex.vertexRow,
    Owned.rowLoop,LocalRow.strictChecked,LocalRow.diagonalChecked,LocalRow.setup,LocalRow.prime,LocalRow.metadata,
    DeclaredRow.strict,SingleTally.oriented,SingleTally.row,Code.block,Code.withoutAccept,pc,sc,pa,
    ownedPacket_returns,ph,Bool.and_self,Bool.and_true,Bool.true_and]
  rfl

end Cube.TeamRows

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- One fixed native signed team program for the given finite cube identity.
All tables depending on the input length are initialized from the ordinary
literal and broadcast streams or computed by its linked word instructions. -/
noncomputable def signedProgram {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) : Code :=
  signedAssembly id (TeamRows.ownedGroups n b h K s)

/-- Acceptance by the actual fetched word program is equivalent to a
normal return of the complete signed evaluator on the exact choice tape. -/
theorem signedProgram_execute_iff {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((signedProgram id).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (signedProgram id) bank m es t mt) ∧ es.map TeamRAM.Event.choices=bits :=
  signedAssembly_execute_iff id (TeamRows.ownedGroups_returns ..)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativePort

/-! # Physical numbering of the true grouped seed ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch TeamContraction Packing Shortening Shortening.PublicCapacity
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ}

/-- The original finite array has one grouped port per tile of the selected cover. -/
theorem seedPortCount (d : ℕ) : GridHosts.tileCount (Fintype.card (Cube D)) d = CoverScale.sites (Cube D) (d+1) := by
  simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The initial cable directory and its logarithmic words fit at the actual
selected cover, uniformly in the number of teams. -/
theorem eventually_native_bottom_range {a x : ℕ} (scales : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let L := logWidth r n
      1≤L ∧ (boundaryShape S start 0).edges ≤ 2^(60*L) := by
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr start L
  have log : 1≤L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have pow : 2*n*r ≤ 2^L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have fit : r*n ≤ 2^(60*L) := (show r*n ≤ 2*n*r by nlinarith).trans
    (pow.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨log,(show (boundaryShape S start 0).edges ≤ (boundaryShape S start 0).volume (CoverScale.sites (Cube D) start)
    by dsimp only [Shape.volume]; omega).trans (((rows r hr).1 0 (Nat.zero_le _)).trans fit)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenVirtualMeasured

/-! # Population and address bounds from the actual measured normalized stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Epoch Epoch.Round
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
private abbrev Seed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed I Bin d' ↪ Fin (2^bbits)) (seed : Seed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed I Bin d'))
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed I Bin d' × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 "G₀" => (s.result e q).pack.layout

/-- The measured geometry discharges even the bound on empty clipped bands'
original bin ordinals. The neighborhood multiplier is fixed before the input
stage or histogram, and the stage may use a larger shared word budget. -/
theorem frozenMeasuredSourceData (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (old : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (ends : Views.EndpointData G₀ F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    {factor T M B : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ B)
    (room : HookTape.sourceRoom e (0,false) M B < 2^w) :
    HookTape.SourceData pop code s.perm e seed.toEmbedding (Views.literalFields F literal) counts occupied
      (raw child) s.slot s.bin s.positive (0,false) q oldSite portID sID (fun _ => 0) x
      (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) M B := by
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  have birth := s.birthTileCap_of_children e q data cert hT childCap
  have pool := (measured_population_cap (I := I) (B := Bin) e radius).choose_spec hk child s measure q _ _ _ birth
  refine HookTape.virtualSourceData pop code s.perm e seed.toEmbedding F literal counts occupied
    (raw child) s.slot s.bin s.positive (0,false) q oldSite portID
    (fun v => productAddress d' ((s.result e q).site v)) x lit _ _ M B old.population old.widths ?_
    ends enabled hist ?_ room
  · intro a
    exact (CutCircuit.dense_count (raw child).layout s.slot s.bin a).symm.le.trans ((pool a).trans binsFit)
  · intro t
    exact (Nat.le_add_left _ 1).trans ((cap t).trans recordsFit)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenProgramSchemas

/-! # Complete frozen public schemas through a selected combining path

At each active level the child directory is copied exactly once for each
branch of the parallel node. Its new record blocks use the node's genuine
tile/bin seed type and the same nested exterior-port naming as the named
private-program replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicDenseReceipt PackedHistoryCircuit.Normalized

variable {D m b : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {h H ν : ℝ}
    (path : SourcePath b e h H ν) (last high k : ℕ) (E : ℕ → ℕ) (np w : ℕ)

/-- The actual public seed type of the stage that writes the new intrinsic rows. -/
noncomputable abbrev Seeds (i : Fin b) :=
  PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1))

/-- One active selected node, with the exact public joined edge and port capacities. -/
noncomputable def innerRound (i : Fin b) (prior : Format) : Format :=
  Format.round e (Seeds path last high i) k (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w prior

/-- The installed frozen format at each level of this finite path. An index past its end
refers to the terminal format, so only the path's actual stages introduce fresh rows. -/
noncomputable def inner (base : Format) : ℕ → Format
  | 0 => base
  | j+1 => let prior := inner base j
           if hj : j < b then innerRound path last high k E np w ⟨j,hj⟩ prior else prior

/-- The source state includes exactly its existing chronology before the first node. -/
@[simp] theorem inner_zero (base : Format) : inner path last high k E np w base 0 = base := rfl

/-- At every attained physical stage, the next format is its four-way public node schema. -/
theorem inner_next (base : Format) (i : Fin b) :
    inner path last high k E np w base (i.val+1) =
      innerRound path last high k E np w i (inner path last high k E np w base i.val) := by
  rw [inner,dite_eq_left i.isLt]

/-- Stages beyond the finite path have no associated physical node. -/
theorem inner_past (base : Format) {j : ℕ} (hj : b ≤ j) :
    inner path last high k E np w base (j+1) = inner path last high k E np w base j := by
  rw [inner,dite_eq_right (Nat.not_lt.mpr hj)]

/-- The product-copy port rectangle agrees numerically with the true nested port shape. -/
theorem nested_ports (k np : ℕ) (j : ℕ) : Parallel.nestedCapacity k np j = k^j*np := by
  induction j with
  | zero => simp [Parallel.nestedCapacity]
  | succ j ih => rw [Parallel.nestedCapacity,ih,pow_succ',Nat.mul_assoc]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkNamedKernel

/-! # The fixed work-augmented inner compiler on the actual named schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

/-- Static seed code chosen before the scheduler's children and guesses. -/
noncomputable abbrev widthSeed (i : Fin b) : (Seeds i) ≃ Fin (Fintype.card (Seeds i)) :=
  r.directorySeed i

/-- Native work kernel before the schedule's histogram coordinate reindexing. -/
noncomputable def widthNode (i : Fin b) : Frame (LocalPins k (Words i.val) ((Seeds i) × Fin e.count × Fin w))
    (Result (Words (i.val+1))) :=
  jointAt (n := Fintype.card (Seeds i)) (A := Seeds i) (Old := src.StatePins last high V E w i.val)
    (B := Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (src.asPath.depth last high (i.val+1)+1) ⊕ ↥(src.catalog (i.val+1)))
    (V := V i.val) (V' := V (i.val+1)) (E := E (i.val+1)) (k := k) (w := w) e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i) (nodes i)

/-- Gate family used by the inner physical tree. Profile wires are reindexed
in precisely the order of the normalized program's own codec. -/
noncomputable def widthSteps : Steps k b (fun j => Words j) Pins :=
  fun j hj => scheduled (r.widthNode header rect fits ⟨j,hj⟩)
    (pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin) (depth := src.asPath.depth last high)
      (e := e) (fun _ => w) ⟨j,hj⟩) id


end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end
