module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0465B
public import OAI.Computability.BorderVNP.PlaneProof.S0466
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0445B
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0378

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTerminalRoster

/-! # Terminal packet-source volume of the routed seed and selected history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal Diagonal.ExternalSew TeamScales Filter CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- The row count of the routed seed grid is part of the actual bottom physical rectangle. -/
theorem seed_tiles_le (depth : ℕ) :
    GridHosts.tileCount (Fintype.card (Cube D)) depth ≤ physicalRows (boundaryShape S (depth+1) 0) := by
  have eqn : GridHosts.tileCount (Fintype.card (Cube D)) depth = CoverScale.sites (Cube D) (depth+1) := by
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  rw [eqn]
  exact Nat.le_add_right _ _

/-- Reserved bit pins of the final binding writer, including all zero-width candidates. -/
theorem final_payload_le (shape : Shape) (cells original live w : ℕ) :
    Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤
      9*routingRows shape cells original live*w := by
  have h : (shape.edges+4*live)*2+live ≤ routingRows shape cells original live := by
    unfold routingRows CellAddressCircuit.count; omega
  simp only [FinalTies.Row,Subdivision.Gates.Old,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  exact (Nat.mul_le_mul_right (9*w) h).trans_eq (by ring)

local notation3 "q" => Fintype.card (Cube D)

/-- The genuine bottom frame may reserve up to a fixed number of disabled slots per tile.
The cumulative chronological record source, all its bit pins, and the actual final binding
rows fit the terminal routing rectangle times a quadratic logarithm. The fixed constant is
chosen before the input length, number of teams, public row IDs and hidden verifier. -/
theorem eventually_seed_roster {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
        (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ H*GridHosts.tileCount q depth → ∀ cells original live : ℕ,
        let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
        let G := epoch S start w base T
        let shape := boundaryShape S start T
        let L := FinalTies.tieSchema (shape.edges+4*live) live w
        G.schema.rows.length+tagWords G.schema+L.rows.length+tagWords L+
          Fintype.card G.Payload+Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤
          C*routingRows shape cells original live*(logWidth r n)^2 := by
  let seedCap := 9*(2+2*Fintype.card (Direction q))+H
  obtain ⟨C,counts⟩ := eventually_measures S scale seedCap
  refine ⟨3*C+550,?_⟩
  filter_upwards [counts,eventually_ge_atTop 1] with n use hn
  intro r hr start depth T w qe qa order position channels groups copies holes vacant cells original live base G shape L
  let log := logWidth r n
  let R := routingRows shape cells original live
  have pos : 0 < start := Nat.succ_pos _
  have d : depth+1 = start := by change start-1+1 = start; omega
  have tiles : GridHosts.tileCount q depth ≤ physicalRows (boundaryShape S start 0) := d ▸ seed_tiles_le S depth
  have one : 1 ≤ log := by
    rw [show log = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have measured (M : Measure) : M.count G ≤ C*R*log^2 := by
    apply use r hr base M ?_ cells original live
    exact (Seed.bottom_measure_le n r order position channels groups copies holes w H M vacant).trans
      (Nat.mul_le_mul_left _ tiles)
  have row : G.schema.rows.length ≤ C*R*log^2 := measured .rows
  have tag : tagWords G.schema ≤ C*R*log^2 := measured .words
  have payload : Fintype.card G.Payload ≤ C*R*log^2 := measured .payload
  have front : L.rows.length+tagWords L ≤ 10*R*log^2 :=
    (final_roster_le shape cells original live w).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ one))
  have pin := final_payload_le shape cells original live w
  have square : log ≤ log^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right log one
  have last : Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤ 540*R*log^2 := by
    exact pin.trans ((Nat.mul_le_mul_left (9*R) (Nat.mul_le_mul_left 60 square)).trans_eq (by ring))
  rw [show (3*C+550)*R*log^2 = 3*(C*R*log^2)+10*R*log^2+540*R*log^2 by ring]
  omega

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalGeometryStripe

/-! # Geometry-stripe placement at the selected RAM word on the true processor literal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Packing PackedHistoryCircuit.Normalized
open GeometryAdviceRate TeamContraction TeamContraction.ProcessorSlots VPVNP

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete physical program prefix, the geometry bit stripe and the
original private half-literal occupy disjoint parts of the same processor
word. The charged packet is serialized at the true joint-schedule width.
The result holds for each fixed signed or field-valued hardware program. -/
theorem JointSchedule.eventually_geometry_literal_stripe (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (power : E+2 ≤ dlog) (p : UniversalMachine.Program) (args regs : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      ∀ bits : ℕ, bits ≤ r*width n (95/100:ℝ) →
        entryLiteral p (w+1) n (prefixCapacity r args regs w n+1) < literal s.α n/4 ∧
        bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal s.α n/8 ∧
        literal s.α n/4+stripeWidth bits r ≤ literal s.α n-literal s.α n/2 := by
  let C := (UniversalMachine.programPrefix p).length+(args+regs+12)+12+16
  have exponent : 0 < 1-(s.α:ℝ)/3 := by linarith only [s.alpha_small]
  filter_upwards [b.eventually_lengths 0,eventually_ge_atTop 1,
    eventually_le_rounded_width (by linarith only [s.tau_small,s.alpha_small] : (s.τ:ℝ)/2000 < 1-(s.α:ℝ)/3) exponent
      (by norm_num : (0:ℝ) < 1/8) C,
    eventually_le_rounded_width (by linarith only [s.alpha_small] : (95/100:ℝ) < 1-(s.α:ℝ)/3) exponent
      (by norm_num : (0:ℝ)<1) 16,
    eventually_le_rounded_width exponent exponent (by norm_num : (0:ℝ)<1) 8] with n lengths hn head stripe floor
  intro r w bits paid
  let L := logWidth r n
  let pre := entryLiteral p (w+1) n (prefixCapacity r args regs w n+1)
  have hr := stretch_one b.ρ n
  have hL : 1 ≤ L := (indexWidths hr hn).1
  have smallW : (w:ℝ) ≤ (n:ℝ)^((s.τ:ℝ)/2000) := by
    change ((L^(E+2):ℕ):ℝ) ≤ _
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ (by exact_mod_cast hL : (1:ℝ) ≤ L) power).trans lengths.logs
  have Lw : L ≤ w := Nat.le_self_pow (by omega : E+2 ≠ 0) L
  have wpos := hL.trans Lw
  have preW : pre ≤ C*w := calc
    _ ≤ (UniversalMachine.programPrefix p).length + (args+regs+12)*w + 12*L+16 := prefix_le p args regs w hr hn
    _ ≤ (UniversalMachine.programPrefix p).length*w + (args+regs+12)*w + 12*w+16*w :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ wpos) _) (Nat.mul_le_mul_left 12 Lw))
        (Nat.le_mul_of_pos_right _ wpos)
    _ = _ := by simp only [C,Nat.add_mul]
  have preScale : (pre:ℝ) ≤ (C:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) :=
    (show (pre:ℝ) ≤ (C:ℝ)*w by exact_mod_cast preW).trans
      (mul_le_mul_of_nonneg_left smallW (Nat.cast_nonneg _))
  have litRoom : 8*pre ≤ literal s.α n := by
    change (C:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) ≤ (1/8:ℝ)*literal s.α n at head
    exact_mod_cast (show (8:ℝ)*pre ≤ literal s.α n by linarith only [preScale,head])
  have low : 8 ≤ literal s.α n := by simpa only [Real.rpow_zero,mul_one,one_mul,literal,←Nat.cast_ofNat (R := ℝ),Nat.cast_le] using floor
  have nOne : (1:ℝ) ≤ n := by exact_mod_cast hn
  have count : 1 ≤ width n (95/100:ℝ) := Nat.le_floor (by simpa using Real.one_le_rpow nOne (by norm_num : (0:ℝ) ≤ 95/100))
  have str : stripeWidth bits r ≤ width n (95/100:ℝ) := max_le count ((ceilDiv_le_iff_le_mul hr).mpr paid)
  have bound : 16*width n (95/100:ℝ) ≤ literal s.α n := by
    have rounded : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(95/100:ℝ) := Nat.floor_le (by positivity)
    have rhs : (16:ℝ)*(n:ℝ)^(95/100:ℝ) ≤ (literal (s.α:ℝ) n:ℝ) := by
      simpa only [literal,one_mul] using stripe
    have cap : (16:ℝ)*width n (95/100:ℝ) ≤ literal s.α n :=
      (mul_le_mul_of_nonneg_left rounded (by norm_num : (0:ℝ) ≤ 16)).trans rhs
    exact_mod_cast cap
  exact ⟨by change pre < _; omega,stripe_capacity bits hr,by omega,by omega⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoom

/-! # The complete selected signed-task address space on the joint diagonal schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ}

/-- A single cutoff precedes the choice of the actual chart, its reader
board, every owned cell, and every terminal history. It fits the complete
signed allocation selected from the physical seed and public geometry.
The input ceiling on the preceding geometry is its allocated high-water
address, as supplied by the selected cover workspace theorem. -/
theorem JointSchedule.eventually_signed_physical_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let bundles := (epochCopies S)^T*V
      let axes := Fintype.card (Epoch.Cube D)
      let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
      let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
      let lim := f (adviceScale b.σ b.ρ n)
      let pin := lim+6
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ (dir : Directory.Layout) (next profile program outputs codeWidth : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile program outputs codeWidth W
        base≤2*r*n →
        let p := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := p.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (geometry : GeometryDirectories)
          {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
          {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
          [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
          (reader : ChosenReader chart R r W W W pin),
          reader.charge≤c*(lim+1)^k →
          let par := pairedTableParameters (l+1) size
          let expBits := Nat.clog 2 (r*(2*l+1)+1)
          let labels := Fintype.card (G.Entry ⊕ ι)
          let query := Fintype.card (Board.Physical par pin W (G.Entry ⊕ ι))
          let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
          let params := physicalParameters arena geometry n bundles marked par expBits labels W
            (headerFactor*logWidth r n) body
          let task : SignedTaskArena.Layout := ⟨arena,id,params⟩
          let envelope := C*(r*n+1)^power
          p.Le envelope ∧ task.ScalarRoom W query guesses reader.gates envelope ∧
            task.endAddress W query guesses reader.gates < 2^W := by
  obtain ⟨C,power,parameters⟩ := parameters_polynomial cube.pred cube.b cube.h cube.copies cube.width
  refine ⟨C,power,?_⟩
  filter_upwards [b.eventually_signed_source_sizes cube,b.eventually_reader_physical_room (aux:=aux) (q:=q) f hf c k,
    eventually_signed_word cube.pred cube.b cube.h cube.copies cube.width C power E,eventually_ge_atTop 1]
    with n primitive readers word hn
  intro l eqn r R W X symbols start V T cells cables bundles axes marked body lim pin seed dir next profile
    program outputs codeWidth base baseFits p arena id geo size ord common chart prime alg reader charge
    par expBits labels query guesses params task envelope
  have hr := stretch_one b.ρ n
  have data := primitive dir next profile program outputs codeWidth baseFits
  have board := (readers l eqn chart reader charge).1
  have markedRoom := mark_room_of_seed s hn hr seed
  have nz : n+1≤r*n+1 := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hr) 1
  obtain ⟨cubeFit,allFit⟩ := parameters n (r*n+1) p (Nat.succ_pos _) nz data.1 id geo bundles marked par
    expBits labels W (headerFactor*logWidth r n) body query guesses reader.gates data.2 markedRoom
    board.powerSlots board.parameters board.gadgets board.word board.queryBits board.choiceBits board.gates
  have fitted := word r hr p task W query guesses reader.gates cubeFit rfl allFit
  have wordSize : W=logWidth r n^(E+2) := (b.sizes hn).2.2.1
  exact ⟨cubeFit,allFit,fitted.trans_eq (congrArg (fun k : ℕ => 2^k) wordSize.symm)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallySelectedOperands

/-! # Native selection and materialization of all cell and cube operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation DiagonalTallyMaterialize
open DiagonalTallyPacketEmit DiagonalTallyRAM

/-- Exact bound for the consecutive finite cube lookup and the five-word suffix writer. -/
def selectedOperandsTicks (count width : ℕ) :=
  DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    count*(2*(descStep.slots+1)+11)+(count*width)*(refStep.slots+1+8)+
    (DiagonalTallyCubeSuffix.setup.slots+count*(DiagonalTallyCubeSuffix.step.slots+1)+1+
      (writeFrame 15 62 63 35).slots)

/-- From the real packet bits and owned-vertex triples, execute both consecutive native
programs. The source supplied to the allocator now contains the IDs of those very
selected cube table entries. All previously routed common fields below the fresh
lookup area survive except the designated runtime count. -/
theorem ReportAllocation.selectedOperands {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (a : ReportAllocation pre post banks l cs q) {w n b h K s count : ℕ} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w) (visits : Fin count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (D triples recipes trueAddr table : ℕ)
    (fp : (pub 0).val=l.frame) (vertices : count ≤ post.bound.vertices)
    (digits : argumentWidth n b h K s ≤ post.bound.cubeWidth)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (oneLo : banks.bankStart ≤ trueAddr) (oneHi : trueAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (frameRoom : l.frame+101<post.start) (room : post.fresh<2^w)
    (h47 : (m (l.frame+47)).val=table) (tableFit : table+2^argumentWidth n b h K s ≤ post.start)
    (tableRead : ∀ k<2^argumentWidth n b h K s,(m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (z : (m l.zeroAddr).val=0) (o : (m trueAddr).val=1)
    (banksAt : ∀ i,VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (sourceLo : ∀ i,∀ r∈recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base l.zeroAddr trueAddr<post.start)
    (wordFit : ∀ i,l.parameters+id ((visits i).entry D)<2^w) :
    let packet := {(post.packetFrame count triples recipes l.zeroAddr trueAddr (Fintype.card (Vertex (n+1))))
      with width := argumentWidth n b h K s}
    let cells := cellOperands cs q
    let suffix := post.suffixFrame cells.length count l.zeroAddr l.parameters
    let os := cells++suffix.packetOperands l.frame trueAddr (fun i => id ((visits i).entry D))
    packet.resident (readings pub) (readings m) → packet.Fits (readings m) w l.frame →
    packet.recipeAt (readings m) n b h K s →
    (∀ i, (visits i).tripleAt (readings m) (triples+3*i.val)) →
    suffix.resident l.frame (readings m) →
    ∃ es t mt, Runs pub mac (.seq producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands) bank m es t mt ∧
      traceCost es ≤ selectedOperandsTicks count (argumentWidth n b h K s) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      DiagonalTallyMaterialize.supplied mt post.fresh post.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ post.bound.operands ∧
      (∀ k,operandReads post.descriptors os k → outsidePointers l.frame k ∧ k≠l.frame+34) ∧
      ∀ k, k<post.start → k≠l.frame+35 → mt k=m k := by
  intro packet cells suffix os packetAt packetRoom recipeAt triplesAt suffixAt
  have ⟨_,gap,ids,packed,refs,desc⟩ := post.lookup_separated vertices
  have refRoom : post.lookupRefs+count*argumentWidth n b h K s ≤ post.ids :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left count digits) _).trans gap
  have lower : post.start ≤ post.ids := by simp only [AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have hw : 0<w := by
    by_contra! bad
    have eq : w=0 := by omega
    rw [eq,pow_zero] at room
    omega
  obtain ⟨first,u,mu,run₁,cost₁,selected,keep,tr₁⟩ := producePacketIDs_runs_separated pub mac bank m packet visits id
    table post.ids D packetAt (fp ▸ packetRoom) recipeAt triplesAt banksAt z o sourceLo (fp ▸ h47)
    (fp ▸ suffixAt.2.2.2.1) tableRead tableFit refRoom (by change post.ids+count<2^w; omega)
  have word (k : ℕ) (low : k<post.start) : readings mu k=readings m k :=
    congrArg Fin.val (keep k (.inl low))
  have suffixAt' : suffix.resident (pub 0).val (readings mu) := by
    rw [fp]
    simp only [DiagonalTallyCubeSuffix.Frame.resident,word _ (show l.frame+35<post.start by omega),
      word _ (show l.frame+46<post.start by omega),word _ (show l.frame+44<post.start by omega),
      word _ (show l.frame+71<post.start by omega),word _ (show l.frame+81<post.start by omega),
      word _ (show l.frame+95<post.start by omega)]
    exact suffixAt
  obtain ⟨bound,idSpace⟩ := post.suffix_room a.cellCount vertices l.zeroAddr l.parameters
  obtain ⟨last,t,mt,run₂,cost₂,image,tr₂⟩ := DiagonalTallyCubeSuffix.appendCubeOperands_runs suffix pub mac u mu
    suffixAt' (by rw [fp]; omega) (bound.trans room) (by change post.ids+count<2^w; omega)
  rw [fp] at image
  have prefit : pre.start ≤ post.start := by have := a.preBefore; rw [pre.footprint] at this; omega
  have ptr : (mu (l.frame+82)).val=trueAddr := by
    change readings mu (l.frame+82)=_
    rw [word _ (by omega)]
    have he := packetAt.2.2.2.2.2.2.1
    change (m ((pub 0).val+82)).val=trueAddr at he
    exact fp ▸ he
  have z' : (mu l.zeroAddr).val=0 := (word _ (by omega)).trans z
  have o' : (mu trueAddr).val=1 := (word _ (by omega)).trans o
  have old' := a.supplied_after_lookup m mu count zeroLo zeroHi old vertices keep
  obtain ⟨valid,total,capacity,sep⟩ := a.fullSource mu mt trueAddr (fun i => id ((visits i).entry D)) vertices
    zeroLo zeroHi oneLo oneHi old' ptr z' o' selected wordFit hw image
  refine ⟨first++last,t,mt,run₁.seq run₂,?_,?_,valid,total,capacity,sep,?_⟩
  · rw [show traceCost (first++last)=traceCost first+traceCost last from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add cost₁ cost₂
  · intro e he
    exact (List.mem_append.mp he).elim (tr₁ e) (tr₂ e)
  · intro k low off
    apply Fin.ext
    change readings mt k=readings m k
    rw [image,suffix.image_before _ _ _ off,word k low]
    change k<post.descriptors+5*cells.length
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderKeepInputs

/-! # Actual signed evaluator preparation preserves the chosen reader's inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots
open BorderVNP.Cube BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRows
open BorderVNP.FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation
open CellPacket.Supplement.Batch

variable {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem : Memory w}

/-- A startup word below both placement arrays and the emitted directory survives every epoch and publication, except the true row count. -/
theorem afterEpochs_word {o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {fresh dest clock : ℕ} {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac r pinMem fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) (floor x : ℕ)
    (low : floor ≤ fresh ∧ floor ≤ l.raw ∧ floor ≤ l.scratch ∧ floor ≤ base)
    (lo : x<floor) (ct : x≠(pub 0).val+9) :
    Packing.Directory.ISA.publish slotted (pub 0).val base rows x=pinMem x := by
  rw [Packing.Directory.ISA.publish,Function.update_of_ne ct,Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (by omega))]
  exact (Fin.ext (image.outside x (fun _ _ => by omega) (.inl (by omega)))).trans (geometry.preserved _ (by omega))

/-- The real epoch decoder, private-slot writer and raw directory publisher act
above the boot, gate and index banks except for the published raw row count. -/
theorem afterEpochs {o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {fresh dest clock : ℕ} {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac r pinMem fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) (start : ReaderKept A entries pins boot pinMem pinMem)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (low : A.next ≤ fresh ∧ A.next ≤ l.raw ∧ A.next ≤ l.scratch ∧ A.next ≤ base) :
    ReaderKept A entries pins boot pinMem (Packing.Directory.ISA.publish slotted (pub 0).val base rows) := by
  apply start.advance
  intro x hx
  exact afterEpochs_word geometry l image base rows A.next x low (hx.below packet index)
    (frame ▸ hx.ne_field (by decide) (by decide))

/-- The complete checked public route keeps every addressed low word except the published transmission count. -/
theorem afterRoute_word (a : CubeArena.Layout) (pub : Arg → Word w) (emit : Transmission.DataWriter.Layout)
    {g : SharedRows.Layout} {start preData preRoute routed : Memory w} {scheduled : ℕ → ℕ}
    (ctrl : ℕ) (axis : Fin (a.n+1)) (group : ∀ x < a.header.header, scheduled x=readings start x)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val ctrl axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings preData))
    (shared : g.Emitted (readings (Transmission.DataWriter.publish emit pub preData)) (readings preRoute))
    (gf : g.frame=(pub 0).val) (gr : g.records=emit.output) (ar : emit.output=a.records)
    (path : ∀ x < a.records, routed x=preRoute x)
    (x : ℕ) (under : x<a.header.header) (count : x≠(pub 0).val+13) : routed x=start x := by
  obtain ⟨hd,_,_,_,_,_,pw,gw,gt,ot,op,ph,hr⟩ := a.group_order
  rw [path _ (by omega)]
  apply Fin.ext
  exact (CubeArena.emitted_before_records emit pub preData shared gf gr x (by omega) count).trans
    ((pair.outside x (.inl (by change x<a.pairDirectory; omega))).trans
      (((a.cellWriter _ ctrl axis).written_outside scheduled a.cells x (.inl (by change x<a.hostDirectory; omega))).trans
        (group x under)))

/-- Low-memory readback of the actual checked public prefix, the installed cell
banks, pair-directory writer, both row emitters and complete returning route. -/
theorem afterRoute (a : CubeArena.Layout) (pub : Arg → Word w) (emit : Transmission.DataWriter.Layout)
    {g : SharedRows.Layout} {start preData preRoute routed : Memory w} {scheduled : ℕ → ℕ}
    (ctrl : ℕ) (axis : Fin (a.n+1)) (group : ∀ x < a.header.header, scheduled x=readings start x)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val ctrl axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings preData))
    (shared : g.Emitted (readings (Transmission.DataWriter.publish emit pub preData)) (readings preRoute))
    (gf : g.frame=(pub 0).val) (gr : g.records=emit.output) (ar : emit.output=a.records)
    (path : ∀ x < a.records, routed x=preRoute x)
    (old : ReaderKept A entries pins boot pinMem start)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (floor : A.next ≤ a.header.header) : ReaderKept A entries pins boot pinMem routed := by
  apply old.advance
  intro x hx
  exact afterRoute_word a pub emit ctrl axis group pair shared gf gr ar path x
    ((hx.below packet index).trans_le floor) (frame ▸ hx.ne_field (by decide) (by decide))

/-- An address below all four control and host outputs survives every actual opening-suffix run, except the owned cell count. -/
theorem afterControls_word (H : OpenSuffix.Inputs) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r m es t mt} (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt) (floor x : ℕ) (low : x<floor)
    (away : x≠(pub 0).val+90)
    (host : let l := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < l.count, ∀ side, l.Owned (readings m) i side → floor ≤ l.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H floor) : mt x=m x := by
  have image : readings mt=H.image (pub 0).val (readings m) := ((OpenSuffix.run H ready).sound run).2
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply OpenSuffix.image_outside
  · dsimp only
    intro i hi side own; exact .inl (low.trans_le (host i hi side own))
  · exact .inl (low.trans_le tables.ranges)
  · exact .inl (low.trans_le tables.bundles)
  · have four := tables.four
    have six := tables.six
    have frameAt := ready.controlBase
    unfold CellControlRows.Layout.outputs
    omega

/-- The four output tables of the padding, host cable, bundle and control block
precede the report scan. The true cable destination of each owned endpoint is
above the reader's inputs. Only field 90 is published in the old frame. -/
theorem afterControls (H : OpenSuffix.Inputs) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r m es t mt} (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt) (old : ReaderKept A entries pins boot pinMem m)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (host : let l := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < l.count, ∀ side, l.Owned (readings m) i side → A.next ≤ l.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H A.next) : ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterControls_word H ready run A.next x (hx.below packet index)
    (frame ▸ hx.ne_field (by decide) (by decide)) host tables

/-- Every word below the receiving cells remains available after the true report guesses, except the sparse descriptor count. -/
theorem afterReports_word {pre : BeforeTasks} {post : AfterTasks} {bank : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {m mt : Memory w}
    (alloc : ReportAllocation pre post bank l cs q) (image : readings mt=applyWrites (readings m) (prepareWrites cs q))
    (x : ℕ) (lower : x<bank.bankStart) (ne : x≠l.frame+35) : mt x=m x := by
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply writes_outside
  intro store hs
  rw [prepareWrites,List.mem_append] at hs
  rcases hs with hc | hc
  · exact Or.inl (lower.trans_le (alloc.aboveBankStart store hc))
  · have eq := List.mem_singleton.mp hc
    subst store
    change x < l.frame+35 ∨ l.frame+35+1 ≤ x
    omega

/-- The actual report writes occupy each assigned cell or a later report bank;
their final one-word publication is at frame field 35. -/
theorem afterReports {pre : BeforeTasks} {post : AfterTasks} {bank : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {m mt : Memory w}
    (alloc : ReportAllocation pre post bank l cs q) (image : readings mt=applyWrites (readings m) (prepareWrites cs q))
    (old : ReaderKept A entries pins boot pinMem m) (frame : l.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count) (space : A.next ≤ bank.bankStart) :
    ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterReports_word alloc image x ((hx.below packet index).trans_le space)
    (frame ▸ hx.ne_field (k:=35) (by decide) (by decide))

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI

end
