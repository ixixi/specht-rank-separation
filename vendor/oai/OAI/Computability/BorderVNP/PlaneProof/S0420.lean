module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0413
public import OAI.Computability.BorderVNP.PlaneProof.S0406
public import OAI.Computability.BorderVNP.PlaneProof.S0310

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellTeamOccurrenceClock

/-! # Native report-clock charge from original metadata and checked power slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA CellPacket CellSparse.Packet CellSparse.Packet.Source Cube.TeamRowClock
open scoped Classical

/-- A delivered sidecar pays for decoding its actual header and one-copy positions.
The field width is paid only once per such physical bit. -/
theorem original_decode_le {w description : ℕ} {l : ReportLayout} (bs : List ReportBundle) (q : LocalReportCursor)
    (p : ℕ) (m : ℕ → ℕ) (input : bundleInputs w l description bs q p m) :
    originalFields bs*(l.fieldWidth+1) ≤ 2*(description+1)*bs.length := by
  induction bs generalizing q p m with
  | nil => simp [originalFields]
  | cons b bs ih =>
    have size := input.1.descriptionRoom
    rw [TallySidecar.bits_length] at size
    have width := input.1.marked_le
    have tail := ih _ _ _ input.2
    have head : (1+b.positions.length)*(l.fieldWidth+1) ≤ 2*(description+1) := by
      nlinarith only [size,width,Nat.zero_le (b.positions.length*l.fieldWidth)]
    change (1+b.positions.length+originalFields bs)*(l.fieldWidth+1) ≤ 2*(description+1)*(bs.length+1)
    rw [Nat.add_mul,Nat.mul_succ]
    exact (Nat.add_le_add head tail).trans_eq (Nat.add_comm ..)

/-- This also holds for the complete chronological report input, including every
source's actual intermediate memory after the previous scans. -/
theorem original_team_le {w description : ℕ} {l : ReportLayout} (cs : List (ReportCell l))
    (q : ReportCursor) (p : ℕ) (m : ℕ → ℕ) (input : cellInputs w description cs q p m) :
    teamOriginal cs*(l.fieldWidth+1) ≤ 2*(description+1)*(cs.map (fun c => c.bundles.length)).sum := by
  induction cs generalizing q p m with
  | nil => simp [teamOriginal]
  | cons c cs ih =>
    have head := original_decode_le c.bundles (c.localStart q) _ _ input.1.1.bundles
    have tail := ih _ _ _ input.2
    change (originalFields c.bundles+teamOriginal cs)*(l.fieldWidth+1) ≤ 2*(description+1)*(c.bundles.length+_)
    rw [Nat.add_mul,Nat.mul_add (2*(description+1))]
    exact Nat.add_le_add head tail

/-- The vector length header and every actual count-bit address are public words. -/
theorem count_fields_le_public {Site : Type} (p : Placed Site) :
    p.reports.length+(p.reports.map List.length).sum ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have bound (rs : List (List ℕ)) : rs.length+(rs.map List.length).sum ≤ (fieldList vector rs).length := by
    induction rs with
    | nil => simp [fieldList]
    | cons r rs ih =>
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,vector,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have h := bound p.reports
  simp only [Placed.parts,plan,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,Part.publicBuffer,
    List.length_append,List.length_cons,List.length_nil,List.append_nil]
  omega

/-- The actual compact task order exactly reindexes the assigned global group load. -/
theorem report_sum {C count : ℕ} {α : Type} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (row : Fin C → α) (f : α → ℕ) :
    ((List.ofFn (fun i => row (order i).val)).map f).sum = assignedSum owner team (f ∘ row) := by
  rw [List.map_ofFn,List.sum_ofFn,TypedBatch.assigned_eq_sum,
    Finset.sum_subtype (p:=fun c => owner c=team) _ (fun _ => by simp)]
  exact order.sum_comp (fun c => f (row c.val))

/-- All per-cell count headers and their digits occupy disjoint public words.
This compares the exact owning team's compact cell count to the sorted capacity. -/
theorem count_public_capacity {Site : Type} {C count p : ℕ} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (places : Fin C → Placed Site)
    (number : ∀ c, (places c).reports.length=l.gadgets) (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p) :
    count*(l.gadgets+l.gadgets*l.countWidth) ≤ 2^p := by
  have both (c : Fin C) : l.gadgets+l.gadgets*l.countWidth ≤ ((places c).parts.flatMap Part.publicBuffer).length := by
    have len : ((places c).reports.map List.length).sum = l.gadgets*l.countWidth := by
      rw [List.map_congr_left (g:=fun _ => l.countWidth) (fun x hx => width c x hx)]
      simp [number c]
    have h := count_fields_le_public (places c)
    rwa [number c,len] at h
  let selected := Finset.univ.filter (fun c => owner c=team)
  let cs := List.ofFn (fun i => (order i).val)
  have size : cs.length=count := List.length_ofFn
  have cnt := report_sum owner team order id (fun _ => l.gadgets+l.gadgets*l.countWidth)
  change (cs.map (fun _ => l.gadgets+l.gadgets*l.countWidth)).sum = _ at cnt
  simp [size] at cnt
  rw [TypedBatch.assigned_eq_sum] at pub cnt
  have pay := Finset.sum_le_sum (s:=selected) fun c _ => both c
  exact cnt.trans_le (pay.trans pub)

/-- The ordinary clock for the genuine report-byte guesses and the occurrence
descriptor/bit stores is charged to the sorted public words, the original delivered
source bits and the individually indexed expanded power slots. -/
theorem occurrence_charge {Site A : Type} [Fintype A] {C p count : ℕ}
    (owner : Fin C → ℕ) (team w description X : ℕ) (positive : 1 ≤ description)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (r : Fin C → ReportCell l)
    (recv : A → Fin C) (incoming : A → ℕ) (load : assignedSum (owner ∘ recv) team incoming ≤ X)
    (bundles : BitDelivery (fun j : (c : Fin C) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (places : Fin C → Placed Site)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p)
    (number : ∀ c, (places c).reports.length=l.gadgets) (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (R H B : ℕ) (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) (q : ReportCursor) (base : ℕ) (m : ℕ → ℕ) :
    let cs := List.ofFn (fun i => r (order i).val)
    cellInputs w description cs q base m →
    prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ≤
      54+79*count+105*2^p+516*X+131*(R*(H*B)) := by
  intro cs input
  have size : cs.length=count := List.length_ofFn
  have bound := original_team_le cs q base m input
  have del := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team).trans load
  have eq := report_sum owner team order r (fun c => c.bundles.length)
  change (cs.map (fun c => c.bundles.length)).sum = assignedSum owner team (fun c => (r c).bundles.length) at eq
  rw [←eq] at del
  have one := Nat.le_mul_of_pos_left (cs.map (fun c => c.bundles.length)).sum positive
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at bound
  have orig : teamOriginal cs*(l.fieldWidth+1) ≤ 4*X := by omega
  have use := owned_use_le owner team (fun c => (r c).bundles) original
  have corr := report_sum owner team order r (fun c => weightedCopies c.bundles)
  change teamWeighted cs = _ at corr
  have weighted : teamWeighted cs ≤ R*(H*B) := corr.trans_le use
  have gp := count_public_capacity owner team order l places number width pub
  have e := prepare_sparse_charge cs q
  rw [size] at e
  have paid : (105*l.gadgets+16*(l.gadgets*l.countWidth))*count ≤ 105*(2^p) := by
    apply le_trans _ (Nat.mul_le_mul_left 105 gp)
    calc
      _ ≤ (105*(l.gadgets+l.gadgets*l.countWidth))*count := Nat.mul_le_mul_right count (by omega)
      _ = _ := by ring
  nlinarith only [e,paid,orig,weighted]
end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportAllocation

/-! # Length-only address reservations for the native report and selected-cube stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

/-- Length-only ceilings for the two private scratch partitions of a processor. -/
structure Bounds where
  /-- Total number of global cells, bounding the owned subset as well. -/
  cells : ℕ
  /-- Total number of retained one-copy site descriptions. -/
  bundles : ℕ
  /-- Upper bound on marked one-copy positions in a single retained description. -/
  marked : ℕ
  /-- Bound on the expanded marked copies among all cells of the processor. -/
  uses : ℕ
  /-- Fixed gadget coordinate count. -/
  gadgets : ℕ
  /-- Width of each cell gadget count. -/
  countWidth : ℕ
  /-- Bound on actual owned cube vertices. -/
  vertices : ℕ
  /-- Fixed number of bit references for a cube lookup. -/
  cubeWidth : ℕ
  /-- Upper bound on supplemental checker words in any one cell. -/
  supplementStride : ℕ

/-- The per-cell controls and true supplemental sources precede typed private task windows. -/
structure BeforeTasks where
  /-- First address available after the earlier geometry and receive banks. -/
  start : ℕ
  /-- Length-only maxima. -/
  bound : Bounds

/-- One width word per global cell. -/
def BeforeTasks.tailWidths (a : BeforeTasks) := a.start

/-- Reserved contiguous supplemental row stream of every global cell. -/
def BeforeTasks.supplement (a : BeforeTasks) := a.tailWidths+a.bound.cells

/-- Two returned scalar counters per global cell. -/
def BeforeTasks.counters (a : BeforeTasks) := a.supplement+a.bound.cells*a.bound.supplementStride

/-- Merged count scratch for typed calls. -/
def BeforeTasks.merged (a : BeforeTasks) := a.counters+2*a.bound.cells

/-- Compact four-word supplemental headers for the owned cells. -/
def BeforeTasks.four (a : BeforeTasks) := a.merged+a.bound.cells

/-- Independent six-word scanner headers for the owned cells. -/
def BeforeTasks.six (a : BeforeTasks) := a.four+4*a.bound.cells

/-- Two first/past bundle ordinals per global cell. -/
def BeforeTasks.ranges (a : BeforeTasks) := a.six+6*a.bound.cells

/-- The stable six-word list of genuine bottom bundles. -/
def BeforeTasks.bundleTable (a : BeforeTasks) := a.ranges+2*a.bound.cells

/-- First free word for later typed task windows. -/
def BeforeTasks.limit (a : BeforeTasks) := a.bundleTable+6*a.bound.bundles

/-- The exact pre-task footprint includes only address reservations; the program
writes the actual headers and rows counted in its sparse tick bounds. -/
theorem BeforeTasks.footprint (a : BeforeTasks) : a.limit =
    a.start+16*a.bound.cells+a.bound.cells*a.bound.supplementStride+6*a.bound.bundles := by
  simp [limit,bundleTable,ranges,six,four,merged,counters,supplement,tailWidths]; ring

/-- The lookup and tally partitions start after the typed call windows, earlier packet
vertex triples and immutable finite cube tables. -/
structure AfterTasks where
  /-- First fresh address after all previous input banks. -/
  start : ℕ
  /-- Length-only maxima. -/
  bound : Bounds

/-- Two begin/end reference words for each owned vertex. -/
def AfterTasks.lookupRows (a : AfterTasks) := a.start

/-- Gather references to actual incident physical packet bits. -/
def AfterTasks.lookupRefs (a : AfterTasks) := a.lookupRows+2*a.bound.vertices

/-- One chosen cube table ID per owned vertex. -/
def AfterTasks.ids (a : AfterTasks) := a.lookupRefs+a.bound.vertices*a.bound.cubeWidth

/-- The real packed count and three-word metadata rows for each original bundle. -/
def AfterTasks.packed (a : AfterTasks) := a.ids+a.bound.vertices+1

/-- Actual physical bit references for cell count and use operands. -/
def AfterTasks.refs (a : AfterTasks) := a.packed+a.bound.bundles*(1+3*a.bound.marked)+1

/-- The five-word descriptor array, also reserving the subsequent cube suffix. -/
def AfterTasks.descriptors (a : AfterTasks) :=
  a.refs+(a.bound.cells*a.bound.gadgets*a.bound.countWidth+a.bound.uses)+1

/-- Upper bound for the true cell-plus-cube operand count. -/
def Bounds.operands (b : Bounds) := b.cells*b.gadgets+b.uses+b.vertices

/-- Lowest permitted start of the generated scatter records. -/
def AfterTasks.fresh (a : AfterTasks) := a.descriptors+5*a.bound.operands+1

/-- Fixed address of the local subtotal bank, independently of the actual count.
The compiled alignment routine puts the generated records immediately before it. -/
def AfterTasks.localBase (a : AfterTasks) := a.fresh+2*a.bound.operands

/-- Exact tail allocation size before dynamic tally evaluation. Gaps separate source
words and output cursors even at degenerate dimensions. -/
theorem AfterTasks.footprint (a : AfterTasks) : a.fresh=a.start+4+3*a.bound.vertices+
    a.bound.vertices*a.bound.cubeWidth+a.bound.bundles*(1+3*a.bound.marked)+
    a.bound.cells*a.bound.gadgets*a.bound.countWidth+a.bound.uses+5*a.bound.operands := by
  simp [fresh,descriptors,refs,packed,ids,lookupRefs,lookupRows]; ring

/-- The pre-task reservations supply exactly the listed task/geometry control fields.
Other independently installed control scalars are read from the underlying layout. -/
def BeforeTasks.controls (a : BeforeTasks) (previous : ℕ → ℕ) : ℕ → ℕ
  | 7 => a.tailWidths | 11 => a.four | 12 => a.supplement | 13 => a.bound.supplementStride
  | 14 => a.counters | 15 => a.merged | 16 => 1+a.bound.gadgets*(1+a.bound.countWidth)
  | 17 => a.six | 18 => a.ranges | 19 => a.bundleTable | i => previous i

/-- The six post-task supplemental input controls are length-only scalar words. -/
def AfterTasks.controls (a : AfterTasks) (fieldWidth bodyCap : ℕ) (previous : ℕ → ℕ) : ℕ → ℕ
  | 22 => a.bound.countWidth | 23 => fieldWidth | 24 => bodyCap | 25 => a.packed
  | 26 => a.refs | 27 => a.bound.gadgets | i => previous i

/-- The post-task frame pointers share the existing vertex triples in slot 78 and the
immutable recipe, ID lookup, and literal addresses already installed by cube setup. -/
def AfterTasks.frameFields (a : AfterTasks) (previous : ℕ → ℕ) : ℕ → ℕ
  | 34 => a.localBase | 44 => a.descriptors | 45 => a.lookupRows | 71 => a.ids
  | 80 => a.lookupRefs | i => previous i

/-- One scalar ceiling suffices for the allocation proof; separately bounded geometric
dimensions retain their own concrete values in the actual address formulas. -/
structure Bounds.Le (b : Bounds) (K : ℕ) : Prop where
  /-- Global cell count. -/
  cells : b.cells ≤ K
  /-- Retained bottom-bundle count. -/
  bundles : b.bundles ≤ K
  /-- Maximum one-copy marked count. -/
  marked : b.marked ≤ K
  /-- Actual expanded marked-copy ceiling. -/
  uses : b.uses ≤ K
  /-- Gadget alphabet cardinality. -/
  gadgets : b.gadgets ≤ K
  /-- Count bit width. -/
  countWidth : b.countWidth ≤ K
  /-- Owned-vertex ceiling. -/
  vertices : b.vertices ≤ K
  /-- Fixed lookup digit width. -/
  cubeWidth : b.cubeWidth ≤ K
  /-- Per-cell supplemental address stride. -/
  supplementStride : b.supplementStride ≤ K

/-- Pre-task geometry/control allocation fits a fixed polynomial in the common length ceiling. -/
theorem BeforeTasks.polynomial_room (a : BeforeTasks) {K : ℕ} (h : a.bound.Le K) :
    a.limit ≤ a.start+23*(K+1)^2 := by
  rw [a.footprint]
  have prod := Nat.mul_le_mul h.cells h.supplementStride
  nlinarith [h.cells,h.bundles]

/-- The complete lookup/metadata/operand partition has a fixed cubic bound independent
of the profile and private assignment. -/
theorem AfterTasks.polynomial_room (a : AfterTasks) {K : ℕ} (h : a.bound.Le K) :
    a.fresh ≤ a.start+32*(K+1)^3 := by
  rw [a.footprint]
  unfold Bounds.operands
  have lu := Nat.mul_le_mul h.vertices h.cubeWidth
  have pm := Nat.mul_le_mul h.bundles (show 1+3*a.bound.marked ≤ 1+3*K by have := h.marked; omega)
  have cg := Nat.mul_le_mul h.cells h.gadgets
  have cw := Nat.mul_le_mul cg h.countWidth
  nlinarith [h.vertices,h.uses]

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointReader

/-! # The field chart, native reader and startup arena for the chosen schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

universe u v

variable {D m : ℕ} [NeZero D] {F : Type v} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- A single advice polynomial for all later ground fields, at the actual
number of teams, candidate size, batch and occurrence width. It covers all
the public words. Every fixed polynomial in the ceiling fits the batch. -/
theorem JointSchedule.reader_inputs (b : JointSchedule s E d Q A B j)
    {ι : Type} [Fintype ι] (aux : ι → F) (q : ℕ) [CharP F q] :
    ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
    (∀ C k : ℕ, ∀ᶠ n : ℕ in atTop, C*(f (adviceScale b.σ b.ρ n)+1)^k < stretch b.ρ n) ∧
    ∀ᶠ n : ℕ in atTop,
      let T := f (adviceScale b.σ b.ρ n)
      b.physical.word n ≤ T ∧ b.physical.tally n ≤ T ∧
      ∀ k, k+1 = n → ∀ ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)),
      ∀ (K : Type u) [Field K] [CharP K q],
        BorderApprox (k+1) (stretch b.σ n) (map (Int.castRingHom K) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k (stretch b.σ n) ord) (chart : AdvisedBranch R),
          ReaderInputs chart (b.physical.teamsPred n+1) (stretch b.ρ n) (b.physical.multBits n) T := by
  let amount n := b.physical.teamsPred n+1+b.physical.multBits n+b.physical.tally n+b.physical.word n
  obtain ⟨W,x,resource⟩ := b.physical.resources
  obtain ⟨f,hf,room,charts⟩ := eventually_reader_inputs.{u,v} q G aux b.sigma_pos b.sigma_rho amount resource
  refine ⟨f,hf,room,?_⟩
  filter_upwards [charts] with n hn
  obtain ⟨cap,supply⟩ := hn
  dsimp only [amount] at cap
  refine ⟨by omega,by omega,?_⟩
  intro k hk ord K fk char small
  exact supply k hk _ le_rfl _ (by dsimp only [amount]; omega) _ (by dsimp only [amount]; omega) ord K small

variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4000 in
/-- A length threshold precedes every actual finite-field chart and its
chosen reader. Its encoded star and program, scalar staging clock, subtotals,
and workspace fit on the same sequence as the rounded shortening and parse. -/
theorem JointSchedule.eventually_reader_room (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k factor cut : ℕ)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n+1
      LengthBudget b cut n ∧
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k →
        (∀ base entry row col totals : ℕ, ∀ ext : Fin 81 → Word W,
          let packet := reader.nativePacket base entry row col totals ext
          factor*(packet.bits.length+jointBudget packet.bits.length W+reader.charge+1+
            R*((pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ ι))*H.tally n)) < r) ∧
        ∀ (L : Routing.WireLayout R r (TeamScales.link ((s.τ:ℝ)/5) R n)) (depth : ℕ),
          0 < L.header → SiteGeometry P lib s.α ((s.τ:ℝ)/5) r n (H.teamsPred n) W depth →
          let arena := reader.startupArena (n := n) P lib (siteFree P lib s.α r W n)
            (TeamScales.link ((s.τ:ℝ)/5) R n) L.header
          reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hx : 0 < (s.τ:ℝ)/5 := by positivity
  have hxa : (s.τ:ℝ)/5 ≤ (s.α:ℝ) := by linarith [s.tau_small]
  filter_upwards [b.eventually_lengths cut,b.eventually_word_capacity 1 1,
    b.physical.eventually_nativePackets (G := G) (aux := aux) (q := q) f hf c k factor,
    b.physical.eventually_chosenArena (G := G) (aux := aux) (q := q) f hf c k hx hxa P lib]
    with n hn word packet arena
  refine ⟨hn,?_⟩
  intro l size ord common chart prime alg reader charge
  refine ⟨packet chart reader charge,?_⟩
  intro L depth hdr geo
  exact arena chart reader charge L depth hdr geo word.1

set_option maxRecDepth 4000 in
/-- The selected reader's exact bit count and startup arena also fit for any
fixed physical program table, in particular the timed private interpreter.
Its literal length includes that table's actual encoded prefix. -/
theorem JointSchedule.eventually_physical_arena (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g)
    (physical : UniversalMachine.Program) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let W := b.physical.word n
      let R := b.physical.teamsPred n+1
      let link := b.physical.link n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) (b.physical.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ header ≤ r*link,
        let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
        let arena : StartupArena := ⟨R,r,TeamContraction.entryLiteral physical (W+1) n
          (prefixCapacity r 32 64 W n+1+free),link,header,reader.packetBitCount⟩
        reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hx : 0 < (s.τ:ℝ)/5 := by positivity
  have hxa : (s.τ:ℝ)/5 ≤ (s.α:ℝ) := by linarith [s.tau_small]
  filter_upwards [b.physical.eventually_nativePackets (G := G) (aux := aux) (q := q) f hf c k 1,
    (b.program.table P lib physical).stretched b.rho_omega.le,b.eventually_word_capacity 1 1,
    b.eventually_lengths 0,StartupArena.eventually_fits hx hxa,eventually_ge_atTop 1]
    with n pkt tables words sizes alloc hn
  intro r T W R link l size ord common chart prime alg reader charge header hheader free arena
  have geo := tables (b.physical.teamsPred n)
  have hfree : arena.literal = literal s.α n := geo.literalSize
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have hp := pkt chart reader charge 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at hp
  rw [one_mul,reader.packetAt_length] at hp
  have copied : reader.packetBitCount ≤ r := by omega
  have big := sizes.teams.1
  have pos : 1 ≤ block ((s.τ:ℝ)/5) n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (show 0 ≤ 1-(s.τ:ℝ)/5/3 by linarith [s.tau_small,s.alpha_small])
  have hlink : link = TeamScales.link ((s.τ:ℝ)/5) R n := by
    dsimp [link,R]
    rw [(b.sizes hn).1]
    rfl
  have hfit := alloc r R header reader.packetBitCount W (stretch_one ..) big
    (hlink ▸ hheader) (copied.trans (Nat.le_mul_of_pos_right _ pos)) words.1
  have eq : arena = (⟨R,r,literal s.α n,TeamScales.link ((s.τ:ℝ)/5) R n,
      header,reader.packetBitCount⟩ : StartupArena) := by
    change (⟨R,r,arena.literal,link,header,reader.packetBitCount⟩ : StartupArena) = _
    rw [hfree,hlink]
  exact ⟨copied,eq.symm ▸ hfit⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointPacketOccurrences

/-! # The global number of selected packet-vertex occurrences in the calibrated batch

Each vertex contributes at most one occurrence of a fixed gadget. The calibrated
physical packed-host volume bounds the number of vertices in all packets, including
packets belonging to other groups. This count fits the actual unsigned machine,
tally and private-multiplicity words simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- Each full packet has two vertices per unweighted padded incidence in its grouping
cut. Counting over all packets bounds the number of scalar occurrences globally. -/
theorem packet_vertex_card_le_padded (n d blocks width : ℕ) (hwidth : 0 < width) :
    Fintype.card (Packet n d blocks × Vertex (n+1)) ≤ 2*padded n d blocks width := by
  have count := packet_count n d blocks 1
  have weighted : padded n d blocks 1 ≤ padded n d blocks width := by
    unfold padded
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwidth)
  rw [Fintype.card_prod,show Fintype.card (Vertex (n+1)) = 2^(n+1) by simp [Vertex,ZMod.card]]
  simpa only [Nat.mul_one,pow_succ,← Nat.mul_assoc,Nat.mul_comm 2] using
    Nat.mul_le_mul_right 2 (count.trans weighted)

/-- Rounding the true occupied volume to a uniform number of blocks is monotone
in the chosen total budget, including zero-sized allocations. -/
theorem blocksFor_mono {W X : ℝ} (le : W ≤ X) (width Z : ℕ) :
    blocksFor W width Z ≤ blocksFor X width Z :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) (by positivity))

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- At the actual §11.3 scales, the total number of possible packet-vertex
occurrences is at most `10*(r*n+1)^2`, and fits each of the three chosen words.
The native label budget is the product of the team count and the exterior volume. -/
theorem JointSchedule.eventually_packet_occurrences {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        let count := Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1))
        count ≤ 10*(r*n+1)^2 ∧ count < 2^b.physical.word n ∧
          count < 2^b.physical.tally n ∧ count < 2^b.physical.multBits n := by
  filter_upwards [b.eventually_placement cube 0,b.eventually_lengths 0,b.eventually_word_capacity 10 2,
    eventually_ge_atTop 1] with n placement lengths words hn
  intro r R ξ symbols W budget blocks count
  let Z := symbols ^ (cube.pred+1)
  let X := exterior ξ r n * R
  have room := placement.2.2.2.1
  change blocksFor (X:ℝ) (cube.h*cube.b) Z * (cube.h*cube.b) * Z^2 ≤ 5*X at room
  have mono : blocks ≤ blocksFor (X:ℝ) (cube.h*cube.b) Z := by
    apply blocksFor_mono
    simpa only [X,Nat.mul_comm R] using budget
  have pad : padded cube.pred (Cube.alphabet s.α n) blocks (cube.h*cube.b) ≤ 5*X :=
    (Nat.mul_le_mul_right (Z^2) (Nat.mul_le_mul_right (cube.h*cube.b) mono)).trans room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have teams : R ≤ n := by
    have bound := lengths.teams.2
    have exp : 2*(s.α:ℝ) ≤ 1 := by linarith only [s.alpha_small]
    have tight := bound.trans (Real.rpow_le_rpow_of_exponent_le one exp)
    rw [Real.rpow_one] at tight
    exact_mod_cast tight
  have tau : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have xi : 0 ≤ ξ := div_nonneg tau.le (by norm_num)
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have exp : 1-ξ ≤ 1 := by linarith only [xi]
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one exp)
    simpa [TeamScales.width] using upper
  have hr := stretch_one b.ρ n
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n hr).trans (Nat.le_succ _)
  have exteriorBound : exterior ξ r n ≤ r*n+1 := (Nat.mul_le_mul_left r lane).trans (Nat.le_succ _)
  have total : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul exteriorBound (teams.trans nn)
  have bounded : count ≤ 10*(r*n+1)^2 := calc
    count ≤ 2*padded cube.pred (Cube.alphabet s.α n) blocks (cube.h*cube.b) :=
      packet_vertex_card_le_padded _ _ _ _ cube.block_pos
    _ ≤ 2*(5*X) := Nat.mul_le_mul_left 2 pad
    _ ≤ 10*(r*n+1)^2 := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 total
  exact ⟨bounded,bounded.trans_lt words.2.2.1,bounded.trans_lt words.2.2.2.1,bounded.trans_lt words.2.2.2.2⟩

/-- Combine the calibrated global packet bound with the polynomial bound on the
expanded host records. This applies to each numbered path by its actual occurrence
inequality, and leaves the exponent and coefficients independent of the history. -/
theorem JointSchedule.eventually_payload_packet_capacity {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        ∀ payload count : ℕ, payload ≤ C*(r*n+1)^k →
          count ≤ payload+Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1)) →
          count ≤ (C+10)*(r*n+1)^(max k 2) ∧ count < 2^b.physical.word n ∧
            count < 2^b.physical.tally n ∧ count < 2^b.physical.multBits n := by
  filter_upwards [b.eventually_packet_occurrences cube,b.eventually_word_capacity (C+10) (max k 2)] with n packet cap
  intro r R ξ symbols W budget blocks payload count host paths
  have grow (k' : ℕ) (hh : k' ≤ max k 2) : (r*n+1)^k' ≤ (r*n+1)^(max k 2) :=
    Nat.pow_le_pow_right (by omega) hh
  have cubeRoom := (packet W budget).1.trans (Nat.mul_le_mul_left 10 (grow 2 (le_max_right ..)))
  have hostRoom := host.trans (Nat.mul_le_mul_left C (grow k (le_max_left ..)))
  have bound := paths.trans (Nat.add_le_add hostRoom cubeRoom)
  rw [← Nat.add_mul] at bound
  exact ⟨bound,bound.trans_lt cap.2.2.1,bound.trans_lt cap.2.2.2.1,bound.trans_lt cap.2.2.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
