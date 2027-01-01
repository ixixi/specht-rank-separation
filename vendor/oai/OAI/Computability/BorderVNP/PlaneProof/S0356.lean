module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0347
public import OAI.Computability.BorderVNP.PlaneProof.S0287
public import OAI.Computability.BorderVNP.PlaneProof.S0239
public import OAI.Computability.BorderVNP.PlaneProof.S0337
public import OAI.Computability.BorderVNP.PlaneProof.S0245
public import OAI.Computability.BorderVNP.PlaneProof.S0348
public import OAI.Computability.BorderVNP.PlaneProof.S0185
public import OAI.Computability.BorderVNP.PlaneProof.S0328
public import OAI.Computability.BorderVNP.PlaneProof.S0104

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedProgram

/-! # Concrete programs for each incident side of a team-owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

/-- One incident side of a strict symbol pair. Scatter the native packets and
both singleton orientations, then append the owned vertices to the directory. -/
def strictSide (n b h K s : ℕ) : Code :=
  .seq (strictScatter n b h K s) (.seq (OwnedRowSetup.packet n b h K s) (OwnedVertex.vertexRow n))

/-- An equal-symbol row has one ordered singleton pass. -/
def diagonalSide (n : ℕ) : Code := singleStage n

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRowClockEventually

/-! # Eventual exterior-width clock of the actual owned-row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical GroupWeights TeamScales Filter

/-- At the rounded group scales, even one processor's exterior width covers
all ordered endpoint-label candidates once the processor length is large. -/
theorem eventually_labelSquare_le_exterior {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (gap : 8*α*a < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ((alphabet α k)^a)^2 ≤ exterior ξ r k := by
  have pos : 0 < 1-ξ := lt_of_le_of_lt (by positivity) gap
  filter_upwards [eventually_labelCount_power hα a 2, eventually_rpow_gap gap 2,
    eventually_exterior_volume_lower pos] with k labels room exteriorRoom
  have eq : 4*α*a*(2 : ℕ) = 8*α*a := by push_cast; ring
  rw [eq] at labels
  intro r hr
  have h := exteriorRoom r 1 hr le_rfl
  rw [Nat.mul_one] at h
  have le : (labelCount α a k : ℝ)^2 ≤ exterior ξ r k := by linarith only [labels,room,h]
  simp only [labelCount,Nat.cast_pow] at le
  exact_mod_cast le

universe u v

/-- For a fixed packet identity, every sufficiently large processor length
gives a clock at most a fixed multiple of `X₀` on every physical team. The
capacity guard follows from the balanced labels and the actual passing lengths. -/
theorem eventually_physicalTeamTicks {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (gap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : GroupWeights.Layout) (teams : TeamNative.Layout) (blocks : ℕ)
      (orig mem : ℕ → ℕ) (A : Type v) [Fintype A] (D : LengthDeclaration n l.groups)
      (select : Packet n l.groups blocks → Selector n p.K p.h)
      (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(teams.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
      ScheduleResult l teams orig mem → PhysicalImage l orig blocks p.b p.K p.h D label recv w →
      passesLengths p.b p.s select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(teams.r+1)*r*literal α k →
      ∀ (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout),
      dispatch.d = l.groups → dispatch.teamID = team.val →
      TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
        (roleAt (physicalRoleTicks blocks p.b p.h p.K p.s D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
        2*physicalCoefficient n p.b p.h p.K p.s*exterior ξ r k := by
  have gap' : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using gap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ gap,
    eventually_labelSquare_le_exterior hα (n+1) gap', eventually_ge_atTop 1] with k budget labels hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
    team dispatch hd ht
  have ok := budget r l teams blocks orig mem A D select label recv w hr hR groups blockCount result image pass balanced data
  have pos : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ) < k) _)
  have volume : (l.groups^(n+1))^2 ≤ exterior ξ r k := groups ▸ labels r hr
  apply (checkedTeamTicks_le_sq result image team dispatch hd ht (exterior ξ r k) p.s p.blockPositive pos ok).trans
  calc
    _ ≤ physicalCoefficient n p.b p.h p.K p.s*(exterior ξ r k+exterior ξ r k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right volume _)
    _ = _ := by ring

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedRowLaw

/-! # The timed processor realizes the complete signed endpoint relation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamTapeHandoff TeamLocalClock
open RAMTape.PublicExprMachine
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "N" => X.raw.length^25

private theorem cast_model {bits sg pass pass' T T'} (model : Model X bits sg pass T) (eq : pass ↔ pass') (le : T ≤ T') :
    Model X bits sg pass' T' := by
  obtain rfl := propext eq
  obtain ⟨t,ht,q,out,b,rest⟩ := model
  exact ⟨t,ht.trans_le le,q,out,b,rest⟩

/-- The finite physical processor replays every source endpoint on its exact choice
word, starting with its true private timer and checking the entire outgoing frame
and sorter data. -/
theorem forward_all : forward X N := by
  intro es out cert
  unfold Endpoint at cert
  cases hf : X.frame with
  | live word regs elapsed =>
    rw [hf] at cert
    obtain ⟨ok,pc,z,fin,hpc,chunk,finish⟩ := cert
    subst word
    let s : TeamOpcode.State w p r := ⟨pc,regs⟩
    rcases finish with ⟨guard,rfl⟩ | ⟨guard,rfl⟩
    · exact live_model X s z elapsed hf ok es fin none chunk (Or.inl ⟨rfl,congrArg Prod.fst guard⟩)
    · exact live_model X s z elapsed hf ok es fin (some z.pc) chunk (Or.inr ⟨rfl,congrArg Prod.fst guard⟩)
  | accepted elapsed =>
    rw [hf] at cert
    obtain ⟨rfl,safe,rfl⟩ := cert
    apply cast_model X (halted_model X elapsed hf)
    · cases h : X.last <;> simp [TeamSite.Endpoint.haltValid,Processor.Row.Context.guard,h,safe,Frame.halted]
    · unfold budget Processor.Row.Context.cost Processor.Budget.endpoint
      omega

/-- Both directions of the complete physical timed row model hold on arbitrary
raw private data with the timer constructed from the actual site input. -/
theorem models (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    forward X N ∧ supplied X N :=
  ⟨forward_all X,supplied_of_forward X distinct (forward_all X)⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingBanks

/-! # Readback of packet vertices and singleton endpoints across mixed scatter rows

A physical view records either one singleton word or all lookup inputs of a packet
vertex. The ordered symbol pair identifies the team-row iteration that supplies it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex HostAddress Scatter RoutingISA
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

variable {n d blocks b h K s w : ℕ}

/-- Global assignment, packet bank and singleton reservation as seen by this team. -/
structure Data (n d blocks b h K s : ℕ) where
  /-- Chosen grouping coordinate. -/
  axis : Fin (n+1)
  /-- Absolute packet-bank base. -/
  packetBase : ℕ
  /-- Absolute singleton-bank base. -/
  singleBase : ℕ
  /-- Selector of each globally indexed packet. -/
  select : Packet n d blocks → Selector n K h
  /-- Packet demand words in the physical assignment. -/
  demand : Packet n d blocks → Ends n → Fin (h*b) → Bool
  /-- Packet supply words in the physical assignment. -/
  supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool
  /-- Singleton words indexed by their actual label pair and ordinal. -/
  value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool

/-- A physical local input that must survive the whole native team traversal. -/
inductive View (n d blocks width : ℕ)
  | single (q : SingleSlot n d blocks width) (side : Bool)
  | vertex (p : Packet n d blocks) (v : Vertex (n+1))

variable (A : Data n d blocks b h K s)

/-- Address of a real singleton slot in the linear product-label-pair bank. -/
def Data.singleAddr (q : SingleSlot n d blocks (h*b)) :=
  A.singleBase+(code q.1.val.1*d^(n+1)+code q.1.val.2)*(blocks*(h*b))+q.2.val

/-- Address of the packet bank used by this team's vertex lookups. -/
def Data.packetAddr (p : Packet n d blocks) := bankAt A.packetBase (bankWidth n b h K s) p

/-- Native words read by a correct local view. -/
def Data.Holds (m : Memory w) : View n d blocks (h*b) → Prop
  | .single q _ => m (A.singleAddr q) = wordBit w (A.value q.1.val q.2)
  | .vertex p v => VertexAt m (A.packetAddr p) (A.select p) v (A.demand p) (A.supply p)

/-- Ordered symbol row, starting with the owned endpoint's group. -/
def View.row (axis : Fin (n+1)) : View n d blocks (h*b) → Fin d × Fin d
  | .single q side =>
    if side then (q.1.val.2 axis,q.1.val.1 axis) else (q.1.val.1 axis,q.1.val.2 axis)
  | .vertex p v =>
    if cornerBits p v axis then ((p.1.1 axis).val.2,(p.1.1 axis).val.1)
    else ((p.1.1 axis).val.1,(p.1.1 axis).val.2)

/-- The first symbol of the visiting packet row is precisely its endpoint's physical owner symbol. -/
theorem View.vertex_row_owner (axis : Fin (n+1)) (p : Packet n d blocks) (v : Vertex (n+1)) :
    ((View.vertex p v : View n d blocks (h*b)).row axis).1 = vertexLabel p v axis := by
  by_cases c : cornerBits p v axis <;> simp [View.row,vertexLabel,c]

/-- The actual per-row scatter data before a packet stage. -/
def Data.packet (pair : Symbols d) (high : Bool) (sel cross : ℕ) : PacketRowData n d blocks b h K s :=
  ⟨A.axis,pair,high,A.packetBase,bankWidth n b h K s,sel,cross,A.select,A.demand,A.supply⟩

/-- The actual singleton row data used on the diagonal or after the packet stage. -/
def Data.single (left right : Fin d) (sel cross : ℕ) : SingleRowData n d (blocks*(h*b)) :=
  ⟨A.axis,left,right,A.singleBase,sel,cross,A.value⟩

/-- The two physical reservations are disjoint on the addressed packet rectangles. -/
def Data.Separate : Prop := ∀ p : Packet n d blocks,
  A.packetAddr p+bankWidth n b h K s ≤ A.singleBase ∨
    A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ A.packetAddr p

/-- Transport a vertex's entire native lookup across agreement on its packet bank. -/
theorem Data.vertex_congr {m m' : Memory w} (p : Packet n d blocks) (v : Vertex (n+1))
    (eq : ∀ j : Fin (bankWidth n b h K s), m' (A.packetAddr p+j.val) = m (A.packetAddr p+j.val))
    (old : A.Holds m (.vertex p v)) : A.Holds m' (.vertex p v) := by
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (eq ⟨_,bound⟩)).trans (old.selector j)
  · intro e hit j
    have range := (demandOffset_range (K := K) e j).2
    have bound : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (eq ⟨_,bound⟩)).trans (old.demand e hit j)
  · intro e hit j
    exact (congrArg Fin.val (eq ⟨_,(supplyOffset_range (b := b) (A.select p) e j).2⟩)).trans (old.supply e hit j)

/-- A singleton stage preserves all previously correct physical views, including those
in the disjoint packet reservation and those revisited from another owned endpoint. -/
theorem Data.single_keeps (sep : A.Separate) (left right : Fin d) (sel cross : ℕ)
    (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (((A.single left right sel cross).before m (singlePairTrials n d)).2) x := by
  let D := A.single left right sel cross
  cases x with
  | single q side => exact D.final_preserves_correct m q.1.val q.2 old
  | vertex p v =>
    apply A.vertex_congr p v _ old
    intro j
    apply D.final_outside
    have hj := j.isLt
    change _ < A.singleBase ∨ A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ _
    rcases sep p with small | large <;> omega

private theorem singleAddr_range (q : SingleSlot n d blocks (h*b)) :
    A.singleBase ≤ A.singleAddr q ∧ A.singleAddr q < A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) := by
  let k := code q.1.val.1*d^(n+1)+code q.1.val.2
  have lt : k < d^(n+1)*d^(n+1) := by
    have he := (finProdFinEquiv (finFunctionFinEquiv q.1.val.1,finFunctionFinEquiv q.1.val.2)).isLt
    change code q.1.val.2 + d^(n+1)*code q.1.val.1 < _ at he
    simpa only [k,Nat.mul_comm,Nat.add_comm] using he
  have lim := Nat.mul_le_mul_right (blocks*(h*b)) lt
  rw [Nat.succ_mul] at lim
  have hj := q.2.isLt
  change A.singleBase ≤ A.singleBase+k*(blocks*(h*b))+q.2.val ∧ _
  change _ ∧ A.singleBase+k*(blocks*(h*b))+q.2.val < _
  omega

/-- A packet stage preserves every previously correct singleton and every previously
correct vertex, even if the two opposing symbol groups are assigned to the same team. -/
theorem Data.packet_keeps (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (((A.packet pair high sel cross).before m (packetTrials n d blocks)).mem) x := by
  let D := A.packet pair high sel cross
  cases x with
  | vertex p v => exact D.before_preserves_vertexAt p v m hw le_rfl old _ le_rfl
  | single q side =>
    apply D.before_invariant m (fun u => u (A.singleAddr q) = wordBit w (A.value q.1.val q.2)) old _ _ le_rfl
    intro p _ z hold
    rw [D.visit_outside p z _ ?_]
    · exact hold
    have bounds := singleAddr_range A q
    change A.singleAddr q < A.packetAddr p ∨ A.packetAddr p+bankWidth n b h K s ≤ A.singleAddr q
    rcases sep p with small | large <;> omega

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowAddress

/-! # Addressing the declared coordinate row and bounding the actual workspaces -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical.Owned
open OwnedRowSetup

/-- Beginning of the temporary descriptor immediately after the global packet bank. -/
def head (l : Layout) (n b h K s : ℕ) : ℕ :=
  metadataHead l.bank (packetTrials n l.d l.blocks) (l.d*l.d) (bankWidth n b h K s)

/-- Native row-major address of one ordered group pair. -/
def atPair (base d n lo hi : ℕ) := base + (lo*d+hi)*(n+1)

/-- Address and arithmetic constraints on the actual primary and secondary arrays,
physical packet reservation, and fixed local template. -/
structure Space (l : Layout) (w n b h K s frame actual claimed : ℕ) : Prop where
  frameFit : l.Fits w n frame
  beforeHeader : frame+63 < l.header
  beforeActual : l.header+8 < actual
  beforeClaim : actual+(n+1) ≤ claimed
  beforeBank : claimed+l.d*l.d*(n+1) ≤ l.bank
  endRoom : head l n b h K s+8+h < 2^w
  trials : packetTrials n l.d l.blocks < 2^w
  width : selectorWidth n K h < 2^w
  count : Fintype.card (Selector n K h) < 2^w
  stride : bankWidth n b h K s < 2^w
  positive : 0 < bankWidth n b h K s
  edges : Fintype.card (Edge (n+1)) < 2^w
  dimension : n+1 < 2^w
  edgeWidth : s < 2^w

theorem bank_le_head (l : Layout) (n b h K s : ℕ) : l.bank ≤ head l n b h K s := by
  simp [head,metadataHead]

/-- Every addressed coordinate of the given group pair is before the packet reservation. -/
theorem row_before_bank {l : Layout} {w n b h K s frame actual claimed : ℕ}
    (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d) :
    atPair claimed l.d n lo.val hi.val + (n+1) ≤ l.bank := by
  have key : lo.val*l.d+hi.val+1 ≤ l.d*l.d := by
    calc
      _ ≤ (lo.val+1)*l.d := by have := hi.isLt; rw [Nat.add_mul,one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ lo.isLt
  have hle := Nat.mul_le_mul_right (n+1) key
  rw [Nat.add_mul,one_mul] at hle
  have bound := space.beforeBank
  unfold atPair
  omega

/-- Any register kept syntactically by a native fragment is unchanged on its
actual bounded return, alongside the full stated return predicate. -/
theorem withKeptRegs {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {r : Bank w} {m : Memory w} {cost : ℕ} {P : NatState → Prop}
    (ret : BoundedRun pub mac c r m cost P) :
    BoundedRun pub mac c r m cost (fun z => P z ∧ ∀ k, c.keeps k = true → z.reg k = readings r k) := by
  obtain ⟨es,t,mt,run,hcost,ok⟩ := ret
  exact ⟨es,t,mt,run,hcost,ok,fun k hk => congrArg Fin.val (run.keepsReg hk)⟩

/-- The local address setup reads the physical H[1] word and calculates exactly
the row declared for the two sorted group symbols. -/
theorem rowAddress_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (d actual claimed header : ℕ) (lo hi : Fin d)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (h5 : readings r 5 = n)
    (h9 : readings r 9 = actual) (h10 : readings r 10 = d)
    (h14 : readings r 14 = lo.val) (h15 : readings r 15 = hi.val)
    (pH : frameField (readings pub) (readings m) 63 = header) (hD : readings m (header+1) = claimed)
    (primary : readings pub 0+63 < 2^w) (secondary : header+1 < 2^w) (dim : n+1 < 2^w)
    (room : atPair claimed d n lo.val hi.val+(n+1) ≤ 2^w) :
    BoundedRun pub mac rowAddress r m rowAddress.slots (fun z =>
      z.reg 56 = 0 ∧ z.reg 57 = n+1 ∧ z.reg 58 = actual ∧ z.reg 59 = atPair claimed d n lo.val hi.val ∧
      z.mem = readings m ∧ ∀ k : Reg, rowAddress.keeps k = true → z.reg k = readings r k) := by
  have sa := CubeLengths.fieldSafe (w := w) 59 1 (readings pub) (readings m) (readings r) primary
    (by rw [pH,show (1 : Word 8).val = 1 by decide]; exact secondary)
  have num : lo.val*d+hi.val ≤ (lo.val*d+hi.val)*(n+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (lo.val*d+hi.val) (by omega : 1 ≤ n+1)
  have safe : rowAddress.safeReadOnly w (readings pub) (readings m) (readings r) := by
    simp (config := {decide := true}) [rowAddress,Code.block,Code.safeReadOnly,Code.evalNat,
      CubeLengths.fieldValue,addressOpFits,addressOp,sa,pH,hD,h1,h5,h10,h14,h15]
    unfold atPair at room
    omega
  obtain ⟨es,t,run,cap,e⟩ := rowAddress.runReadOnly pub mac m r safe
  refine ⟨es,t,m,run,cap,?_,?_,?_,?_,rfl,fun k hk => congrArg Fin.val (run.keepsReg hk)⟩ <;>
    change readings t _ = _ <;>
    simp (config := {decide := true}) [e,rowAddress,Code.block,Code.evalNat,CubeLengths.fieldValue,
      atPair,addressOp,pH,hD,h0,h1,h5,h9,h10,h14,h15]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowStrict

/-! # Exact verification of one strict local cube row

Starting with the cleared row and the packet bank's stored selectors, the
three native traversals count the selected packet edges and both orientations
of singleton endpoints. The final comparison reads the preserved declaration
and restores the vertex cursor on every returning path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM CubeLengths

/-- The native strict-row traversal and comparison return exactly for an accurate
declaration. Each returned path has the true subtotal in every coordinate and
preserves all memory outside the row and the decoded selector scratch. -/
theorem strictTail_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (B s base scratch bank stride claim saved : ℕ)
    (select : Packet n d blocks → Selector n K h) (declared : Fin (n+1) → ℕ)
    (ready : Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (cfg : SingleTally.Config i sym.val.1 sym.val.2 base (blocks*(h*B)) (.ofWords r m))
    (header : PacketTally.Header (readings m) (readings r 8) n K h base scratch s)
    (room : PacketTally.Rooms w n d blocks K h base scratch (readings r 8) bank stride)
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val))
    (fit : ∀ j : Fin (n+1), subtotals itemRow (crossCount B s select) i
      (Sym2.mk sym.val.1 sym.val.2) j < 2^w)
    (cleared : ∀ j : Fin (n+1), readings m (base+j.val) = 0)
    (h59 : readings r 59 = claim) (h61 : readings r 61 = saved)
    (claimWords : ∀ j : Fin (n+1), readings m (claim+j.val) = declared j)
    (outside : ∀ j : Fin (n+1), PacketTally.Outside n h base scratch (claim+j.val))
    (claimFit : claim+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq (DeclaredRow.strict n) (.seq SingleTally.swap (.seq finish compare))) r m
      (DeclaredRow.strictCost i sym blocks B K h + (3+(5+((n+1)*(rowBody.slots+1)+1))))
      (∀ j, subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j = declared j)
      (fun z => z.reg 7 = saved ∧
        (∀ j : Fin (n+1), z.mem (base+j.val) =
          subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j) ∧
        ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) := by
  let count := subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2)
  obtain ⟨es,t,mt,run,cost,rows,untouched⟩ := DeclaredRow.strict_run pub mac r m i sym B s
    base scratch bank stride select ready cfg header room ctr labelFit dim
    (fun j => by simpa only [cleared,Nat.zero_add] using packetFit)
    stored (fun j => by simpa only [cleared,Nat.zero_add] using fit j)
  have tallied : BoundedRun pub mac (DeclaredRow.strict n) r m (DeclaredRow.strictCost i sym blocks B K h)
      (fun z => (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
        (∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) ∧
        ∀ k : Reg, k ∈ ([0,1,5,9,22,23,59,61] : List Reg) → z.reg k = readings r k) :=
    ⟨es,t,mt,run,cost,fun j => by simpa only [cleared,Nat.zero_add,count] using rows j,untouched,
      fun k hk => congrArg Fin.val (run.keepsReg (strictTally_keeps n k hk))⟩
  apply ((tallied.asTest (strictTally_deterministic n)).seq
    (b := .seq SingleTally.swap (.seq finish compare)) (cb := 3+(5+((n+1)*(rowBody.slots+1)+1)))
    (ob := ∀ j, count j = declared j)
    (Q := fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
      ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) ?_).mono le_rfl
    (by simp only [true_and,count]) (fun _ hz => hz)
  intro t mt ht
  obtain ⟨trueRow,keepMem,regs⟩ := ht
  change ∀ j : Fin (n+1), readings mt (base+j.val) = count j at trueRow
  have claimed (j : Fin (n+1)) : readings mt (claim+j.val) = declared j :=
    (keepMem _ (outside j)).trans (claimWords j)
  apply (swapFinishCompare_run pub mac t mt n base claim saved
    ((regs 0 (by decide)).trans cfg.zero) ((regs 1 (by decide)).trans cfg.one)
    ((regs 5 (by decide)).trans cfg.dim) ((regs 9 (by decide)).trans cfg.row)
    ((regs 59 (by decide)).trans h59) ((regs 61 (by decide)).trans h61) dim room.rowWords claimFit).mono le_rfl
  · simp only [trueRow,claimed]
  · rintro z ⟨hm,cursor⟩
    exact ⟨cursor, fun j => (congrFun hm _).trans (trueRow j),
      fun x hx => (congrFun hm x).trans (keepMem x hx)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowDiagonal

/-! # Verifying the subtotal of a diagonal symbol row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM CubeLengths

/-- The diagonal singleton orientation computes the full physical subtotal. Comparing it
against the preserved claim returns precisely when every coordinate agrees. Every return
restores the vertex cursor and preserves all memory outside the computed row. -/
theorem diagonalTail_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a : Fin d)
    (B s base claim saved : ℕ) (select : Packet n d blocks → Selector n K h)
    (declared : Fin (n+1) → ℕ) (cfg : SingleTally.Config i a a base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (baseFit : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j < 2^w)
    (clear : ∀ j : Fin (n+1), readings m (base+j.val) = 0)
    (h59 : readings r 59 = claim) (h61 : readings r 61 = saved)
    (claimWords : ∀ j : Fin (n+1), readings m (claim+j.val) = declared j)
    (outside : ∀ j : Fin (n+1), claim+j.val < base ∨ base+(n+1) ≤ claim+j.val)
    (claimFit : claim+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq (SingleTally.oriented n) (.seq finish compare)) r m
      ((4+SingleTally.rowCost i a a (blocks*(h*B)))+(5+((n+1)*(rowBody.slots+1)+1)))
      (∀ j, subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j = declared j)
      (fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) =
        subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j) ∧
        ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) := by
  let count := subtotals itemRow (crossCount B s select) i (Sym2.mk a a)
  obtain ⟨es,t,mt,run,cost,rows,untouched⟩ := DeclaredRow.diagonal_run pub mac r m i a B s base select
    cfg ctr labelFit dim baseFit (fun j => by simpa only [clear,Nat.zero_add] using fit j)
  have tallied : BoundedRun pub mac (SingleTally.oriented n) r m (4+SingleTally.rowCost i a a (blocks*(h*B)))
      (fun z => (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
        (∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) ∧
        ∀ k : Reg, k ∈ ([0,1,5,9,22,23,59,61] : List Reg) → z.reg k = readings r k) :=
    ⟨es,t,mt,run,cost,fun j => by simpa only [clear,Nat.zero_add,count] using rows j,untouched,
      fun k hk => congrArg Fin.val (run.keepsReg (diagonalTally_keeps n k hk))⟩
  apply ((tallied.asTest (diagonalTally_deterministic n)).seq
    (b := .seq finish compare) (cb := 5+((n+1)*(rowBody.slots+1)+1)) (ob := ∀ j, count j = declared j)
    (Q := fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) ?_).mono le_rfl
    (by simp only [true_and,count]) (fun _ hz => hz)
  rintro u mu ⟨actual,keepMem,regs⟩
  change ∀ j : Fin (n+1), readings mu (base+j.val) = count j at actual
  have claimed (j : Fin (n+1)) : readings mu (claim+j.val) = declared j :=
    (keepMem _ (outside j)).trans (claimWords j)
  apply (finishCompare_run pub mac u mu n base claim saved
    ((regs 0 (by decide)).trans cfg.zero) ((regs 1 (by decide)).trans cfg.one)
    ((regs 5 (by decide)).trans cfg.dim) ((regs 9 (by decide)).trans cfg.row)
    ((regs 59 (by decide)).trans h59) ((regs 61 (by decide)).trans h61) dim baseFit claimFit).mono le_rfl
  · simp only [actual,claimed]
  · rintro z ⟨mem,cursor⟩
    exact ⟨cursor,fun j => (congrFun mem _).trans (actual j),fun x hx => (congrFun mem x).trans (keepMem x hx)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRawSingleFrame

/-! # Protected words through a singleton row on arbitrary routed input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Physical.Owned Cube.Scatter VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Owned CellDispatch

/-- In a returning singleton row, only accepted families can write and each writes in its
real ordered-pair interval. All protected source words and low loop controls survive, even
if a crossing word read by the scatter is an arbitrary machine word. -/
theorem singleLoop_raw_frame {w n d len : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (D : SingleRowData n d len) (src : Set ℕ) (orig : Bank w) (old : Memory w)
    (ready : singleReady D.axis D.left D.right 0 (.ofWords orig old)) (width : readings orig 21 = len)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings old ((pub 0).val+56) = d^(n+1)) (bankAt : readings old ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n d len (pub 0).val D.bank)
    (protect : ∀ k : Fin (singlePairTrials n d), D.selected k → ∀ x ∈ src, x < D.address k ∨ D.address k+len ≤ x)
    {es t mt} (path : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) orig old es t mt) :
    (∀ j : Reg, j.val < 24 → j ≠ 18 → t j = orig j) ∧ (∀ x ∈ src, mt x = old x) ∧ t 36 = orig 36 := by
  let I (r : Bank w) (m : Memory w) := (∀ j : Reg, j.val < 24 → j ≠ 18 → r j = orig j) ∧
    ∀ x ∈ src, m x = old x
  let body := Code.seq (singleCandidate n) (.seq (.ifEq 40 1 scatterSingle .nop) (.binary .add 18 18 1))
  have step {r : Bank w} {m : Memory w} {gs u mu} (inv : I r m) (lt : r 18 < r 19)
      (run : Runs pub mac body r m gs u mu) : I u mu := by
    obtain ⟨r0,r1,r10,r11,r12,r14,r15,_,r19⟩ := ready
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (inv.1 j hj hn)
    let k : Fin (singlePairTrials n d) := ⟨readings r 18, by
      have h19 : readings r 19 = singlePairTrials n d := (low _ (by decide) (by decide)).trans r19
      exact h19 ▸ lt⟩
    obtain ⟨_,v,mv,_,_,candidate,tail⟩ := seq_split run
    obtain ⟨_,y,my,_,_,branch,inc⟩ := seq_split tail
    obtain ⟨fu,fv,key,dst⟩ := D.fits k room.keys room.allocation
    have prepared := (singleCandidate_run pub mac r m D.axis D.left D.right k
      ((low 0 (by decide) (by decide)).trans r0) ((low 1 (by decide) (by decide)).trans r1)
      ((low 10 (by decide) (by decide)).trans r10) ((low 11 (by decide) (by decide)).trans r11)
      ((low 12 (by decide) (by decide)).trans r12) ((low 14 (by decide) (by decide)).trans r14)
      ((low 15 (by decide) (by decide)).trans r15) rfl fu fv).asTest (singleCandidate_deterministic n)
    obtain ⟨lcode,rcode,flag,preserve,sameMem⟩ := (prepared.sound candidate).2
    have v1 : readings v 1 = 1 := (preserve _ (by decide)).trans ((low _ (by decide) (by decide)).trans r1)
    have v21 : readings v 21 = len := (preserve _ (by decide)).trans ((low _ (by decide) (by decide)).trans width)
    have mb (x : ℕ) (hx : x ∈ src) : mv x = old x :=
      (Fin.ext (congrFun sameMem x)).trans (inv.2 x hx)
    have lowY (j : Reg) (hj : j.val < 24) : y j = v j :=
      branch.keepsReg ((by decide : ∀ j : Reg, j.val < 24 → (Code.ifEq 40 1 scatterSingle .nop).keeps j = true) j hj)
    have lowU (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) : u j = orig j :=
      (inc.keepsReg (by simp [Code.keeps,hn])).trans ((lowY j hj).trans ((Fin.ext (preserve j hj)).trans (inv.1 j hj hn)))
    have im : mu = my := by
      have bump : Runs pub mac (.binary .add 18 18 1) y my [tick w] (Function.update y 18 (y 18+y 1)) my :=
        Runs.localStep _ rfl rfl
      exact (inc.unique_of_deterministic (by decide) bump).2.2
    obtain ⟨_,_,chosen⟩ := eq_split branch
    refine ⟨lowU,fun x hx => im ▸ ?_⟩
    by_cases passed : v 40 = v 1
    · rw [ite_eq_left passed] at chosen
      have ok : D.selected k := by
        by_contra wrong
        have wrong' : ¬ singleTrialValid D.axis D.left D.right k := wrong
        have h40 : readings v 40 = 0 := by simpa only [NatState.ofWords,ite_eq_right wrong'] using flag
        have eqn : readings v 40 = readings v 1 := congrArg Fin.val passed
        omega
      have oldZ := (congrArg Fin.val (mb _ frameZ)).trans zAt
      have oldB := (congrArg Fin.val (mb _ frameBank)).trans bankAt
      exact (scatterSingle_raw_outside D.bank (d^(n+1)) len (D.codes k).1 (D.codes k).2
        lcode rcode v21 oldZ oldB room.frameFit key dst chosen x (protect k ok x hx)).trans (mb x hx)
    · rw [ite_eq_right passed] at chosen
      have nop : Runs pub mac .nop v mv [tick w] v mv := Runs.localStep _ rfl rfl
      exact (congrFun (chosen.unique_of_deterministic (by decide) nop).2.2 x).trans (mb x hx)
  have result := (path.while_invariant 18 19 body I step rfl ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩).1
  have k36 := (singleCandidate_frame n).2.1
  have kept : (rowLoop (singleCandidate n) scatterSingle).keeps 36 = true := by
    change ((singleCandidate n).keeps 36 && true) = true
    simpa only [Bool.and_true] using k36
  exact ⟨result.1,result.2,path.keepsReg kept⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRawPacketStage

/-! # Raw selector observations from the actual packet-stage entry frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned OwnedVertex

variable {w n b h K s : ℕ}

/-- The real setup and the returning packet scan reveal each native selector
chunk. The observations do not presuppose any selector tuple. -/
theorem rawPacketStage_chunks (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols l.d) (high : Bool)
    (sel : ℕ) (chunks : Fin (packetTrials n l.d l.blocks) → List Bool) (r : Bank w) (m : Memory w)
    (entry : Entry i pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (start : r 36 = word w sel) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : PacketRoom l w n b h K s (pub 0).val)
    (source : ∀ p : Packet n l.d l.blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt l.bank (bankWidth n b h K s) p ∨ bankAt l.bank (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (length : ∀ t, packetTrialValid t → (chunks t).length = selectorWidth n K h)
    (bits : ∀ t, packetTrialValid t → Resident src m
      (sel+selectedPrefix (blocks := l.blocks) i pair t.val*selectorWidth n K h) (chunks t))
    {es t mt} (path : Runs pub mac (packetStage n b h K s) r m es t mt) :
    Keeps r t ∧ t 36 = word w (sel+(2*l.blocks*(l.d.choose 2)^n)*selectorWidth n K h) ∧
      (∀ x ∈ src, mt x = m x) ∧
      ∀ k : Fin (packetTrials n l.d l.blocks), ∀ hk : packetTrialValid k,
        ∃ u : Selector n K h, chunks k = selectorStream u ∧ SelectorRead.Stored (readings mt)
          (bankAt l.bank (bankWidth n b h K s) (packetRowEquiv i pair ⟨k,hk⟩).val) u := by
  obtain ⟨v,mv,_,_,_,setup,scan⟩ := Runs.seq_iff.mp path
  have count : Fintype.card (Selector n K h) < 2^w := (le_max_left ..).trans_lt fit.keys
  have width : selectorWidth n K h < 2^w := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)).trans_lt count
  have first := (OwnedRowSetup.packet_run pub mac r m l i pair b h K s loaded fit.layout
    fit.trials width count fit.stride entry.zero entry.one entry.axis entry.left entry.right).asTest
    (OwnedRowSetup.packet_deterministic ..)
  obtain ⟨ready,dim,bitsAt,countAt,keep,mem⟩ := (first.sound setup).2
  have hm : mv = m := funext fun j => Fin.ext (congrFun mem j)
  subst mv
  obtain ⟨low,rest⟩ := rawPacketLoop_return src i pair high l.bank sel chunks v m ready
    ((keep 3 (by decide)).trans group) ((keep 4 (by decide)).trans entry.axis) dim bitsAt countAt
    ((Fin.ext (keep 36 (by decide))).trans start) fit.positive fit.keys fit.bank source length bits scan
  exact ⟨keeps_setup_loop keep low,rest⟩

/-- The raw selector prefix at the directed physical address is the exact encoding
of a recovered packet tuple on this row. This follows from an arbitrary returning
packet stage even if its declared crossing length or crossing words are wrong. -/
theorem rawPacketStage_return (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols l.d) (high : Bool)
    (sel : ℕ) (raw : List Bool) (r : Bank w) (m : Memory w)
    (entry : Entry i pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (start : r 36 = word w sel) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : PacketRoom l w n b h K s (pub 0).val)
    (source : ∀ p : Packet n l.d l.blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt l.bank (bankWidth n b h K s) p ∨ bankAt l.bank (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (len : raw.length = 2*l.blocks*(l.d.choose 2)^n*selectorWidth n K h) (bits : Resident src m sel raw)
    {es t mt} (path : Runs pub mac (packetStage n b h K s) r m es t mt) :
    Keeps r t ∧ t 36 = word w (sel+raw.length) ∧ (∀ x ∈ src, mt x = m x) ∧
      ∃ S : Packet n l.d l.blocks → Selector n K h, raw = commonSelectors S i pair ∧
        ∀ p : Packet n l.d l.blocks, p.1.1 i = pair →
          SelectorRead.Stored (readings mt) (bankAt l.bank (bankWidth n b h K s) p) (S p) := by
  let offset (t : Fin (packetTrials n l.d l.blocks)) := selectedPrefix (blocks := l.blocks) i pair t.val*selectorWidth n K h
  have size := selectorChunk_fits K h raw i pair len
  obtain ⟨control,endSel,keep,checked⟩ := rawPacketStage_chunks pub mac l src i pair high sel
    (selectorChunk K h raw i pair) r m entry group start loaded fit source
    (fun t ht => rawChunk_length raw (offset t) _ (size t ht))
    (fun t ht => bits.chunk (offset t) _ ((Nat.le_add_right ..).trans (size t ht))) path
  obtain ⟨S,encoded,stored⟩ := exists_selectors_of_chunks i pair raw len
    (fun p u => SelectorRead.Stored (readings mt) (bankAt l.bank (bankWidth n b h K s) p) u) checked
  exact ⟨control,len.symm ▸ endSel,keep,S,encoded,fun p hp => stored ⟨p,hp⟩⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end
