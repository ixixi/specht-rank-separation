module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0192
public import OAI.Computability.BorderVNP.PlaneProof.S0113
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0070
public import OAI.Computability.BorderVNP.PlaneProof.S0231
public import OAI.Computability.BorderVNP.PlaneProof.S0033
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0201
public import OAI.Computability.BorderVNP.PlaneProof.S0233
public import OAI.Computability.BorderVNP.PlaneProof.S0139

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMEvaluation

/-! # The complete native tally evaluator on its physical allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand storeAll storeAll_before)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0183 (resident_congr)

/-- Materialize the sparse records and initialize this team's local counter array. -/
def prepareTallies : Code := .seq DiagonalTallyMaterialize.materialize clear

/-- Compute the local increments, check the common row, aggregate and serialize every
parameter exponent and scalar multiplicity for the residue reader. -/
def evaluateTallies : Code := .seq prepareTallies complete

variable {w : ℕ}

/-- The initial data at the entry following the private cell and cube lookup calls.
Every condition concerns the input memory or natural sizes of the source records. -/
structure Arena.Source (a : Arena) (pub : Arg → Word w) (m : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) : Prop where
  /-- Address space for this team's arena. -/
  fits : a.Fits w (pub 0).val
  /-- Scalar directory at entry. -/
  directory : a.frame.resident pub m
  /-- Output encoder directory at entry. -/
  bitsDirectory : serializeFrame pub m (a.bitFrame w) a.dim
  /-- First physical input descriptor, passed from cell and packet evaluation. -/
  inputPtr : (m ((pub 0).val+44)).val=p
  /-- Native inputs, including the actual returned values reached by the five-word descriptors. -/
  operands : DiagonalTallyMaterialize.supplied m a.fresh p os
  /-- Number of source operands. -/
  count : os.length=a.count
  /-- Every parameter and gadget ID belongs to this common coordinate bank. -/
  coords : ∀ o∈os,o.pair.1<a.dim
  /-- The sums of nonnegative local increments fit into a word. -/
  sums : ∀ j<a.dim,incrementAt a.frame.localBase (a.frame.localBase+j) (os.map Operand.pair)<2^w
  /-- The common prefix provides the actual raw bit words in memory. -/
  raw : DiagonalTallyBits.WordsAt m a.raw xs
  /-- Rectangular field count. -/
  number : xs.length=a.teams*a.dim
  /-- Fixed field width. -/
  lengths : ∀ x∈xs,x.length=a.width

/-- The natural increment at one true coordinate before the common claim is read. -/
def Arena.localRow (a : Arena) (os : List Operand) (c : ℕ) : ℕ :=
  incrementAt a.frame.localBase (a.frame.localBase+c) (os.map Operand.pair)

/-- Complete step bound with sparse input work and the explicit rectangular decode,
aggregation and serialization work. -/
def Arena.work (a : Arena) (w : ℕ) (os : List Operand) : ℕ :=
  DiagonalTallyMaterialize.setup.slots+21*os.length+8*(os.map fun o => o.digits.length).sum+1+
    (clearSetup.slots+4*a.dim+1)+costBound a.frame+serializeSetup.slots+10*(a.dim*w)+1

private theorem supplied_ptr_bound (m : Memory w) (limit p : ℕ) (os : List Operand)
    (h : DiagonalTallyMaterialize.supplied m limit p os) (pfit : p<2^w) (room : limit<2^w) :
    p+5*os.length < 2^w := by
  induction os generalizing p with
  | nil => simpa using pfit
  | cons o os ih =>
    obtain ⟨hp,_,_,_,tail⟩ := h
    have h := ih (p+5) tail (by omega)
    simp only [List.length_cons,Nat.mul_succ]; omega

private theorem Arena.prepare_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p) :
    ∃ es t, Runs pub mac prepareTallies s m es t (a.initialized m os) ∧
      traceCost es ≤ DiagonalTallyMaterialize.setup.slots+21*os.length+
        8*(os.map fun o => o.digits.length).sum+1+(clearSetup.slots+4*a.dim+1) := by
  have hf := h.fits.frameFit
  have hroom : a.fresh+2*a.count<2^w := hf.2.2.1
  have dir := h.fits.dir
  have hdir : (pub 0).val+44<2^w := by omega
  have hptr : p<2^w := h.inputPtr ▸ (m ((pub 0).val+44)).isLt
  have frame : DiagonalTallyMaterialize.frameAt pub m p a.fresh os.length :=
    ⟨h.inputPtr,h.directory.2.2.1,h.directory.2.2.2.1.trans h.count.symm⟩
  obtain ⟨x,t,rx,hx,_,_⟩ := DiagonalTallyMaterialize.materialize_runs pub mac s m os p a.fresh a.fresh
    frame h.operands le_rfl hdir (supplied_ptr_bound m _ _ os h.operands hptr (by omega)) (h.count ▸ hroom)
  have resident := resident_congr a.frame pub m (storeAll m a.fresh os) h.directory
    (fun j _ hj => storeAll_before m a.fresh j os (by omega))
  obtain ⟨y,u,ry,hy⟩ := clear_runs pub mac t (storeAll m a.fresh os) a.frame resident hf
  refine ⟨_,_,rx.seq ry,?_⟩
  rw [show traceCost (x++y) = traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add hx hy

private theorem Arena.initialized_count (a : Arena) (m : Memory w) (os : List Operand) (c : ℕ) (hc : c<a.dim) :
    DiagonalTallyScatter.after a.frame.localBase (os.map Operand.pair) (a.initialized m os) (a.frame.localBase+c) =
      word w (a.localRow os c) := by
  simp [DiagonalTallyScatter.after,Arena.initialized,cleared,Arena.localRow,hc]

/-- Genuine execution from the source memory for every matching local row. Every output
bit is the corresponding low-to-high bit of the global sum read from the common prefix. -/
theorem evaluateTallies_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p)
    (matchRow : ∀ c<a.dim,word w (a.localRow os c)=claimWord a.frame xs a.team c) :
    ∃ es t m', Runs pub mac evaluateTallies s m es t m' ∧ traceCost es ≤ a.work w os ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c<a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c*w+j)) =
        word w (((∑ i : Fin a.teams,claimWord (w := w) a.frame xs i.val c).val.testBit j).toNat) := by
  obtain ⟨x,t,rx,hx⟩ := a.prepare_runs pub mac s m os xs p h
  have hi := a.input pub m os xs p h.fits h.directory h.operands h.count h.coords h.sums h.raw h.number h.lengths
  have hdir : (pub 0).val+43<2^w := by
    have hd := h.fits.dir
    have hroom : a.fresh+2*a.count<2^w := h.fits.frameFit.2.2.1
    omega
  obtain ⟨y,u,mu,ry,hy,_,bits⟩ := complete_runs pub mac t (a.initialized m os) a.frame (a.bitFrame w)
    (os.map Operand.pair) xs hi (fun c hc => (a.initialized_count m os c hc).trans (matchRow c hc))
    h.fits.bitFit hdir rfl (a.finalFrame pub m os xs h.fits h.bitsDirectory hi)
  have run := rx.seq ry
  refine ⟨_,_,_,run,?_,ordinary_run (show ordinary evaluateTallies = true by decide) run,bits⟩
  rw [show traceCost (x++y) = traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  change traceCost y ≤ costBound a.frame+serializeSetup.slots+10*(a.dim*w)+1 at hy
  unfold Arena.work; omega

/-- Conversely, every returning execution forces the numerical claim of this team. -/
theorem evaluateTallies_sound (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p) {es t mt} (run : Runs pub mac evaluateTallies s m es t mt) :
    ∀ c<a.dim,word w (a.localRow os c)=claimWord a.frame xs a.team c := by
  obtain ⟨_,u,rx,_⟩ := a.prepare_runs pub mac s m os xs p h
  have hi := a.input pub m os xs p h.fits h.directory h.operands h.count h.coords h.sums h.raw h.number h.lengths
  cases run with
  | atom h _ _ => cases h
  | seq prep rest =>
    obtain ⟨_,rfl,rfl⟩ := rx.unique_of_deterministic (by decide) prep
    intro c hc
    exact (a.initialized_count m os c hc).symm.trans
      (complete_sound pub mac u (a.initialized m os) a.frame (os.map Operand.pair) xs hi rest c hc)

/-- When the actual natural rows are supplied in the common prefix, the physical
output bank carries the bits of their ordinary integer sums. This includes all carries
between little-endian digits and uses one instruction history for each fixed assignment. -/
theorem evaluateTallies_natural_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (p : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ)
    (h : a.Source pub m os (broadcast a.width rows) p) (rowFit : ∀ i c, rows i c<2^a.width)
    (localCounts : ∀ c, a.localRow os c.val = rows ⟨a.team,h.fits.team⟩ c)
    (sumFit : ∀ c, ∑ i, rows i c < 2^w) :
    ∃ es t m', Runs pub mac evaluateTallies s m es t m' ∧ traceCost es ≤ a.work w os ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  have each (i : Fin a.teams) (c : Fin a.dim) :
      claimWord (w := w) a.frame (broadcast a.width rows) i.val c.val=word w (rows i c) := by
    exact (claimWord_fieldWord a.frame rfl _ i c).trans (fieldWord_broadcast rows rowFit i c)
  obtain ⟨es,t,mt,run,work,trace,bits⟩ := evaluateTallies_runs a pub mac s m os _ p h (fun c hc =>
    (congrArg (word w) (localCounts ⟨c,hc⟩)).trans (each ⟨a.team,h.fits.team⟩ ⟨c,hc⟩).symm)
  refine ⟨es,t,mt,run,work,trace,fun c j hj => ?_⟩
  exact (bits c.val c.isLt j hj).trans (congrArg (fun q : ℕ => word w (q.testBit j).toNat)
    (claimSum_val (w := w) a.frame _ c.val (fun i => rows i c) (fun i => each i c) (sumFit c)))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterCableAddress

/-! # The native ordered label-pair address recovers the actual packet end

The kind bit distinguishes singletons. For a full pair, dividing the cable
ordinal by the block width selects the packet's block, and the remaining
ordinal selects its demand bit. The first label comparison gives the orientation
and the remaining comparisons give the actual antipodal vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostAddress

open PairDirectory Physical Tally VPVNP.MotifBase

variable {n d blocks width : ℕ}

/-- Little-endian code of a product-alphabet label. -/
def code {a : ℕ} (x : Label a d) : ℕ := (finFunctionFinEquiv x).val

/-- The native digit used at each coordinate is the corresponding label symbol. -/
theorem code_digit {a : ℕ} (x : Label a d) (j : Fin a) : digit d (code x) j.val = (x j).val :=
  VertexIndex.digit_number x j

/-- The kind flag of the native pair directory detects exactly the physical full pairs. -/
theorem code_kind (u v : Label (n+1) d) : kind d (code u) (code v) (n+1) = 1 ↔ ∀ j, u j ≠ v j := by
  rw [kind_one_iff]
  constructor
  · intro h j he
    exact h j j.isLt (by rw [code_digit,code_digit,he])
  · intro h j hj he
    let k : Fin (n+1) := ⟨j,hj⟩
    exact h k (Fin.ext ((code_digit u k).symm.trans (he.trans (code_digit v k))))

private theorem flip_code (u v : Label (n+1) d) (j : Fin (n+1)) :
    flip d (code u) (code v) j.val = (decide (v j < u j)).toNat := by
  rw [PairDirectory.flip,code_digit,code_digit]
  rfl

private theorem boxDigit (u v : Label (n+1) d) (full : ∀ j, u j ≠ v j) (j : Fin (n+1)) :
    (finProdFinEquiv (((fullPairEquiv _ _) ⟨(u,v),full⟩).1 j).val).val =
      pairDigit d (code u) (code v) j.val := by
  rw [pairDigit,code_digit,code_digit]
  rcases lt_or_gt_of_ne (full j) with lt | gt
  · change ((if h : u j < v j then _ else _) : Symbols d).val.2.val +
        d*((if h : u j < v j then _ else _) : Symbols d).val.1.val = _
    rw [dite_eq_left lt,min_eq_left (show (u j).val ≤ (v j).val from lt.le),max_eq_right (show (u j).val ≤ (v j).val from lt.le)]
    ring
  · change ((if h : u j < v j then _ else _) : Symbols d).val.2.val +
        d*((if h : u j < v j then _ else _) : Symbols d).val.1.val = _
    rw [dite_eq_right gt.not_gt,min_eq_right (show (v j).val ≤ (u j).val from gt.le),max_eq_left (show (v j).val ≤ (u j).val from gt.le)]
    ring

/-- The block-zero field of a directory row plus the block number is the
stable global packet ordinal used by the team ownership scan. -/
theorem packet_rank (u v : Label (n+1) d) (full : ∀ j, u j ≠ v j) (block : Fin blocks) :
    let parts := fullPairEquiv _ _ ⟨(u,v),full⟩
    Physical.Owned.packetIndex ((parts.1,parts.2 0),block) =
      firstPacketIndex d (code u) (code v) (n+1) blocks + block.val := by
  intro parts
  unfold Physical.Owned.packetIndex firstPacketIndex
  have rank : (finFunctionFinEquiv (fun j => finProdFinEquiv (parts.1 j).val)).val =
      cubeRank d (code u) (code v) (n+1) := by
    rw [finFunctionFinEquiv_apply,cubeRank,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· * (d*d)^j.val) (boxDigit u v full j)
  have orient : (parts.2 0).toNat = orientation d (code u) (code v) (n+1) := by
    simp only [orientation,Nat.succ_ne_zero,ite_false]
    exact (flip_code u v 0).symm
  change (_*2 + (parts.2 0).toNat)*blocks+block.val = _
  rw [rank,orient]

/-- The numeric vertex field is the corner supplied to the concrete antipodal table. -/
theorem vertex_rank (u v : Label (n+1) d) :
    (vertexOrder n (fun j => finTwoEquiv.symm (decide (v j.succ < u j.succ)))).val =
      vertexNo d (code u) (code v) (n+1) := by
  change (finFunctionFinEquiv (fun j : Fin n => finTwoEquiv.symm (decide (v j.succ < u j.succ)))).val = _
  rw [finFunctionFinEquiv_apply,vertexNo,← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  simp only [Fin.val_zero,ite_eq_left,zero_add,Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fin.val_succ,flip_code]
  have hb (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  rw [hb]

/-- Exact split at a full pair, including source orientation, the ordinal quotient,
the corner, and the within-block bit. -/
theorem split_full (u v : Label (n+1) d) (j : Fin (blocks*width)) (full : ∀ k, u k ≠ v k) :
    let parts := fullPairEquiv _ _ ⟨(u,v),full⟩
    splitSlot n d blocks width ((u,v),j) =
      .inl (((parts.1,parts.2 0),(finProdFinEquiv.symm j).1),
        (fun i => finTwoEquiv.symm (parts.2 i.succ)),(finProdFinEquiv.symm j).2) := by
  intro parts
  simp only [splitSlot,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    Equiv.sumCompl_symm_apply_of_pos (a := (u,v)) (p := fun q : Label (n+1) d × Label (n+1) d => ∀ k, q.1 k ≠ q.2 k) full]
  rfl

/-- At a repeated symbol the native slot is the same singleton bit at both ends. -/
theorem split_single (u v : Label (n+1) d) (j : Fin (blocks*width)) (single : ¬∀ k, u k ≠ v k) :
    splitSlot n d blocks width ((u,v),j) = .inr (⟨(u,v),single⟩,j) := by
  simp only [splitSlot,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    Equiv.sumCompl_symm_apply_of_neg (a := (u,v)) (p := fun q : Label (n+1) d × Label (n+1) d => ∀ k, q.1 k ≠ q.2 k) single]
  rfl

/-- Address read by a native cell-copy instruction or a padding-bit guard. -/
def address (d axes blocks width packetBank bankWidth selectors singleBank u v ordinal : ℕ) (dst : Bool) : ℕ :=
  if kind d u v axes = 1 then
    packetBank+(firstPacketIndex d u v axes blocks + ordinal/width)*bankWidth+
      (selectors+(2*vertexNo d u v axes + dst.toNat)*width+ordinal%width)
  else singleBank+(u*d^axes+v)*(blocks*width)+ordinal

/-- The emitted arithmetic address equals the reservation of the genuine singleton or packet demand end. -/
theorem address_eq_split {h b K s : ℕ} (packetBank singleBank : ℕ) (dst : Bool)
    (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) :
    address d (n+1) blocks (h*b) packetBank (bankWidth n b h K s) (selectorWidth n K h)
      singleBank (code u) (code v) j.val dst =
      match splitSlot n d blocks (h*b) ((u,v),j) with
      | .inl (p,a,k) => packetBank+Physical.Owned.packetIndex p*bankWidth n b h K s+
          demandOffset n b h K (a,dst) k
      | .inr single => singleBank+(code single.1.val.1*d^(n+1)+code single.1.val.2)*(blocks*(h*b))+single.2.val := by
  by_cases full : ∀ k, u k ≠ v k
  · rw [split_full u v j full,address,ite_eq_left ((code_kind u v).mpr full)]
    simp only [packet_rank,demandOffset,endOrder_val]
    change _ = packetBank+(firstPacketIndex d (code u) (code v) (n+1) blocks+j.val/(h*b))*_+
      (selectorWidth n K h+(dst.toNat+2*(vertexOrder n (fun i => finTwoEquiv.symm (decide (v i.succ < u i.succ)))).val)*(h*b)+j.val%(h*b))
    rw [vertex_rank]
    ring
  · rw [split_single u v j full,address,ite_eq_right (fun e => full ((code_kind u v).mp e))]

end Cube.HostAddress

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupWeightClock

/-! # The sparse public clock for the actual group scheduler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Filter

/-- Tick allowance of the histogram, first-minimum assignment and capacity check. -/
def checkedTicks (l : Layout) (teams : TeamNative.Layout) :=
  ticks l + TeamNative.assignmentTicks teams +
    (TeamBudget.setup.slots+(teams.r+1)*(TeamBudget.row.slots+1)+1)

/-- Exact native instruction accounting for the three consecutive stages. -/
theorem checkedTicks_eq (l : Layout) (teams : TeamNative.Layout) (hg : teams.groups = l.groups) :
    checkedTicks l teams = 124+13*l.groups+21*(l.groups*l.groups)+13*l.cells+
      13*(teams.r+1)+12*(l.groups*(teams.r+1)) := by
  change 66+(l.groups*4+2+(l.groups*l.groups*21+2+(l.cells*13+2)))+
    (22+(4*(teams.r+1)+2+(teams.groups*(12*(teams.r+1)+9)+2)))+
    (25+(teams.r+1)*9+1) = _
  rw [hg]
  ring

/-- The native group scheduler fits the public descriptor envelope from Section 8.1. -/
theorem checkedTicks_le_envelope (l : Layout) (teams : TeamNative.Layout) (Z : ℕ)
    (hg : teams.groups = l.groups) (hr : teams.r+1 ≤ l.groups) (hd : l.groups ≤ Z) :
    checkedTicks l teams ≤ MeanChoice.scanEnvelope 256 l.cells 0 Z := by
  let A := (l.cells+1)*(Z+1)^6
  have pos : 0 < (Z+1)^6 := pow_pos (Nat.zero_lt_succ _) _
  have one : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) pos.ne')
  have cells : l.cells ≤ A := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ pos)
  have power : (Z+1)^2 ≤ (Z+1)^6 := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have room : (Z+1)^2 ≤ A := power.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  rw [pow_two] at room
  have dz : l.groups*l.groups ≤ A := (Nat.mul_self_le_mul_self (hd.trans (Nat.le_succ _))).trans room
  have dr : l.groups*(teams.r+1) ≤ A := (Nat.mul_le_mul_left _ hr).trans dz
  have gd : l.groups ≤ A := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ teams.r)).trans dr
  have rd : teams.r+1 ≤ A := hr.trans gd
  rw [checkedTicks_eq _ _ hg,MeanChoice.scanEnvelope]
  change _ ≤ 256*(l.cells+1)*(0+1)*(Z+1)^6
  rw [Nat.mul_one,Nat.mul_assoc]
  change _ ≤ 256*A
  omega

/-- The threshold is chosen before team size, cell count and the actual RAM layout.
Together with the grouping-room bounds this puts the full checked schedule
strictly below the public term `r n^0.95` of (8.3). -/
theorem eventually_checkedTicks {α : ℝ} (hα : 0 < α) (a B : ℕ) (small : α*a < 1/10^6) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout),
      1 ≤ r → teams.groups = l.groups → teams.r+1 ≤ l.groups → l.groups ≤ labelCount α a n →
      (l.cells : ℝ) ≤ B*r*(n : ℝ)^(9/10 : ℝ) → (checkedTicks l teams : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small 256 B] with n hn
  intro r l teams hr hg hR hd hc
  have bound := checkedTicks_le_envelope l teams (labelCount α a n) hg hR hd
  exact (Nat.cast_le (α := ℝ).2 bound).trans_lt (hn r l.cells 0 hr hc (by
    simpa using Real.rpow_nonneg (Nat.cast_nonneg n) (1/100 : ℝ)))

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupNativeEventually

/-! # Eventual acceptance of the physical team-weight guard

Fix the packet format over the field before taking the processor length large.
The same threshold works for every team multiplicity, passing selector
declaration, balanced labeling, and admissible delivery inventory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical TeamScales Filter

universe u v

/-- At the paper's rounded dimensions, a verified group schedule satisfies both
native capacity tests on its actual output memory. -/
theorem PacketFormat.eventually_budget_passes {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout) (blocks : ℕ)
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
      (⟨teams.r+1,exterior ξ r k,teams.totals⟩ : TeamBudget.Layout).Passes mem := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap,
    eventually_ge_atTop 1] with k room hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small localCap pad
  rw [← blockCount] at pad
  have hd : 0 < l.groups := by
    rw [groups]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ) < k) _)
  have cap := result.team_le_exterior image p.s select pass (exterior ξ r k) p.expansion
    (by dsimp [PacketFormat.expansion]; omega) hd η hη.le fixed p.expansion_le p.width p.selector balanced
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) localCap pad (dataCap _ data)
  exact result.passes_of_physical image (exterior ξ r k) cap

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedVertexWriter

/-! # Writing the local packet-vertex reference directory

Each incident group processes its own half of the packet vertices. The native
loop writes three words per vertex: the packet bit-bank base, the selected term
ordinal, and the canonical physical vertex ordinal. It visits each local rank
once and writes exactly three words without touching the packet bit bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Initialize the local rank and the three small arithmetic constants. -/
def setup : Code := .block [.constant 53 0, .constant 54 1, .constant 55 2, .constant 56 3]

/-- Emit one owned vertex triple. Input registers 24, 43, 44, 45, 46, 47
hold the packet base, selector, binary place, fixed bit, local count, and
directory base. The running local rank is register 53. -/
def body : Code := .block [
  .binary .div 50 53 44, .binary .mul 50 55 50, .binary .add 50 50 45,
  .binary .mul 50 44 50, .binary .mod 51 53 44, .binary .add 50 50 51,
  .binary .mul 51 56 53, .binary .add 51 47 51, .store 51 24, .binary .add 51 51 54,
  .store 51 43, .binary .add 51 51 54, .store 51 50, .binary .add 53 53 54]

/-- Complete sparse directory pass for one packet incident at one local grouping symbol. -/
def pass : Code := .seq setup (.whileLt 53 46 body)

/-- Resulting shared memory after a prefix of the local ranks. -/
def image (base packet selector scale bit : ℕ) (before : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => before
  | k+1 => Function.update (Function.update (Function.update
      (image base packet selector scale bit before k) (base+3*k) packet) (base+3*k+1) selector)
      (base+3*k+2) (insertBit scale bit k)

/-- Every triple in a written prefix contains precisely its declared packet base,
selector ordinal, and the inserted physical vertex index. -/
theorem image_at {k j : ℕ} (hj : j < k) (base packet selector scale bit : ℕ) (before : ℕ → ℕ) :
    let m := image base packet selector scale bit before k
    m (base+3*j) = packet ∧ m (base+3*j+1) = selector ∧ m (base+3*j+2) = insertBit scale bit j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k
    · subst j
      simp [image, Function.update_of_ne]
    · have hj' : j < k := by omega
      simpa only [image, Function.update_of_ne (show base+3*j ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j ≠ base+3*k by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k by omega)] using ih hj'

/-- Words outside the output triple array retain their initial contents. -/
theorem image_outside (base packet selector scale bit : ℕ) (before : ℕ → ℕ) (k x : ℕ)
    (hx : x < base ∨ base+3*k ≤ x) : image base packet selector scale bit before k x = before x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [image, Function.update_of_ne (show x ≠ base+3*k+2 by omega),
      Function.update_of_ne (show x ≠ base+3*k+1 by omega),
      Function.update_of_ne (show x ≠ base+3*k by omega)] using ih (by omega)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- The native word loop computes the precise memory image in linear local
vertex time. The loop counter bound is half the cube, independent of how many
packets other groups own. -/
theorem pass_run {n : ℕ} (i : Fin (n+1)) (bit : Bool) (s : Bank w) (m : Memory w)
    (scale : (s 44).val = 2^i.val) (digit : (s 45).val = bit.toNat)
    (count : (s 46).val = 2^n) (capacity : (s 47).val + 3*2^n ≤ 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    BoundedRun pub macros pass s m (15*2^n+5) fun z =>
      z.mem = image (s 47).val (s 24).val (s 43).val (2^i.val) bit.toNat (readings m) (2^n) ∧
      ∀ r : Reg, r.val < 50 → z.reg r = (s r).val := by
  let pre (k : ℕ) (z : NatState) := (∀ r : Reg, r.val < 50 → z.reg r = (s r).val) ∧
    z.reg 53 = k ∧ z.reg 54 = 1 ∧ z.reg 55 = 2 ∧ z.reg 56 = 3 ∧
    z.mem = image (s 47).val (s 24).val (s 43).val (2^i.val) bit.toNat (readings m) k
  have regs (k : ℕ) (z : NatState) (hz : pre k z) : z.reg 53 = k ∧ z.reg 46 = 2^n :=
    ⟨hz.2.1, (hz.1 46 (by decide)).trans count⟩
  have step (k : ℕ) (hk : k < 2^n) (u : Bank w) (mm : Memory w) (hp : pre k (.ofWords u mm)) :
      BoundedRun pub macros body u mm 14 (pre (k+1)) := by
    let st := NatState.ofWords u mm
    rcases hp with ⟨hr,r53,r54,r55,r56,mem⟩
    have r24 := hr 24 (by decide); have r43 := hr 43 (by decide); have r47 := hr 47 (by decide)
    have r44 := (hr 44 (by decide)).trans scale; have r45 := (hr 45 (by decide)).trans digit
    have hscale : 0 < 2^i.val := pow_pos (by decide) _
    have hindex := (VertexIndex.insert_lt i bit ⟨k,hk⟩).trans_le indices
    change 2^i.val*(2*(k/2^i.val)+bit.toNat)+k%2^i.val < 2^w at hindex
    have hmul : 2*(k/2^i.val)+bit.toNat ≤ 2^i.val*(2*(k/2^i.val)+bit.toNat) :=
      Nat.le_mul_of_pos_left _ hscale
    have safe : body.fixedSafe w (readings pub) st := by
      simp (config := {decide := true}) [body, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.evalNat, Code.safeReadOnly, addressOpFits, addressOp, st,
        r44,r45,r47,r53,r54,r55,r56, hscale]
      omega
    apply (body.runFixed pub macros u mm safe).mono (by decide)
    intro z he
    subst z
    refine ⟨fun r h => (body.fixedEval_protected _ st (by decide) r h).trans (hr r h), ?_⟩
    simp (config := {decide := true}) [body, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, r24,r43,r44,r45,r47,r53,r54,r55,r56, mem, image, insertBit]
  have hs : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    change 0 < 2^w ∧ 1 < 2^w ∧ 2 < 2^w ∧ 3 < 2^w
    omega
  have init := (setup.runFixed pub macros s m hs).mono (show setup.slots ≤ 4 by decide) (Q := pre 0) (by
    intro z hz
    subst z
    refine ⟨fun r hr => setup.fixedEval_protected _ _ (by decide) r hr, ?_⟩
    simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat, image, NatState.ofWords])
  exact (init.seq fun u mm hu => run_counted_loop pub macros 53 46 body (2^n) 14 pre regs step 0
    (Nat.zero_le _) u mm hu).mono (by simp; omega) fun _ hz => ⟨hz.2.2.2.2.2,hz.1⟩

/-- The triple ordinal is exactly the ordinal used by the selected local-table
reader for the owned vertex. -/
theorem image_vertex {n d blocks : ℕ} (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (j : Fin (2^n)) (base packet selector : ℕ) (before : ℕ → ℕ) :
    image base packet selector (2^i.val) (ownerBit i p.1.2 high).toNat before (2^n) (base+3*j.val+2) =
      (Tally.vertexOrder (n+1) (owned p i high j).val).val :=
  (image_at j.isLt base packet selector _ _ before).2.2.trans (number_owned p i high j).symm

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISARowAccumDecoder

/-! # Native radix decoding of the physical selector word

The selector numbering puts its copy number above all the directed-edge
digits. Starting with the whole encoded selector, one quotient and remainder
per slot recover the canonical edge ordinal while leaving the copy number
in the final quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical Tally

/-- The edge ordinal in the physical packet bank gives the direction as its low digit. -/
theorem edgeOrder_mod {a : ℕ} (e : Edge a) : (edgeOrder a e).val % a = e.2.val := by
  rw [edgeOrder_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e.2.isLt]

/-- Every low-order radix digit of the full canonical selector is its indicated edge. -/
theorem selectorOrder_digit {n h K : ℕ} (u : Selector n K h) (i : Fin h) :
    (selectorOrder n K h u).val / Fintype.card (Edge (n+1))^i.val % Fintype.card (Edge (n+1)) =
      (edgeOrder (n+1) (u.2 i)).val := by
  let E := Fintype.card (Edge (n+1))
  let f : Fin h → Fin E := fun k => edgeOrder (n+1) (u.2 k)
  have hE : 0 < E := Fintype.card_pos
  have digit : (finFunctionFinEquiv f).val / E^i.val % E = (f i).val :=
    congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply f) i)
  change ((finFunctionFinEquiv f).val + E^h*u.1.val) / E^i.val % E = (f i).val
  have exp : h = i.val+(1+(h-i.val-1)) := by have := i.isLt; omega
  have factor : E^h*u.1.val = E^i.val*(E*(E^(h-i.val-1)*u.1.val)) := by
    have he := congrArg (E ^ ·) exp
    rw [pow_add, pow_add, pow_one] at he
    rw [he]
    ac_rfl
  rw [factor,Nat.add_mul_div_left _ _ (pow_pos hE _),Nat.add_mul_mod_self_left,digit]

/-- Decoded digit array after the first `i` stores. -/
def digitImage (old : ℕ → ℕ) (dst radix code i a : ℕ) : ℕ :=
  if dst ≤ a ∧ a < dst+i then code / radix^(a-dst) % radix else old a

private theorem digitImage_succ (old : ℕ → ℕ) (dst radix code i : ℕ) :
    Function.update (digitImage old dst radix code i) (dst+i) (code / radix^i % radix) =
      digitImage old dst radix code (i+1) := by
  funext a
  by_cases eq : a = dst+i
  · subst a
    simp [digitImage]
  · rw [Function.update_of_ne eq]
    have same : (dst ≤ a ∧ a < dst+i) ↔ (dst ≤ a ∧ a < dst+(i+1)) := by omega
    simp only [digitImage,same]

/-- Fixed quotient, remainder and store sequence for the next edge ordinal. -/
def decodeStep : RoutingISA.Code := .block [
  .binary .mod 52 51 44, .binary .add 53 47 50, .store 53 52,
  .binary .div 51 51 44, .binary .add 50 50 55]

/-- Decode the word in register 43 in radix 44 into `r48` words at address `r47`. -/
def decodeLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1,.copy 51 43])
  (.whileLt 50 48 decodeStep)

private def decodeReady (dst radix count : ℕ) (z : NatState) : Prop :=
  z.reg 44 = radix ∧ z.reg 47 = dst ∧ z.reg 48 = count

private theorem decodeReady_keep {dst radix count : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : decodeReady dst radix count z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    decodeReady dst radix count (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected env z hc 44 (by decide)).trans hz.1,
    (c.fixedEval_protected env z hc 47 (by decide)).trans hz.2.1,
    (c.fixedEval_protected env z hc 48 (by decide)).trans hz.2.2⟩

/-- Execute the actual selector decoder. The complete selector word is preserved in
register 43 and the scratch array contains all of its indicated low-order edge ordinals. -/
theorem decodeLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (dst radix count code : ℕ)
    (rc : (r 43).val = code) (rd : (r 44).val = radix)
    (rb : (r 47).val = dst) (rh : (r 48).val = count)
    (pos : 0 < radix) (room : dst+count ≤ 2^w) :
    BoundedRun pub macros decodeLoop r m (6*count+4) (fun z =>
      z.mem = digitImage (readings m) dst radix code count ∧
      ∀ k : Reg, k.val < 50 → z.reg k = (r k).val) := by
  let image := digitImage (readings m) dst radix code
  let P i z := decodeReady dst radix count z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧
    z.reg 51 = code / radix^i ∧ z.mem = image i ∧ ∀ k : Reg, k.val < 50 → z.reg k = (r k).val
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt pos).trans_lt (rd ▸ (r 44).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 48 = count := ⟨hz.2.1,hz.1.2.2⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros decodeStep t mt 5 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : decodeReady dst radix count z := hp.1
    obtain ⟨d,b,_⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have q : z.reg 51 = code / radix^i := hp.2.2.2.1
    have mem : z.mem = image i := hp.2.2.2.2.1
    have rfit : dst+i < 2^w := by omega
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rh ▸ (r 48).isLt)
    have safe : decodeStep.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
        RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,addressOpFits,
        d,b,idx,one,pos,rfit,inc]
    apply (decodeStep.runFixed pub macros t mt safe).mono (by decide)
    rintro y rfl
    change P (i+1) (decodeStep.fixedEval (readings pub) z)
    refine ⟨decodeReady_keep hp.1 (by decide) _,?_,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,one]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,one]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,q,d,Nat.div_div_eq_div_mul,pow_succ]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,q,d,b,mem,image,digitImage_succ]
    · intro k hk
      exact (decodeStep.fixedEval_protected _ z (lo := 50) (by decide) k hk).trans (hp.2.2.2.2.2 k hk)
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1,.copy 51 43]
  have ready : decodeReady dst radix count (.ofWords r m) := ⟨rd,rb,rh⟩
  have run := (init.runFixed pub macros r m (by
    simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 48 decodeStep) (t := (count-0)*(5+1)+1) (Q := P count)
    (fun t mt eq => run_counted_loop pub macros 50 48 decodeStep count 5 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨decodeReady_keep ready (by decide) _,?_,?_,?_,?_,?_⟩
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat]
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat]
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat,
          NatState.ofWords,readings,rc]
      · funext a
        simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,NatState.ofWords,image,digitImage]
      · intro k hk
        exact init.fixedEval_protected _ _ (lo := 50) (by decide) k hk))
  exact run.mono (by change 3+(count-0)*(5+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataMaterialized

/-! # The original data prefix in the combined native transfer table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- The shared writer appends after every lowered delivery and updates only the
separate count word. Thus every scalar, including the absolute receiver address
and substituted source, survives with its initial data-row meaning. -/
theorem DataWriter.retained_record {g : Cube.SharedRows.Layout} {before : ℕ → ℕ}
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output) (count : g.dataCount = emit.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    {i : ℕ} (hi : i < emit.count) {r : Row}
    (raw : demandAt (readings m) (emit.input+i*7) = r)
    (fitted : ∀ x ∈ record emit (readings m) r, x < 2^w) (j : Fin 7) :
    before (emit.output+i*7+j.val) = (record emit (readings m) r)[j.val]'j.isLt := by
  rw [shared.outside]
  · have val := (publish_read emit pub m sep).2 i hi j
    change (publish emit pub m (emit.output+i*7+j.val)).val = _
    rw [val]
    unfold encoded
    simp only [List.getElem_map,raw]
    apply word_val
    exact fitted _ (List.getElem_mem j.isLt)
  · rw [frame]; have := j.isLt; rcases sep with lo | hi'; all_goals omega
  · left; unfold Cube.SharedRows.Layout.address; rw [output,count]; have := j.isLt; omega

/-- Feed the actual two consecutive writer outputs into the scheduler. A true cell-owner
table and the compacted placement records yield the exact columns used in the final
last-write proof. -/
theorem DataColumns.of_writers {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : l.records = emit.output) (count : g.dataCount = emit.count)
    (data : (d.directory pp lp).length = emit.count) (full : emit.count ≤ l.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧
      readings m (emit.owners+cell*2+1) = origin+cell*stride) :
    DataColumns (tableRange l after) d pp lp owner origin stride := by
  apply DataColumns.of_image image al d pp lp owner origin stride emit m (data.trans_le full) owners
  intro i j; rw [sched]
  exact DataWriter.retained_record emit pub m shared frame output count sep (data ▸ i.isLt) (raw i) (fitted i) j

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSequence

/-! # Composing finite-field returns of the real emitted program

The two field products on the right are read from the standalone program
counters. The product on the left is read from the assembled program counters
after each private instruction has been relocated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor
open scoped BigOperators

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]

/-- The self-linkage labels of one concrete finite table. -/
def label (c : Code) (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩

/-- Every opcode of a standalone source block occupies its actual emitted row. -/
theorem selfContains (c : Code) : Contains c.row (label c) 0 c.slots c := by
  intro i _ hi
  have hlt : i<c.slots := by omega
  simp [label,Code.row,min_eq_left hlt.le,hlt]
  rfl

/-- All genuine returns of a linked fragment retain the same resolved private IDs
and ordered events as execution starting at its own program counter zero. -/
theorem linked_trace {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {c s mem es t mt}
    (run : Runs pub mac c s mem es t mt) (main : Code) (lab : ℕ → Fin (main.slots+1)) {start finish}
    (H : Contains main.row lab start finish c) :
    trace main.program pub mac ⟨lab start,s⟩ es = trace c.program pub mac ⟨0,s⟩ es := by
  obtain ⟨xs,hx⟩ := spelling run
  have own := hx.linked c (label c) 0 c.slots (selfContains c)
  rw [show label c 0=0 by ext; simp [label]] at own
  exact (hx.linked main lab start finish H).trans own.symm

variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

/-- Field product over the actual standalone instruction fetches of a fragment. -/
noncomputable def weight (c : Code) (s : Bank w) (es : List (TeamRAM.Event w)) : F :=
  pathProduct c.program pub lib ret fuel ⟨0,s⟩ es

/-- The exact field weight of a fragment survives linkage into an enclosing machine. -/
theorem linked_weight {c s mem es t mt} (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es t mt)
    (main : Code) (lab : ℕ → Fin (main.slots+1)) {start finish} (H : Contains main.row lab start finish c) :
    pathProduct main.program pub lib ret fuel ⟨lab start,s⟩ es = weight pub lib ret fuel c s es := by
  rw [trace_value lib ret fuel (linkedPrefix run H),linked_trace run main lab H]
  exact (trace_value lib ret fuel (DiagonalResidueRAM.at_last run)).symm

/-- Genuine consecutive fragments multiply even when their private routines
have different field return functions, share the same words, or return zero. -/
theorem weight_seq {a b s mem es t mt fs z mz}
    (r : Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt)
    (q : Runs pub (TeamSiteEvents.macros lib fuel) b t mt fs z mz) :
    weight pub lib ret fuel (.seq a b) s (es++fs) =
      weight pub lib ret fuel a s es * weight pub lib ret fuel b t fs := by
  let c := Code.seq a b
  obtain ⟨left,right⟩ := seq_intervals (selfContains c)
  have atZero : label c 0=0 := by ext; simp [label]
  rw [weight,trace_value lib ret fuel (DiagonalResidueRAM.at_last (r.seq q)),← atZero,
    trace_append (linkedPrefix r left),linked_trace r c (label c) left,linked_trace q c (label c) right,
    List.map_append,List.prod_append]
  exact congrArg₂ (· * ·) (trace_value lib ret fuel (DiagonalResidueRAM.at_last r)).symm
    (trace_value lib ret fuel (DiagonalResidueRAM.at_last q)).symm

/-- Exact dependent field-valued sum over physical return histories of a sequence.
Each second-stage return is indexed in the true bank and memory left by the first. -/
theorem sum_seq (a b : Code) (s : Bank w) (mem : Memory w)
    [Fintype (Evaluator.Returns a pub (TeamSiteEvents.macros lib fuel) s mem)]
    [∀ x : Evaluator.Returns a pub (TeamSiteEvents.macros lib fuel) s mem,
      Fintype (Evaluator.Returns b pub (TeamSiteEvents.macros lib fuel) x.val.2.1 x.val.2.2)]
    [Fintype (Evaluator.Returns (.seq a b) pub (TeamSiteEvents.macros lib fuel) s mem)] :
    (∑ x : Evaluator.Returns (.seq a b) pub (TeamSiteEvents.macros lib fuel) s mem,
      weight pub lib ret fuel (.seq a b) s x.val.1) =
    ∑ x : Evaluator.Returns a pub (TeamSiteEvents.macros lib fuel) s mem,
      ∑ y : Evaluator.Returns b pub (TeamSiteEvents.macros lib fuel) x.val.2.1 x.val.2.2,
        weight pub lib ret fuel a s x.val.1 * weight pub lib ret fuel b x.val.2.1 y.val.1 := by
  classical
  rw [← (Evaluator.seqReturnEquiv a b pub (TeamSiteEvents.macros lib fuel) s mem).sum_comp,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => weight_seq pub lib ret fuel x.property y.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteExteriorBootstrap

/-! # Starting the public schedule before its payload widths have been computed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open Diagonal.Layout Routing

variable {R r link : ℕ}

/-- Physical exterior containing the supplied bits on the prefix of each block and zeros on the suffix. -/
def bootstrap (bits : List Bool) (x : Exterior R r link) : Bool :=
  bits[(finProdFinEquiv x.2).val]?.getD false

/-- The preliminary layout fits from the header bound alone. Its messages have no routed bits. -/
def headerOnly (bits : List Bool) (three : 2 < R+1) (room : bits.length ≤ r*link) : WireLayout (R+1) r link :=
  ⟨three,fun _ _ => 0,bits.length,fun b => by
    have empty (u v : Fin (R+1)) : legLoad three (fun _ _ => 0) u v = 0 := by
      unfold legLoad
      apply Finset.sum_eq_zero
      intro z _
      by_cases h : u=z <;> simp [demand,pairLoad,pairBits,h]
    simpa only [empty,Nat.add_zero] using room⟩

/-- Encoding an empty payload in any later computed layout recovers exactly the initial physical bits. -/
theorem exterior_zero (L : WireLayout (R+1) r link) (bits : List Bool) (len : bits.length=L.header) :
    exterior L bits len (fun _ _ _ => false) = bootstrap bits := by
  funext ⟨block,addr⟩
  obtain ⟨slot,rfl⟩ := (L.coordinates block).surjective addr
  change L.regionValues _ block ((L.coordinates block).symm (L.coordinates block slot)) =
    bits[(finProdFinEquiv (L.coordinates block slot)).val]?.getD false
  rw [Equiv.symm_apply_apply]
  have ordinal : finProdFinEquiv (L.coordinates block slot) = L.position block slot :=
    finProdFinEquiv.apply_symm_apply _
  simp only [ordinal]
  rcases slot with j | p | p | j
  · simp only [L.position_header]
    rw [List.getElem?_eq_getElem (by have := j.isLt; omega)]
    rfl
  · simp only [L.position_low]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · simp only [L.position_high]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · simp only [L.position_padding]
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- The bootstrap and the intended exterior present the same bit list to the native header copy. -/
theorem observed_exterior (L : WireLayout (R+1) r link) (bits : List Bool) (len : bits.length=L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (block : Block (R+1)) :
    observed L (exterior L bits len payload) block = bits := by
  unfold observed
  rw [exterior_header]
  have list {H : ℕ} (h : bits.length=H) : List.ofFn (headerBits bits h)=bits := by
    subst H
    exact List.ofFn_getElem
  exact list len

/-- This startup uses only the shared header length and physical block capacity. -/
theorem bootstrap_observed (bits : List Bool) (three : 2 < R+1) (room : bits.length ≤ r*link) (block : Block (R+1)) :
    observed (headerOnly bits three room) (bootstrap bits) block = bits := by
  rw [← exterior_zero (headerOnly bits three room) bits rfl]
  exact observed_exterior _ _ _ _ _

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end
