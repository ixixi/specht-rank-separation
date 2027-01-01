module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0307
public import OAI.Computability.BorderVNP.PlaneProof.S0397
public import OAI.Computability.BorderVNP.PlaneProof.S0286
public import OAI.Computability.BorderVNP.PlaneProof.S0177

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeTriple

/-! # The selected cube lookup triple produced by the actual strict-side emitter

Dense packet-trial rank and local half-cube rank are the two physical loop
indices. The selector ordinal comes from the packet's freshly scattered bits.
The vertex ordinal includes the orientation bit of the grouping coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Physical.VertexIndex
open BorderVNP.Cube.Tally BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open VPVNP.BurstRAM VPVNP.MotifBase RoutingISA RoutingISA.OwnedStages RoutingISA.OwnedVertex
open DiagonalTallyPacketEmit (Visit)
open scoped Classical

variable {n d blocks b h K s w : ℕ}

/-- A lookup visit with the packet's absolute bank address, genuine selected
term, vertex, attached demand words and incident supply words. -/
def visit (base stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (demand : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (pv : Packet n d blocks × Vertex (n+1)) : Visit n b h K s :=
  ⟨bankAt base stride pv.1,select pv.1,pv.2,demand pv.1,supply pv.1⟩

/-- Every three-word record in a chronological list of concrete visits. -/
def Stored (mem : ℕ → ℕ) (base : ℕ) (xs : List (Visit n b h K s)) : Prop :=
  ∀ i : Fin xs.length, (xs[i.val]).tripleAt mem (base+3*i.val)

/-- Protecting the addressed triple interval suffices for preserving every visit. -/
theorem Stored.preserve {x y : ℕ → ℕ} {base : ℕ} {xs : List (Visit n b h K s)} (records : Stored x base xs)
    (keep : ∀ a, base ≤ a → a < base+3*xs.length → y a=x a) : Stored y base xs := by
  intro i
  have idx := i.isLt
  obtain ⟨bank,sel,ver⟩ := records i
  exact ⟨(keep _ (by omega) (by omega)).trans bank,(keep _ (by omega) (by omega)).trans sel,
    (keep _ (by omega) (by omega)).trans ver⟩

/-- Adjacent directories concatenate in their native order. -/
theorem Stored.append {mem : ℕ → ℕ} {base : ℕ} {xs ys : List (Visit n b h K s)}
    (first : Stored mem base xs) (second : Stored mem (base+3*xs.length) ys) : Stored mem base (xs++ys) := by
  intro i
  by_cases left : i.val < xs.length
  · rw [List.getElem_append_left left]
    exact first ⟨_,left⟩
  · have bound : i.val < xs.length+ys.length := by simpa only [List.length_append] using i.isLt
    let j : Fin ys.length := ⟨i.val-xs.length,by omega⟩
    rw [List.getElem_append_right (by omega)]
    have addr : base+3*i.val=base+3*xs.length+3*j.val := by dsimp [j]; omega
    rw [addr]
    exact second j

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
variable {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

local notation "reading" => visit D.base D.stride D.select D.demand D.supply

/-- The three words of the actual emitted record at a given dense rank match
all three fields requested by the vertex-table lookup. -/
theorem side_rank (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt)
    (i : Fin (CubeVisits.packets n d blocks*2^n)) :
    (reading (CubeVisits.atRank D.axis D.pair D.high blocks i)).tripleAt (readings mt) (A.out+3*i.val) := by
  obtain ⟨⟨pidx,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  let trial := (densePacketEquiv D.axis D.pair).symm pidx
  let p := (packetRowEquiv D.axis D.pair trial).val
  let bank := bankAt D.base D.stride p
  let v := (owned p D.axis D.high j).val
  have positive : 1 < 2^w := by have := ready.singleFit.frameFit; omega
  have sel := (scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons p
    (packetRowEquiv D.axis D.pair trial).property).rank
  have index : selectedPrefix (blocks := blocks) D.axis D.pair trial.val.val = pidx.val :=
    (densePacketEquiv_val D.axis D.pair trial).symm.trans (congrArg Fin.val ((densePacketEquiv D.axis D.pair).apply_symm_apply pidx))
  have rank : (finProdFinEquiv (pidx,j)).val = pidx.val*2^n+j.val := by
    change j.val+2^n*pidx.val = _; ring
  have actual := rowImage_at D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out
    (readings (scattered D A m)) trial.val trial.property j
  dsimp only at actual
  simp only [CubeVisits.atRank,Equiv.symm_apply_apply]
  change (reading (p,v)).tripleAt (readings mt) (A.out+3*(finProdFinEquiv (pidx,j)).val)
  rw [rank,result.image]
  rw [index] at actual
  exact ⟨actual.1,actual.2.1.trans sel,actual.2.2⟩

/-- The full half-cube directory written by one genuine strict-side native
return, including all real selectors, and including a possible empty packet row. -/
theorem side_stored (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map reading) := by
  intro i
  have hi : i.val < CubeVisits.packets n d blocks*2^n := by
    simpa only [List.length_map,CubeVisits.row,List.length_ofFn] using i.isLt
  simpa only [List.getElem_map,CubeVisits.row,List.getElem_ofFn] using side_rank D A ready result ⟨i.val,hi⟩

/-- The subsequent authentic declaration check preserves the directory. It
touches only its subtotal and temporary descriptor before the emitted records. -/
theorem strict_stored {actual : ℕ} (ready : SideReady D A pub src r m)
    (ret : StrictReturn D A src actual r m t mt)
    (subtotal : actual+(n+1) ≤ A.out) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ A.out) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map reading) := by
  obtain ⟨u,mu,side,verified⟩ := ret.stages
  exact (side_stored D A ready side).preserve fun a lo _ =>
    verified.outside a ⟨.inr (subtotal.trans lo),.inr (scratch.trans lo)⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedPreparedView

/-! # Deriving a native side's inputs from the actual outer row preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally DiagonalResidueRAM
open Padding.Banks

variable {w n d blocks b h K s : ℕ}

/-- Linear index of the directed view, with the owner's local group first. -/
def key (v : Fin d × Fin d) : ℕ := (finProdFinEquiv v).val

/-- The side of a strict row selected by the outer native cursor. -/
def oriented (p : Symbols d) (high : Bool) : Fin d × Fin d :=
  if high then p.val.swap else p.val

/-- Division and remainder recover both actual endpoint symbols of the native key. -/
theorem key_digits (v : Fin d × Fin d) : key v/d = v.1.val ∧ key v%d = v.2.val :=
  ⟨congrArg (fun p : Fin d × Fin d => p.1.val) (finProdFinEquiv.symm_apply_apply v),
    congrArg (fun p : Fin d × Fin d => p.2.val) (finProdFinEquiv.symm_apply_apply v)⟩

/-- Initial scalar frame image after the header, power table and declared coordinate
have been installed. The delivered row streams enter separately from the returned receiver. -/
structure Seed (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout) (power : ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- Actual primary frame base. -/
  frame : readings pub 0 = l.frame
  /-- Number of public symbols. -/
  alphabet : l.d = d
  /-- Decoded grouping coordinate. -/
  axis : l.axis = A.axis.val
  /-- Exact installed selector prefix for a strict pair. -/
  selectorCount : l.selectors = 2*blocks*(d.choose 2)^n*VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  /-- True primary, secondary and power-table inputs. -/
  loaded : (rowLayout A l power).Loaded n (readings pub) (readings m)
  /-- The number of product-label codes in the real frame. -/
  labels : readings m (l.frame+56) = d^(n+1)
  /-- Absolute singleton bank pointer in the real frame. -/
  singles : readings m (l.frame+88) = A.singleBase

variable {A : Data n d blocks b h K s} {l : TeamRowPrepare.Layout} {power vertexBase stop : ℕ}
variable {pub : Arg → Word w} {original m : Memory w}

private theorem pointer {v : Word w} {k : ℕ} (eqn : v.val = k) : v = word w k :=
  Fin.ext (eqn.trans (word_val _ _ (eqn ▸ v.isLt)).symm)

/-- Transfer every loaded scalar and power across previous physical row updates. -/
theorem Seed.transfer (seed : Seed A l power pub original) (same : ∀ j ∈ source l power n, m j = original j) :
    Seed A l power pub m := by
  have fr : (pub 0).val = l.frame := seed.frame
  have hprotected : Protected (rowLayout A l power) n (pub 0).val (source l power n) := fr ▸ frame_protected
  exact ⟨seed.frame,seed.alphabet,seed.axis,seed.selectorCount,hprotected.loaded seed.loaded same,
    (congrArg Fin.val (same _ (primary (by decide)))).trans seed.labels,
    (congrArg Fin.val (same _ (primary (by decide)))).trans seed.singles⟩

/-- The native quotient, remainder, sorted symbols and owner bit are exactly the
strict row's expected calling convention, on both incident views. -/
theorem strict_entry (seed : Seed A l power pub original) (p : Symbols d) (high : Bool) (r : Bank w)
    (prepared : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m)) :
    Entry A.axis p.val.1 p.val.2 r ∧ readings r 3 = (if high then p.val.2 else p.val.1).val := by
  have left : key (oriented p high)/l.d = (oriented p high).1.val := by rw [seed.alphabet]; exact (key_digits _).1
  have right : key (oriented p high)%l.d = (oriented p high).2.val := by rw [seed.alphabet]; exact (key_digits _).2
  have lt : p.val.1.val < p.val.2.val := p.property
  refine ⟨⟨prepared.zero,prepared.one,prepared.axis.trans seed.axis,?_,?_⟩,?_⟩
  · apply prepared.smaller.trans
    rw [left,right]
    cases high <;> simp [oriented,Nat.min_eq_left lt.le,Nat.min_eq_right lt.le]
  · apply prepared.larger.trans
    rw [left,right]
    cases high <;> simp [oriented,Nat.max_eq_right lt.le,Nat.max_eq_left lt.le]
  · apply prepared.localGroup.trans
    rw [left]
    cases high <;> rfl

/-- For this actual directed view the crossing cursor follows its true selector prefix. -/
theorem strict_crossing (seed : Seed A l power pub original) (p : Symbols d) (high : Bool) :
    let q := key (oriented p high)
    l.crossing q = l.view q+(commonSelectors A.select A.axis p).length := by
  intro q
  have left : key (oriented p high)/l.d = (oriented p high).1.val := by rw [seed.alphabet]; exact (key_digits _).1
  have right : key (oriented p high)%l.d = (oriented p high).2.val := by rw [seed.alphabet]; exact (key_digits _).2
  have lt : p.val.1.val < p.val.2.val := p.property
  have ne : q/l.d ≠ q%l.d := by
    change key (oriented p high)/l.d ≠ key (oriented p high)%l.d
    rw [left,right]
    cases high <;> simpa [oriented] using (by first | exact lt.ne | exact lt.ne')
  rw [TeamRowPrepare.Layout.crossing,ite_eq_right ne,commonSelectors_length,strict_rowSelectorBits,seed.selectorCount]

/-- The true routed words from either directed endpoint and the actual outer
prepare return suffice for the full native strict-side execution. -/
theorem strict_ready (seed : Seed A l power pub original) (space : Allocation A l power vertexBase stop w)
    (p : Symbols d) (high : Bool) (r : Bank w) (out : ℕ) (output : readings r 7 = out)
    (before : vertexBase ≤ out) (room : out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ stop)
    (same : ∀ j ∈ source l power n, m j = original j)
    (prepared : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m))
    (sels : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original
      (l.view (key (oriented p high))) (commonSelectors A.select A.axis p))
    (crosses : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original
      (l.view (key (oriented p high))+(commonSelectors A.select A.axis p).length)
      (commonCrossings b A.axis p A.select A.supply (fun z => A.value z.1.val z.2))) :
    let q := key (oriented p high)
    SideReady (A.packet p high (l.view q) (l.crossing q)) (A.side power l.header out)
      pub (source l power n) r m := by
  intro q
  have current := seed.transfer same
  have lim := before.trans ((Nat.le_add_right _ _).trans room)
  obtain ⟨entry,group⟩ := strict_entry seed p high r prepared
  have hframe : (pub 0).val = l.frame := seed.frame
  refine ⟨entry,group,pointer prepared.selectorCursor,pointer prepared.crossingCursor,output,rfl,current.loaded,
    hframe ▸ space.packets,hframe ▸ space.singles,hframe ▸ frame_protected,hframe ▸ primary (by decide),hframe ▸ primary (by decide),
    hframe ▸ current.labels,hframe ▸ current.singles,(resident_views sels).congr same,?_,
    fun u _ j hj => space.packetDest lim u hj,fun u v j hj => space.singleDest lim u v hj,
    space.orderPackets,space.orderSingles.trans before,room.trans_lt space.endFit⟩
  change Resident (source l power n) m (l.crossing q) _
  rw [strict_crossing seed p high]
  exact (resident_views crosses).congr same

/-- All protected words remain usable after this strict side, whether they
precede the physical packet bank or follow the global directory. -/
theorem strict_source (space : Allocation A l power vertexBase stop w) (p : Symbols d) (high : Bool)
    {r t : Bank w} {mt : Memory w} (sel cross out : ℕ) (before : vertexBase ≤ out)
    (room : out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ stop)
    (post : SideResult (A.packet p high sel cross) (A.side power l.header out) (source l power n) r m t mt) :
    ∀ j ∈ source l power n, mt j = m j := by
  intro j hj
  rcases space.outside hj with low | high
  · have hpack := (Nat.le_add_right ..).trans space.orderPackets
    have hsing := (Nat.le_add_right ..).trans space.orderSingles
    exact post.source j hj (low.trans_le (hpack.trans (hsing.trans before)))
  · exact post.above j hj (room.trans high)

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterArenaWordBounds

/-! # Word bounds for the row scan from the two allocated data bank sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open RoutingISA RoutingISA.OwnedStages Physical.Owned Tally

/-- Fitting the ends of the allocated packet and singleton banks also fits
the intermediate public key, digit and trial counters. The independent finite
cube selector/vertex alphabet and the power directory are bounded separately. -/
theorem bankRooms (row : OwnedRowSetup.Layout) (w n b h K s frame singleBase endAddr : ℕ)
    (alphabet : 0 < row.d) (bits : 0 < row.blocks*row.bc) (width : 0 < bankWidth n b h K s)
    (frameEnd : frame+112 ≤ row.bank) (headEnd : row.header+13 ≤ row.bank)
    (powerEnd : row.power+n+1 ≤ endAddr)
    (packetEnd : row.bank+(row.d*row.d)^(n+1)*2*row.blocks*bankWidth n b h K s ≤ singleBase)
    (singleEnd : singleBase+row.d^(n+1)*row.d^(n+1)*(row.blocks*row.bc) ≤ endAddr)
    (endFit : endAddr < 2^w) (finiteCube : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) :
    PacketRoom row w n b h K s frame ∧ SingleRoom w n row.d (row.blocks*row.bc) frame singleBase := by
  let Z := row.d^(n+1)
  have Zpos : 0 < Z := pow_pos alphabet _
  have blockPos : 0 < row.blocks := Nat.pos_of_mul_pos_right bits
  have grow : row.d^n ≤ Z := by
    dsimp only [Z]; rw [pow_succ]; exact Nat.le_mul_of_pos_right _ alphabet
  have digit : row.d ≤ Z := by
    dsimp only [Z]; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos alphabet _)
  have key : Z*Z ≤ Z*Z*(row.blocks*row.bc) := Nat.le_mul_of_pos_right _ bits
  have len : row.blocks*row.bc ≤ Z*Z*(row.blocks*row.bc) := Nat.le_mul_of_pos_left _ (Nat.mul_pos Zpos Zpos)
  have keyFit : Z*Z < 2^w := key.trans_lt ((Nat.le_add_left _ singleBase).trans_lt (singleEnd.trans_lt endFit))
  have squares : row.d*row.d < 2^w := (Nat.mul_le_mul digit digit).trans_lt keyFit
  have endpoints : row.d^n*row.d^n < 2^w := (Nat.mul_le_mul grow grow).trans_lt keyFit
  have squarePos : 0 < row.d*row.d := Nat.mul_pos alphabet alphabet
  have packetCount : (row.d*row.d)^n*2*row.blocks ≤ (row.d*row.d)^(n+1)*2*row.blocks :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ squarePos))
  have cap := (Nat.le_add_left _ row.bank).trans packetEnd
  have trialBound := (packetCount.trans (Nat.le_mul_of_pos_right _ width)).trans cap
  have widthBound := (Nat.le_mul_of_pos_left (bankWidth n b h K s)
    (Nat.mul_pos (Nat.mul_pos (pow_pos squarePos _) (by decide)) blockPos)).trans cap
  have singleFit := singleEnd.trans_lt endFit
  have baseFit : singleBase < 2^w := (Nat.le_add_right _ _).trans_lt singleFit
  have bankFit : row.bank < 2^w := ((Nat.le_add_right _ _).trans packetEnd).trans_lt baseFit
  refine ⟨⟨⟨by omega,by omega,by omega,squares,endpoints,?_⟩,trialBound.trans_lt baseFit,finiteCube,
    widthBound.trans_lt baseFit,width,packetEnd.trans baseFit.le⟩,⟨by omega,keyFit.le,singleFit⟩⟩
  exact len.trans_lt ((Nat.le_add_left _ singleBase).trans_lt singleFit)

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamDeclarationReturn

/-! # Recovering the unique declaration from the distributed native verifiers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA Cube.Physical Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM TeamRowPrepare

variable {Team : Type*} {w n d blocks b h K s : ℕ}

/-- Actual ordered-visit histories, their propagated memory state, and the owner cell read
by the dispatch instruction. These data are independent of the selector tuple. -/
structure DispatchScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (n b h K s : ℕ) where
  /-- The actual row dispatcher layout on each team. -/
  scanLayout : Team → Layout
  /-- All teams scan the same alphabet. -/
  dimension : ∀ team, (scanLayout team).d = d
  /-- Memory invariant at a real ordered-pair cursor. -/
  resident : Team → ℕ → Word w → Memory w → Prop
  /-- Native row-by-row history obtained from each team return. -/
  history : ∀ team, ∃ r m rows es t mt, resident team 0 (r 7) m ∧
    ReturnedRows (pub team) (mac team) (scanLayout team) (strictRole n b h K s) (diagonalRole n b h K s)
      0 r m rows es t mt
  /-- The memory invariant survives every reached native visit, including skipped rows. -/
  advance : ∀ team {q r m es t mt}, q < (scanLayout team).d*(scanLayout team).d → resident team q (r 7) m →
    ReadyRow (scanLayout team) (readings m) q (.ofWords r m) →
    Visit (pub team) (mac team) (scanLayout team) (strictRole n b h K s) (diagonalRole n b h K s) q r m es t mt →
    resident team (q+1) (t 7) mt
  /-- On the team assigned the first symbol, the actual owner probe identifies that team. -/
  owns : ∀ (x y : Fin d) {v : Word w} (m : Memory w), resident (owner x) (finProdFinEquiv (x,y)).val v m →
    readings m ((scanLayout (owner x)).ownerBase+x.val) = (scanLayout (owner x)).teamID

/-- The reached check states for a shared selector tuple in real team traversals. The
supplied facts concern only the addressed frame, table and selector words. -/
structure CheckedScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (decl : LengthDeclaration n d)
    (select : Packet n d blocks → Selector n K h) (b s : ℕ) extends DispatchScans owner pub mac n b h K s where
  /-- Addressed checker entry and stored selector words produced by an actual strict scatter.
  Only the lower owner's canonical orientation is used to recover a strict row. -/
  strict : ∀ (p : Symbols d) {r m gs u mu},
    resident (owner p.val.1) (finProdFinEquiv p.val).val (r 7) m →
    ReadyRow (scanLayout (owner p.val.1)) (readings m) (finProdFinEquiv p.val).val (.ofWords r m) →
    Runs (pub (owner p.val.1)) (mac (owner p.val.1)) (OwnedStages.strictSide n b h K s) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner p.val.1)) decl p.val.1 p.val.2 u mu ∧
      ∀ z : {z : Packet n d blocks // z.1.1 decl.1 = p}, SelectorRead.Stored (readings mu)
        (v.bank+packetIndex z.val*bankWidth n b h K s) (select z.val)
  /-- Addressed checker entry produced by an actual repeated-symbol scatter. -/
  diagonal : ∀ (x : Fin d) {r m gs u mu}, resident (owner x) (finProdFinEquiv (x,x)).val (r 7) m →
    ReadyRow (scanLayout (owner x)) (readings m) (finProdFinEquiv (x,x)).val (.ofWords r m) →
    Runs (pub (owner x)) (mac (owner x)) (OwnedStages.diagonalSide n) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner x)) decl x x u mu

variable {owner : Fin d → Team} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
    {decl : LengthDeclaration n d} {select : Packet n d blocks → Selector n K h}

/-- At the row's canonical owner, the diagonal and strict return paths both force the
advertised vector. This holds even when the strict pair has the same owner at both ends. -/
theorem CheckedScans.row_counts (runs : CheckedScans owner pub mac decl select b s)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ row j, decl.2 row j = subtotals itemRow (crossCount b s select) decl.1 row j := by
  have canonical (x y : Fin d) (order : x ≤ y) : ∀ j, decl.2 (Sym2.mk x y) j =
      subtotals itemRow (crossCount b s select) decl.1 (Sym2.mk x y) j := by
    let q := finProdFinEquiv (x,y)
    let team := owner x
    have shape := runs.dimension team
    obtain ⟨r,m,_,_,_,_,init,path⟩ := runs.history team
    obtain ⟨a,ma,ys,u,mu,resident,ready,visit⟩ := path.visit_at (runs.resident team) init
      (fun range hm ready visit => runs.advance team range hm ready visit) q.val (Nat.zero_le _) (by rw [shape]; exact q.isLt)
    have de : q.val / (runs.scanLayout team).d = x.val := by
      rw [shape]; exact congrArg (fun z : Fin d × Fin d => z.1.val) (finProdFinEquiv.symm_apply_apply (x,y))
    have re : q.val % (runs.scanLayout team).d = y.val := by
      rw [shape]; exact congrArg (fun z : Fin d × Fin d => z.2.val) (finProdFinEquiv.symm_apply_apply (x,y))
    have owns : readings ma ((runs.scanLayout team).ownerBase+q.val/(runs.scanLayout team).d) = (runs.scanLayout team).teamID :=
      de ▸ runs.owns x y ma resident
    cases visit with
    | skip miss => exact (miss owns).elim
    | offDiagonal _ different run =>
      have hxy : x < y := lt_of_le_of_ne order (fun eqn => different (de.trans ((congrArg Fin.val eqn).trans re.symm)))
      let pair : Symbols d := ⟨(x,y),hxy⟩
      exact strictRole_counts decl select pair run (fun scatter => runs.strict pair resident ready scatter) labels packets cap
    | onDiagonal _ same run =>
      have eqn : x = y := Fin.ext (de.symm.trans (same.trans re))
      subst y
      exact diagonalRole_counts decl select x run (fun scatter => runs.diagonal x resident ready scatter) labels cap
  intro row
  induction row using Sym2.inductionOn with
  | _ x y =>
    rcases le_total x y with hxy | hyx
    · exact canonical x y hxy
    · rw [Sym2.eq_swap (a := x) (b := y)]; exact canonical y x hyx

/-- All team checks and an actual public-minimum return force both the physical declaration
and every supplied total cell. The public scanner may be any team with the parsed table. -/
theorem CheckedScans.passes (runs : CheckedScans owner pub mac decl select b s)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w)
    {p : Arg → Word w} {mc : TeamOpcode.Macros w 8} {r : Bank w} {m : Memory w} {es t mt}
    (minRun : Runs p mc CubeLengths.publicMinimum r m es t mt) (fit : CubeLengths.Fits w (readings p) (readings m))
    (shape : (CubeLengths.layout (readings p) (readings m)).entries = d*d*(n+1))
    (dim : (CubeLengths.layout (readings p) (readings m)).coordinates = n+1)
    (index : (CubeLengths.layout (readings p) (readings m)).chosen = decl.1.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings p) (readings m)).claimed decl.2) :
    passesLengths b s select decl ∧ ∀ j : Fin (n+1),
      readings m ((CubeLengths.layout (readings p) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨least,totals⟩ := publicMinimum_return decl minRun fit shape dim index table
  exact ⟨(rows_and_minimum_iff owner b s select decl).mp ⟨fun _ _ _ => runs.row_counts labels packets cap _,least⟩,totals⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
