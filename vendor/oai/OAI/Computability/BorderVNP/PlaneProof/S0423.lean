module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0409
public import OAI.Computability.BorderVNP.PlaneProof.S0414
public import OAI.Computability.BorderVNP.PlaneProof.S0416B
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0417
public import OAI.Computability.BorderVNP.PlaneProof.S0356
public import OAI.Computability.BorderVNP.PlaneProof.S0412
public import OAI.Computability.BorderVNP.PlaneProof.S0370

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTieCost

/-! # Sparse cost of the final physical binding tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open FrozenTape
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0414 (view_cubic prefix_size)

variable {s m np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

private theorem sitePrefixes_size :
    (sitePrefixes F).size ≤ lookupCost s (m+m+np) d w := by
  let payload := fun (v : Fin s) (j : Fin w) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (.inr (.inr (.inl (.inr (.inl v),j)))) : Expr (Front σ s m np C w))
  let request := fun (u : End m np) (j : Fin d) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (.inl (F.ptr u j)) : Expr (Front σ s m np C w))
  have h := queries_size (layout (Fin s) (End m np)) (fun i => fixed (σ := Front σ s m np C w) (F.sites i))
    payload request 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [sitePrefixes,PackedLookup.lookup,lookupCost,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one,
    payload,request] using h

private theorem keyBudget (rows : 1+CellAddressCircuit.count s m np C+CellAddressCircuit.count s m np s ≤ R)
    (index : Nat.clog 2 R ≤ W) {u v : ℕ} (hu : u ≤ W) (hv : v ≤ W) :
    lookupCost s (m+m+np) u v ≤ 1000*R*(W+1)^3 := by
  have h : s+(m+m+np)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  apply (lookupCost_cubic _ _ _ _ W ((Nat.clog_mono_right 2 (by omega : s+(m+m+np) ≤ R)).trans index) hu hv).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 h)

/-- Both allocation scans, the two batched site reads and all physical endpoint selectors
fit a cubic word bound per sparse row. No individual cable lanes are enumerated. -/
theorem inputs_cubic (work : Fin s → Fin w → σ) (occupied : Fin m → σ) (ports : Fin np → Bool)
    (rows : 1+CellAddressCircuit.count s m np C+CellAddressCircuit.count s m np s ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (inputs F work occupied ports).size ≤ 9000*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have ha := view_cubic F (by omega : 1+CellAddressCircuit.count s m np s ≤ R) ⟨hd,hw,hl⟩
  have hb := LayerRows.cellView_cubic F (by omega : 1+CellAddressCircuit.count s m np C ≤ R) ⟨hd,hk,hw,hl⟩
  have hc := (prefix_size F work).trans (keyBudget rows hl hd hw)
  have he := (sitePrefixes_size F).trans (keyBudget rows hl hd hw)
  have n : 2*m+np ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have per : (1+d+6*w)*(30*d+8) ≤ 500*(W+1)^3 := by
    calc _ ≤ (1+W+6*W)*(30*W+8) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have cost := Nat.mul_le_mul n per
  rw [show R*(500*(W+1)^3) = 500*(R*(W+1)^3) by ring] at cost
  have h := inputs_size F work occupied ports
  rw [Nat.mul_assoc (2*m+np)] at h
  simp only [Nat.mul_assoc 3200 R,Nat.mul_assoc 1000 R,Nat.mul_assoc 9000 R] at *
  omega

variable {shape : Shape} (F' : Fields shape.sites shape.edges np C d k w σ)
variable (occupied : Fin shape.edges → σ) (ports : Fin np → Bool)
local notation3 "S" => shape.sites
local notation3 "M" => shape.edges

/-- The full terminal encoder and optional translation to ordinal site keys fit the same
sparse rectangle times a cubic polynomial in word width and sorting depth. -/
theorem terminal_budget_cubic
    (rows : 1+CellAddressCircuit.count S M np C+CellAddressCircuit.count S M np S ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (Views.frame F').size + 1 + S*3*(100*(w+1)^2) +
      ((inputs (retained F') recoveredPins (Sum.inl ∘ occupied) ports).size + 1 + (2*M+np)*(4500*(w+1)^2)) +
      lookupCost S (Fintype.card (Row M np)) d d ≤ 18500*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have source := inputs_cubic (retained F') recoveredPins (Sum.inl ∘ occupied) ports rows ⟨hd,hk,hw,hl⟩
  have view := view_cubic F' (by omega : 1+CellAddressCircuit.count S M np S ≤ R) ⟨hd,hw,hl⟩
  have lookup := keyBudget rows hl hd hd
  have card : Fintype.card (Row M np) = M+M+np := by
    simp only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  rw [card]
  have site : S ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have edge : 2*M+np ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have scale : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
  have recovery := Nat.mul_le_mul site scale
  have ties := Nat.mul_le_mul edge scale
  have one : 0 < R*(W+1)^3 := Nat.mul_pos (by omega) (by positivity)
  simp only [Nat.mul_assoc 9000 R,Nat.mul_assoc 3200 R,Nat.mul_assoc 1000 R,Nat.mul_assoc 18500 R] at *
  rw [show S*3*(100*(w+1)^2) = 300*(S*(w+1)^2) by ring,
    show (2*M+np)*(4500*(w+1)^2) = 4500*((2*M+np)*(w+1)^2) by ring]
  omega

/-- Gate count of the actual source-key terminal tape. -/
theorem terminalTape_cubic
    (rows : 1+CellAddressCircuit.count S M np C+CellAddressCircuit.count S M np S ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (terminalTape F' occupied ports).size ≤ 18500*R*(W+1)^3 :=
  (terminalTape_size F' occupied ports).trans ((Nat.le_add_right _ _).trans (terminal_budget_cubic F' occupied ports rows widths))

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportChoiceCover

/-! # Exhausting every native path of the sparse cell report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Every terminating native path has exactly the prescribed shape of choices, writes
the count and use bits from that very tape, and pays the sparse stage clock. The
arithmetic input condition is evaluated for each possible report tape. -/
theorem prepareCellReports_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (description : ℕ) (fp : (pub 0).val=l.frame) (zero : q.prior=0)
    (seed : l.seed q cs.length (readings m)) (frame : l.frame+95<2^w) (ctl : l.control+27<2^w)
    (headerRoom : l.headers+6*cs.length<2^w) (raw : l.fieldWidth+l.bodyCap<2^w)
    (input : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 cs) q l.headers (readings m))
    {es t mt} (run : Runs pub mac prepareCellReports s m es t mt) :
    ∃ a : ℕ → Bool, let rows := tapeCells a 0 cs
      TraceOK es (reportBits rows) es.length ∧
      traceCost es ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings mt=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length := by
  let n := (reportBits cs).length
  let stream := es.flatMap TeamRAM.Event.choices++List.replicate n false
  let a : ℕ → Bool := fun i => stream[i]?.getD false
  have long : n ≤ stream.length := by simp [stream]
  have exactBits : reportBits (tapeCells a 0 cs)=stream.take n := by
    rw [tapeCells_bits]
    apply List.ext_getElem
    · simp [reportSlice,n,long]
    · intro i hi hj
      have fit : i<stream.length := by simp [reportSlice] at hi; omega
      simp [reportSlice,a,fit]
  obtain ⟨fs,u,mu,r,tr,cost,mem⟩ := prepareCellReports_runs pub mac s m l (tapeCells a 0 cs) q description
    fp zero (by simpa using seed) frame ctl (by simpa using headerRoom) raw (input a)
  have same : es.flatMap TeamRAM.Event.choices++List.replicate n false=fs.flatMap TeamRAM.Event.choices++stream.drop n := by
    rw [tr.2.1,exactBits,List.take_append_drop]
  obtain ⟨rfl,_,rfl⟩ := unique_returns (c := prepareCellReports) (by decide) run r same
  exact ⟨a,tr,cost,mem⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle

/-! # Recovering all private bundle inputs through the native chronological writes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports RoutingISA

/-- Addresses containing original scanner input words survive the listed stores. -/
def ReportReadsClear (live : ℕ → Prop) (ss : List ReportWrite) :=
  ∀ a, live a → ∀ t ∈ ss, a < t.address ∨ t.address+t.data.length ≤ a

theorem ReportReadsClear.sublist {live : ℕ → Prop} {ss ts : List ReportWrite}
    (h : ReportReadsClear live ts) (incl : ss ⊆ ts) : ReportReadsClear live ss :=
  fun a ha t ht => h a ha t (incl ht)

theorem ReportReadsClear.read {live : ℕ → Prop} {ss : List ReportWrite}
    (h : ReportReadsClear live ss) (m : ℕ → ℕ) {a : ℕ} (ha : live a) :
    applyWrites m ss a=m a := writes_outside m ss a (h a ha)

/-- The opaque one-copy body and scalar sidecar fit in their delivered interval.
The two translated staging bounds are private-assignment address arithmetic. -/
structure ReportBundle.SiteRoom (b : ReportBundle) (l : ReportLayout) (w description : ℕ) : Prop where
  body : (CellSparse.Packet.Source.boxBody b.factors).length ≤ l.bodyCap
  descriptionRoom : l.fieldWidth+l.bodyCap+(TallySidecar.bits l.fieldWidth b.positions).length ≤ description
  values : TallySidecar.Fits l.fieldWidth b.positions
  marked : b.positions.length ≤ b.header.cap
  padding : b.header.boxBase+(b.header.orig+b.positions.length) < 2^w
  translated : ∀ i < b.positions.length, b.header.boxBase+b.relative i < 2^w

/-- All seven cursors are monotone over any suffix of the actual bundle stream. -/
theorem local_le_fold (bs : List ReportBundle) (q : LocalReportCursor) :
    let t := bs.foldl LocalReportCursor.advance q
    q.packed ≤ t.packed ∧ q.refs ≤ t.refs ∧ q.descriptors ≤ t.descriptors ∧
    q.prior ≤ t.prior ∧ q.external ≤ t.external ∧ q.privateUse ≤ t.privateUse ∧
    q.supplement ≤ t.supplement ∧ q.previousRows ≤ t.previousRows := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih =>
    have h := ih (q.advance b)
    simp only [List.foldl_cons,LocalReportCursor.advance,ReportCursor.afterBundle] at h ⊢
    omega

/-- The actual compact endpoints fit in their length-only allocated partitions. -/
structure BundleScanRoom (w : ℕ) (bs : List ReportBundle) (q : LocalReportCursor) : Prop where
  packed : (bs.foldl LocalReportCursor.advance q).packed < q.refs
  refs : (bs.foldl LocalReportCursor.advance q).refs < q.descriptors
  descriptors : (bs.foldl LocalReportCursor.advance q).descriptors < 2^w
  prior : (bs.foldl LocalReportCursor.advance q).prior < 2^w
  external : (bs.foldl LocalReportCursor.advance q).external < 2^w
  privateUse : (bs.foldl LocalReportCursor.advance q).privateUse < 2^w
  supplement : (bs.foldl LocalReportCursor.advance q).supplement ≤ q.packed
  rows : (bs.foldl LocalReportCursor.advance q).previousRows < 2^w

/-- The original receipt consists of a complete private bit string at its delivered site address. -/
def ReportBundle.delivered (b : ReportBundle) (l : ReportLayout) (description : ℕ) (m : ℕ → ℕ) :=
  ∀ j : Fin description, m (b.header.siteSlot+j.val)=
    (CellSparse.Packet.Source.siteWithTally l.fieldWidth l.bodyCap b.factors
      (TallySidecar.bits l.fieldWidth b.positions) j).toNat

/-- Recover the header and opaque site string at *each* native iteration from the original
grouped table and receipt, including after earlier packed, checker and operand stores. -/
theorem bundleInputs_of_received (w : ℕ) (l : ReportLayout) (description : ℕ)
    (bs : List ReportBundle) (q : LocalReportCursor) (p : ℕ) (original m : ℕ → ℕ)
    (live : ℕ → Prop) (read : ∀ a, live a → m a=original a)
    (clear : ReportReadsClear live (bundleWrites l bs q))
    (headers : CellPacket.WordsAt original p (bs.flatMap fun b => b.header.words))
    (headerLive : ∀ i < 6*bs.length, live (p+i))
    (sites : ∀ b ∈ bs, b.delivered l description original ∧ b.SiteRoom l w description ∧
      b.header.siteSlot+description ≤ q.packed ∧ ∀ j : Fin description, live (b.header.siteSlot+j.val))
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (headerEnd : p+6*bs.length < 2^w) (room : BundleScanRoom w bs q) :
    bundleInputs w l description bs q p m := by
  induction bs generalizing q p m with
  | nil => trivial
  | cons b bs ih =>
    let next := q.advance b
    let t := bs.foldl LocalReportCursor.advance next
    have mono := local_le_fold bs next
    obtain ⟨hp,hr,hd,hn,he,hu,hs,hw⟩ := room
    change t.packed < q.refs at hp
    change t.refs < q.descriptors at hr
    change t.descriptors < 2^w at hd
    change t.prior < 2^w at hn
    change t.external < 2^w at he
    change t.privateUse < 2^w at hu
    change t.supplement ≤ q.packed at hs
    change t.previousRows < 2^w at hw
    change next.packed ≤ t.packed ∧ next.refs ≤ t.refs ∧ next.descriptors ≤ t.descriptors ∧
      next.prior ≤ t.prior ∧ next.external ≤ t.external ∧ next.privateUse ≤ t.privateUse ∧
      next.supplement ≤ t.supplement ∧ next.previousRows ≤ t.previousRows at mono
    dsimp only [next,LocalReportCursor.advance,ReportCursor.afterBundle] at mono
    obtain ⟨arrived,site,raw,literal⟩ := sites b List.mem_cons_self
    simp only [List.flatMap_cons] at headers
    simp only [List.length_cons,Nat.mul_succ] at headerLive headerEnd
    have headLen : b.header.words.length=6 := rfl
    refine ⟨?_,?_⟩
    · refine ⟨?_,?_,site.body,site.descriptionRoom,width,site.values,by omega,by omega,
        .inl raw,?_,?_,by omega⟩
      · intro i
        rw [read _ (headerLive i.val (by have h : i.val<6 := i.isLt; omega))]
        exact headers.left i
      · intro j
        rw [read _ (literal j)]
        exact arrived j
      · refine ⟨site.marked,?_,?_,?_,?_,site.padding,site.translated,.inr ?_⟩
        all_goals simp only [BundleHeader.writer]
        all_goals unfold ReportBundle.useCount at mono
        all_goals omega
      · constructor
        all_goals try simp only [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
          DiagonalTallyOperandArray.Frame.nrefs]
        all_goals unfold ReportBundle.useCount at mono
        all_goals omega
    · have headClear := clear.sublist (ss := b.writes l q) (fun _ h => List.mem_append_left _ h)
      apply ih next (p+6) (b.image l q m)
      · intro a ha
        rw [b.writes_image,headClear.read m ha,read a ha]
      · exact clear.sublist (fun _ h => List.mem_append_right _ h)
      · simpa only [headLen] using headers.right
      · intro i hi
        simpa only [Nat.add_assoc] using headerLive (6+i) (by omega)
      · intro s h
        obtain ⟨del,fit,addr,src⟩ := sites s (List.mem_cons_of_mem _ h)
        exact ⟨del,fit,by dsimp [next,LocalReportCursor.advance,ReportCursor.afterBundle]; omega,src⟩
      · omega
      · refine ⟨?_,?_,hd,hn,he,hu,?_,hw⟩
        · change t.packed < q.refs+b.useCount
          omega
        · change t.refs < q.descriptors+5*b.useCount
          omega
        · change t.supplement ≤ q.packed+1+3*b.positions.length
          omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedDeliveredPrefix

/-! # The raw prefix observed at an actual unvalidated receiver view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h : ℕ} {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The common raw prefix of a genuinely transmitted row is resident in either
directed owner view at the actual current cursor. Only the advertised frame and
the fixed prefix width are used, so this also applies to malformed cut lengths
and to prefixes which the selector reader will reject. -/
theorem SharedWriters.raw_prefix (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (p : Symbols q) (high : Bool)
    (power : ℕ) (m : Memory w) :
    let u := if high then group p.val.2 else group p.val.1
    let l := TeamRowPrepare.Layout.ofShared g u.val
    let k := key (oriented p high)
    let width := rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)
    let raw := (f.receivedRows g group p).take width
    (∀ j ∈ source l power a, m j = (H u).history.val.2.2 j) →
      raw.length = 2*blocks*(q.choose 2)^a*Tally.selectorWidth a K h ∧
      Resident (source l power a) m (l.view k) raw := by
  intro u l k width raw previous
  let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
  obtain ⟨_,_,size,lower,upper⟩ := writer.declaredRows frame p
  have resident : Resident (pairRegion g) (H u).history.val.2.2 base (f.receivedRows g group p) := by
    cases high
    · exact lower
    · exact upper
  have ptr : l.view k = base := by
    rw [TeamRowPrepare.Layout.ofShared_view,frame.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,TeamRowPrepare.Layout.ofShared,pairRegion,pow_two]
  have widthFit : width ≤ (f.receivedRows g group p).length := size ▸ Nat.le_add_right ..
  have spelling : raw.length = width := by simp only [raw,List.length_take,Nat.min_eq_left widthFit]
  have lifted : Resident (source l power a) (H u).history.val.2.2 (l.view k) (f.receivedRows g group p) :=
    resident_views (region ▸ ptr ▸ resident)
  refine ⟨spelling.trans ?_,?_⟩
  · rw [show width = _ from Physical.Owned.strict_rowSelectorBits K h decl.1 p]
    simp [Tally.selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]
  · simpa only [rawChunk,List.drop_zero,Nat.add_zero,raw] using
      ((lifted.congr previous).chunk 0 width (Nat.zero_le _))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterCheckedPayload

/-! # Decoding the routed shared payload from actual public and owned-row checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The physical prefix readback identifies one selector tuple for all teams. Their actual
row and public-minimum returns force its declaration, pin every auxiliary total and make
these very received RAM words decode to a unique common payload. -/
theorem SharedWriters.decode_checked (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h)
    (readback : ∀ p : Symbols q, (f.receivedRows g group p).take
      (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)) = commonSelectors select decl.1 p)
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    (scans : CheckedScans group pub mac decl select b s)
    (labels : q^(a+1) ≤ 2^w) (packets : Cube.Physical.Owned.packetTrials a q blocks*(h*s) < 2^w)
    (cap : declarationCap a q blocks b h s < 2^w)
    {p : Arg → Word w} {mc : TeamOpcode.Macros w 8} {reg : Bank w} {m : Memory w} {es t' mt}
    (minRun : Runs p mc CubeLengths.publicMinimum reg m es t' mt)
    (fit : CubeLengths.Fits w (readings p) (readings m))
    (shape : (CubeLengths.layout (readings p) (readings m)).entries = q*q*(a+1))
    (dim : (CubeLengths.layout (readings p) (readings m)).coordinates = a+1)
    (index : (CubeLengths.layout (readings p) (readings m)).chosen = decl.1.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings p) (readings m)).claimed decl.2) :
    (∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group) ∧
      ∀ j : Fin (a+1), readings m ((CubeLengths.layout (readings p) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨passing,totals⟩ := scans.passes labels packets cap minRun fit shape dim index table
  refine ⟨writer.decode_received frame ?_ ?_,totals⟩
  · intro sym
    rw [readback,commonSelectors_decode]
    rfl
  · intro other prefixes
    exact (commonSelectors_injective decl.1 (fun sym => (prefixes sym).symm.trans (readback sym))) ▸ passing

/-- Payload recovery using the two adjacent programs in the actual signed scheduling table.
The header decoder's stores provide the totals before the native minimum test. -/
theorem SharedWriters.decode_scheduled (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h)
    (readback : ∀ sym : Symbols q, (f.receivedRows g group sym).take
      (rowSelectorBits a q blocks K h decl.1 (Sym2.mk sym.val.1 sym.val.2)) = commonSelectors select decl.1 sym)
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    (scans : CheckedScans group pub mac decl select b s) (labels : q^(a+1) ≤ 2^w)
    (packets : Cube.Physical.Owned.packetTrials a q blocks*(h*s) < 2^w) (cap : declarationCap a q blocks b h s < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs t' mt}
    (decode : Runs p mc HeaderDecode.program reg m es u mu) (minimum : Runs p mc CubeLengths.minimum u mu fs t' mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = q) (axes : dyn.a = a+1) :
    let l := CubeLengths.layout (readings p) (readings mu)
    CubeLengths.Fits w (readings p) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      (∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group) ∧
        ∀ j : Fin (a+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  intro l fit dense target dim index table
  obtain ⟨least,totals⟩ := scheduledMinimum_return decl dyn decode minimum fits atFrame primary header
    totalsRoom separate sumRoom radix axes fit dense target dim index table
  have pass := (rows_and_minimum_iff group b s select decl).mp
    ⟨fun _ _ _ => scans.row_counts labels packets cap _,least⟩
  refine ⟨writer.decode_received frame ?_ ?_,totals⟩
  · intro sym
    rw [readback,commonSelectors_decode]
    rfl
  · intro other prefixes
    exact (commonSelectors_injective decl.1 (fun sym => (prefixes sym).symm.trans (readback sym))) ▸ pass

end TeamContraction

end BorderVNP
end Computability
end OAI

end
