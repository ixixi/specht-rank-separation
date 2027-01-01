module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0420
public import OAI.Computability.BorderVNP.PlaneProof.S0296
public import OAI.Computability.BorderVNP.PlaneProof.S0297
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0421B
public import OAI.Computability.BorderVNP.PlaneProof.S0233
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0245

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedCube

/-! # Using the ordered global reservations for the native lookup and cube suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

/-- Concrete selected-ID producer frame. The previously generated physical triples and
fixed recipes are read in place, while the two generated output arrays use the fresh arena. -/
def AfterTasks.packetFrame (a : AfterTasks) (count triples recipes zeroAddr oneAddr vertices : ℕ) : Frame :=
  ⟨count,triples,recipes,a.lookupRefs,a.lookupRows,zeroAddr,oneAddr,a.bound.cubeWidth,vertices⟩

/-- The generated lookup data and result words fit and have the ordering needed by the actual
lookup instructions. They also end below all persistent packed cell metadata. -/
theorem AfterTasks.lookup_separated (a : AfterTasks) {count : ℕ} (hv : count ≤ a.bound.vertices) :
    a.lookupRows+2*count ≤ a.lookupRefs ∧ a.lookupRefs+count*a.bound.cubeWidth ≤ a.ids ∧
    a.ids+count<a.packed ∧ a.packed<a.refs ∧ a.refs<a.descriptors ∧ a.descriptors<a.fresh := by
  have mul := Nat.mul_le_mul_right a.bound.cubeWidth hv
  simp only [lookupRows,lookupRefs,ids,packed,refs,descriptors,fresh]
  omega

/-- Every actual row and reference produced by the compiled cube lookup is within
the allocated finite table. The argument uses the real selected vertices and the
physical packet-relative addresses encoded by their recipes. -/
theorem AfterTasks.packetFits {w n b h K s : ℕ} (a : AfterTasks) (count triples recipes zeroAddr oneAddr dir : ℕ)
    (m : ℕ → ℕ) (vs : Fin count → Visit n b h K s) (countBound : count ≤ a.bound.vertices)
    (frameBelow : dir+85 ≤ a.start) (tripleBelow : triples+3*a.bound.vertices ≤ a.start)
    (recipeBelow : recipes+Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))*a.bound.cubeWidth ≤ a.start)
    (slices : Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))<2^w) (room : a.fresh<2^w)
    (hr : (a.packetFrame count triples recipes zeroAddr oneAddr (Fintype.card (Vertex (n+1)))).recipeAt m n b h K s)
    (ht : ∀ i, (vs i).tripleAt m (triples+3*i.val))
    (old : ∀ i, ∀ r∈recipe (vs i).selector (vs i).vertex b s, r.address (vs i).base zeroAddr oneAddr<a.start) :
    (a.packetFrame count triples recipes zeroAddr oneAddr (Fintype.card (Vertex (n+1)))).Fits m w dir := by
  let V := Fintype.card (Vertex (n+1))
  let S := Fintype.card (Selector n K h)
  let f := a.packetFrame count triples recipes zeroAddr oneAddr V
  change f.Fits m w dir
  obtain ⟨sep,out,idEnd,packEnd,refEnd,descEnd⟩ := a.lookup_separated countBound
  have rowBound (i : Fin count) : m (triples+3*i.val+1)*V+m (triples+3*i.val+2)<S*V := by
    obtain ⟨_,hu,hv⟩ := ht i
    rw [hu,hv]
    have su := (selectorOrder n K h (vs i).selector).isLt
    have vv := (vertexOrder _ (vs i).vertex).isLt
    change _<S at su
    change _<V at vv
    have prod := Nat.mul_le_mul_right V (Nat.succ_le_of_lt su)
    rw [Nat.succ_mul] at prod
    omega
  refine ⟨frameBelow,?_,?_,sep,?_,?_,?_⟩
  · change triples+3*count ≤ a.start
    omega
  · intro i hi j hj
    let row := m (triples+3*i+1)*V+m (triples+3*i+2)
    have hrow : row<S*V := rowBound ⟨i,hi⟩
    have mul := Nat.mul_le_mul_right a.bound.cubeWidth (Nat.succ_le_of_lt hrow)
    rw [Nat.succ_mul] at mul
    change j<a.bound.cubeWidth at hj
    change recipes+row*a.bound.cubeWidth+j<a.start
    change recipes+S*V*a.bound.cubeWidth ≤ a.start at recipeBelow
    omega
  · change a.lookupRefs+count*a.bound.cubeWidth<2^w
    omega
  · intro k hk
    change k<count*f.width at hk
    have pos : 0<f.width := by
      by_contra! bad
      have eq : f.width=0 := by omega
      simp [eq] at hk
    let i : Fin count := ⟨k/f.width,(Nat.div_lt_iff_lt_mul pos).mpr hk⟩
    have j := Nat.mod_lt k pos
    have decomp : i.val*f.width+k%f.width=k := Nat.div_add_mod' _ _
    rw [← decomp,(vs i).generatedRef f m i.val hr (ht i) j]
    apply lt_trans (old i _ (List.getElem_mem ..))
    change a.lookupRows<2^w
    omega
  · intro i hi
    exact (rowBound ⟨i,hi⟩).trans slices

/-- Concrete cube suffix shares the descriptor base with the true earlier cell operands. -/
def AfterTasks.suffixFrame (a : AfterTasks) (prior count zeroAddr parameters : ℕ) :
    DiagonalTallyCubeSuffix.Frame := ⟨prior,count,a.descriptors,a.ids,zeroAddr,parameters⟩

/-- The real suffix has space for every emitted row and cannot touch the selected ID bank. -/
theorem AfterTasks.suffix_room (a : AfterTasks) {prior count : ℕ}
    (hp : prior ≤ a.bound.cells*a.bound.gadgets+a.bound.uses) (hc : count ≤ a.bound.vertices)
    (zeroAddr parameters : ℕ) :
    let f := a.suffixFrame prior count zeroAddr parameters
    f.start+5*count<a.fresh ∧ f.ids+count<f.start := by
  intro f
  obtain ⟨_,_,ids,p,r,_⟩ := a.lookup_separated hc
  change a.descriptors+5*prior+5*count<a.fresh ∧ a.ids+count<a.descriptors+5*prior
  rw [AfterTasks.fresh,Bounds.operands]
  omega

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomReader

/-! # The final reader and the unary source roster on the selected schedule

The selected board has one physical query bit per pin or subtotal digit and
one free input per finite-field guess. The packet bound also charges the
entire rectangular subtotal roster across all teams. This supplies a
length-only bound on all unary source slots even before choosing any path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueEntryInput ResidueRates ResiduePins DiagonalResidueRAM
open VPVNP VPVNP.BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

variable {F : Type*} [Field F] {D m : ℕ} {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ}
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]

variable {R r W pin : ℕ}

local notation "par" => pairedTableParameters (l+1) size
local notation "labels" => Fintype.card (G.Entry ⊕ ι)
local notation "query" => Board.Physical par pin W (G.Entry ⊕ ι)
local notation "guesses" reader => Guess (Fin par) (ChosenReader.gridRank reader)
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p)


/-- The combined physical input, private guess, gate and machine word counts
are bounded by the charge of this particular chosen board circuit. -/
theorem ChosenReader.dimensions_le_charge (reader : ChosenReader chart R r W W W pin) :
    Fintype.card query + Fintype.card (guesses reader) + reader.gates + W ≤ reader.charge := by
  let x : ReaderSizes := ⟨par,adviceGateBudget (2*(l+1)) l size,labels,W,pin,W,
    Module.finrank (ZMod common.p) chart.E,reader.gridRank,W,common.p,common.p^reader.power,
    chart.pinRadius R r,(common.p^reader.power-1)*chart.degreeSum,reader.gridCard⟩
  have u : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have v : Fintype.card (guesses reader) = x.guessBits := by
    simp [ReaderSizes.guessBits,ResidueEntryBudget.guessWidth,x]
  rw [u,v]
  change x.publicBits+x.guessBits+reader.gates+x.word ≤ x.stagedCharge reader.gates
  have square := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+reader.gates+x.word+1)
  dsimp only [ReaderSizes.stagedCharge]
  omega

/-- Bounds for the source records, actual scalar RAM dimensions and circuit
literal, expressed in one scale used by the signed arena. -/
structure ChosenReader.PhysicalRoom (reader : ChosenReader chart (R+1) r W W W pin) (ceiling : ℕ) : Prop where
  parameters : par ≤ ceiling
  gadgets : labels ≤ ceiling
  word : W ≤ ceiling
  queryBits : Fintype.card query ≤ ceiling
  choiceBits : Fintype.card (guesses reader) ≤ ceiling
  gates : reader.gates ≤ ceiling
  pinBits : (par+2)*pin ≤ ceiling
  packet : reader.packetBitCount ≤ ceiling
  exponentWidth : Nat.clog 2 (r*(2*l+1)+1) ≤ W
  powerSlots : (R+1)*(par*Nat.clog 2 (r*(2*l+1)+1)) ≤ ceiling

/-- The finite type of weighted occurrences is the real batch, parameter
and binary-digit product counted in the source roster. -/
theorem ChosenReader.PhysicalRoom.power_card {reader : ChosenReader chart (R+1) r W W W pin} {C : ℕ}
    (room : reader.PhysicalRoom C) :
    Fintype.card (CellEntries.PowerSlot (Fin (R+1)) (Fin par) (Nat.clog 2 (r*(2*l+1)+1))) ≤ C := by
  simpa only [CellEntries.PowerSlot,Fintype.card_prod,Fintype.card_fin] using room.powerSlots

variable [NeZero D] {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
    {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single length threshold gives the final signed allocator its linear
ceiling, uniformly before the field chart, scalar circuit, word operands,
and assigned term are chosen. The startup packet and the whole unary roster
in fact each fit within the batch itself. -/
theorem JointSchedule.eventually_reader_physical_room (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n = l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r W W W (T+6)),
        reader.charge ≤ c*(T+1)^k →
          reader.PhysicalRoom (r*n+1) ∧ reader.packetBitCount < r ∧
          R*(pairedTableParameters (l+1) size*Nat.clog 2 (r*(2*l+1)+1)) < r := by
  filter_upwards [b.physical.eventually_nativePackets (G:=G) (aux:=aux) (q:=q) f hf c k 1,
    b.eventually_word_capacity 1 1] with n packets words
  intro l eqn
  subst n
  intro r R W T size ord common chart prime alg reader bound
  let h := pairedTableParameters (l+1) size
  let u := Fintype.card (Board.Physical h (T+6) W (G.Entry ⊕ ι))
  let width := Nat.clog 2 (r*(2*l+1)+1)
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have paid := packets chart reader bound 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+reader.charge+1+R*((h+labels)*W)) < r at paid
  rw [one_mul,reader.packetAt_length] at paid
  have costs := reader.dimensions_le_charge
  have hr := stretch_one b.ρ (l+1)
  have rn : r ≤ r*(l+1)+1 := (Nat.le_mul_of_pos_right r (Nat.succ_pos l)).trans (Nat.le_succ _)
  have wpos : 0 < W := by
    have cap : 1*(r*(l+1)+1)^1 < 2^W := words.2.2.1
    by_contra! bad
    rw [show W=0 by omega] at cap
    simp at cap
  have hw : width ≤ W := by
    apply LE.le.trans _ words.1
    rw [Shortening.PublicCapacity.public_logWidth]
    apply Nat.clog_mono_right
    change r*(2*l+1)+1 ≤ 2*(l+1)*r
    have pos : 1 ≤ r := hr
    nlinarith only [pos]
  have rect : R*(h*width) ≤ R*((h+labels)*W) :=
    Nat.mul_le_mul_left R (Nat.mul_le_mul (Nat.le_add_right ..) hw)
  have slots : R*(h*width) < r := by omega
  have us : u = 2*((h+2)*(T+6))+(h+labels)*W := by simp [u]
  have dims : h+labels ≤ u := (Nat.le_mul_of_pos_right _ wpos).trans (us ▸ Nat.le_add_left ..)
  change u + _ + reader.gates + W ≤ reader.charge at costs
  refine ⟨⟨?_,?_,?_,show u ≤ _ by omega,?_,?_,show (h+2)*(T+6) ≤ _ by omega,?_,hw,slots.le.trans rn⟩,?_,slots⟩
  all_goals omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportResident

/-! # Every actual prepared cell operand can be consumed by the native materializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

private theorem bundle_residents {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (m : Memory w) (read : ∀ x∈b.writes l q,present m x)
    (flags : ∀ i : Fin b.useCount,(m (q.external+i.val)).val=(b.uses i).toNat) :
    residents m q.descriptors (List.ofFn (b.operand q.toReportCursor q.external)) := by
  let f := b.frame l q.toReportCursor q.external
  have arrays : f.ArraysAt .unary (readings m) :=
    arraysAt_of_present m f .unary (fun x hx => read x (List.mem_append_right _ hx))
  have src : present m ⟨q.packed,fields b.positions⟩ := read _ (List.mem_append_left _ List.mem_cons_self)
  apply residents_ofFn
  intro i
  have ⟨hp,hj⟩ := b.sourceWords q.toReportCursor m src i
  exact f.unary_resident m arrays i.val i.isLt _ _ _ hp hj (flags i)

private theorem uses_residents {w : ℕ} (bs : List ReportBundle) (l : ReportLayout)
    (q : LocalReportCursor) (m : Memory w) (read : ∀ x∈bundleWrites l bs q,present m x)
    (flags : useBitsAt (readings m) q.external bs) :
    residents m q.descriptors (bundleOperands bs q.toReportCursor q.external) := by
  induction bs generalizing q with
  | nil => trivial
  | cons b bs ih =>
    have fst := bundle_residents b l q m (fun x hx => read x (List.mem_append_left _ hx)) flags.1
    have snd := ih (q.advance b) (fun x hx => read x (List.mem_append_right _ hx)) flags.2
    apply residents_append _ _ _ _ fst
    simpa only [List.length_ofFn,LocalReportCursor.advance,ReportCursor.afterBundle] using snd

/-- The actual count and unary arrays are resident together in the later memory, with
the private macro's relative count wires relocated to absolute external addresses. -/
theorem ReportCell.residents {w : ℕ} {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (m : Memory w) (zero : (m l.zeroAddr).val=0) (read : ∀ x∈c.writes q,present m x) :
    DiagonalTallyCellReports.residents m q.descriptors (c.operands q) := by
  let f := c.countFrame q
  have countRead (s : ReportWrite) (hs : s∈operandWrites f .count) : present m s :=
    read s (List.mem_append_left _ (List.mem_append_left _ hs))
  have arrays := arraysAt_of_present m f .count countRead
  have raw : literalBitsAt (readings m) (c.external+c.supplied) c.bits :=
    read ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩ (List.mem_append_right _ (by simp [ReportCell.finalWrites]))
  obtain ⟨digits,uses⟩ := c.readBits _ raw
  have fst := residents_ofFn m q.descriptors (fun g => f.countRow g (c.counts g))
    (fun g => f.count_resident m arrays zero g (c.counts g) (digits g))
  have snd := uses_residents c.bundles l (c.localStart q) m
    (fun x hx => read x (List.mem_append_left _ (List.mem_append_right _ hx))) uses
  apply residents_append _ _ _ _ fst
  simpa only [List.length_ofFn,localStart,ReportCursor.afterCounts,f,countFrame] using snd

private theorem fold_desc (bs : List ReportBundle) (q : ReportCursor) :
    (bs.foldl ReportCursor.afterBundle q).descriptors=q.descriptors+5*weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih =>
    simp [List.foldl_cons,ih,ReportCursor.afterBundle,weightedCopies,Nat.mul_add,Nat.add_assoc]

/-- The next true physical descriptor position is the end of this cell's emitted list. -/
theorem ReportCell.after_descriptors {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).descriptors=q.descriptors+5*(c.operands q).length := by
  simp [after,fold_desc,operands,ReportCursor.afterCounts,bundleOperands_length,countFrame,Nat.mul_add,Nat.add_assoc]

/-- The entire actual owned-cell list has a consecutive sequence of resident descriptors. -/
theorem cellResidents {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (m : Memory w) (zero : (m l.zeroAddr).val=0) (read : ∀ x∈cellWrites cs q,present m x) :
    residents m q.descriptors (cellOperands cs q) := by
  induction cs generalizing q with
  | nil => trivial
  | cons c cs ih =>
    apply residents_append
    · exact c.residents q m zero (fun x hx => read x (List.mem_append_left _ hx))
    · rw [← c.after_descriptors]
      exact ih (c.after q) (fun x hx => read x (List.mem_append_right _ hx))

/-- Direct physical precondition of the compiled materializer after the native report
preparation. Besides the original zero literal it uses only numerical address/word bounds
and separation of the concrete write intervals, rather than hypothesized operand contents. -/
theorem supplied_after_prepare {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (m mt : Memory w) (limit : ℕ)
    (image : readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length)
    (apart : (prepareWrites cs q).Pairwise ReportWrite.apart) (z : (m l.zeroAddr).val=0)
    (zeroRoom : ∀ t∈prepareWrites cs q, l.zeroAddr<t.address ∨ t.address+t.data.length ≤ l.zeroAddr)
    (room : q.descriptors+5*(cellOperands cs q).length ≤ limit)
    (bounds : ∀ o∈cellOperands cs q,o.before limit ∧ o.fits w) :
    supplied mt limit q.descriptors (cellOperands cs q) := by
  rw [prepareWrites_image] at image
  have zero : (mt l.zeroAddr).val=0 := by
    change readings mt l.zeroAddr=0
    rw [image,writes_outside _ _ _ zeroRoom]
    exact z
  apply supplied_of_residents _ _ _ _ (cellResidents cs q mt zero ?_) room bounds
  intro x hx
  unfold present
  rw [image]
  exact writes_readback _ _ apart _ (List.mem_append_left _ hx)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteDataLayouts

/-! # Physical layouts of the two directories preceding the data writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM

/-- Cell receiving addresses, using the actual declared coordinate and its positional divisor. -/
def Layout.cellWriter (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) : CellBanks.Layout :=
  ⟨frame,a.cells,a.header.d,a.publicBase,a.ownerBase,a.hostDirectory,a.cellBank,a.cellStride,
    a.powerBase,a.header.header,controls,axis.val,a.header.d^axis.val⟩

/-- Three words per ordered pair of product labels in the public pair directory. -/
def Layout.pairWriter (a : Layout) (frame : ℕ) : PairDirectory.Layout :=
  ⟨frame,a.header.header,a.header.d,a.n+1,a.header.blocks,a.pairDirectory⟩

/-- Address ordering around the two native output directories. -/
theorem Layout.writer_order (a : Layout) :
    a.header.header+13 ≤ a.publicBase ∧ a.publicBase+a.cells ≤ a.groupWeights ∧
    a.groupWeights ≤ a.ownerBase ∧ a.ownerBase+a.header.d = a.pairDirectory ∧
    a.pairDirectory+3*a.alphabet^2 = a.hostDirectory ∧ a.hostDirectory+2*a.cells = a.records ∧
    a.records+7*a.maxRows ≤ a.pairBase ∧ a.pairBase ≤ a.stop := by
  obtain ⟨_,heads,_,_,_,_,power,_,_,_,_,_⟩ := a.group_order
  have hp : a.header.packetBase ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,CubeHeaderInstall.bankStop]
    omega
  dsimp only [CubeHeaderInstall.Inputs.packetBase] at hp
  refine ⟨by omega,?_,?_,rfl,rfl,rfl,?_,?_⟩
  · dsimp only [Layout.groupWeights,Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,
      Layout.cableMean,Layout.demands,Layout.nodes,Layout.heads]; omega
  · dsimp only [Layout.ownerBase,Layout.teamTotals]; omega
  · dsimp only [Layout.pairBase,TableLayout.reserveEnd]; omega
  · dsimp only [Layout.stop,Layout.cellBank]; omega

/-- All field arithmetic of the cell-bank installer fits into the one physical arena. -/
theorem Layout.cellWriter_fits (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) {w : ℕ}
    (positive : 0 < a.header.d) (low : frame+112 ≤ a.header.header)
    (ctl : controls+10 < a.header.header) (room : a.stop < 2^w) :
    (a.cellWriter frame controls axis).Fits w := by
  obtain ⟨hh,lab,gw,own,pair,host,rec,stop⟩ := a.writer_order
  have hp : a.powerBase+(a.n+1) = a.groupWeights := rfl
  have ha := axis.isLt
  constructor <;> dsimp only [cellWriter] <;> first | exact positive | exact pow_pos positive _ | exact room | omega

/-- The same allocator also covers unscaled pair ranks, binary vertex numbers, and
all scaled packet ordinals, even if no physical blocks are required. -/
theorem Layout.pairWriter_fits (a : Layout) (frame : ℕ) {w : ℕ}
    (two : 2 ≤ a.header.d) (bank : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s)
    (low : frame+112 ≤ a.header.header) (room : a.stop < 2^w) : (a.pairWriter frame).Fits w := by
  obtain ⟨hh,lab,gw,own,pair,host,rec,stop⟩ := a.writer_order
  have group : a.powerBase+(a.n+1) = a.groupWeights := rfl
  have positive : 0 < a.header.d := by omega
  have sym : a.header.d ≤ a.alphabet := by
    exact (pow_one a.header.d ▸ Nat.pow_le_pow_right positive (by omega : 1 ≤ a.n+1))
  have binary : 2^(a.n+1) ≤ a.alphabet := Nat.pow_le_pow_left two _
  have alph : 0 < a.alphabet := pow_pos positive _
  have small := Nat.le_mul_of_pos_right a.alphabet alph
  have square := Nat.mul_le_mul sym sym
  have pkt : a.packetEnd ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank]; omega
  have used := Nat.le_mul_of_pos_right ((a.alphabet*a.alphabet)*2*a.header.blocks) bank
  have exactEnd : a.packetEnd = a.header.packetBase + (a.alphabet*a.alphabet)*2*a.header.blocks*
      Cube.Tally.bankWidth a.n a.b a.h a.K a.s := by simp [Layout.packetEnd,CubeHeaderInstall.bankStop,mul_pow,Layout.alphabet]
  have count : (a.pairWriter frame).count = a.alphabet*a.alphabet := rfl
  rw [pow_two] at pair
  refine ⟨positive,?_,?_,?_,?_,?_,?_,?_⟩
  · change a.n+1 < _; omega
  · change a.header.d*a.header.d < _; omega
  · change 2^(a.n+1) < _; omega
  · change 2*((a.pairWriter frame).count)*(a.header.blocks+1) < _
    rw [count,Nat.mul_add,Nat.mul_one,Nat.mul_comm 2 (a.alphabet*a.alphabet)]
    omega
  · change a.pairDirectory+3*((a.pairWriter frame).count) < _
    rw [count]; omega
  · change frame+91 < _; omega
  · change a.header.header+7 < _; omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowGroupLayout

/-! # Public histogram and assignment arrays in the physical cube arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Tally

/-- Read the histogram on the physical product labels, incoming demands, and decoded dense rows. -/
def weightLayout (a : CubeArena.Layout) (frame axis : ℕ) : GroupWeights.Layout :=
  ⟨frame,a.header.header,a.header.d,a.n+1,axis,a.header.header+13+a.header.entries,
    a.header.volume a.n (selectorWidth a.n a.K a.h),a.groupWeights,a.cells,a.publicBase,
    a.demands,a.powerBase,a.alphabet,a.h*a.b,a.header.blocks⟩

/-- The group histogram, team totals, and ownership table share the length-only arena. -/
def teamLayout (a : CubeArena.Layout) (r : ℕ) : TeamNative.Layout :=
  ⟨r,a.header.d,a.groupWeights,a.teamTotals,a.ownerBase⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end
