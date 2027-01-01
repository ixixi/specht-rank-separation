module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0457B
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0458
public import OAI.Computability.BorderVNP.PlaneProof.S0458B
public import OAI.Computability.BorderVNP.PlaneProof.S0428

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalGeometryClock

/-! # Native geometry and delivery clocks at the actual selected processor word

The sparse Boolean geometry compiler can use short address fields internally.
Its emitted packet is serialized at the hardware word of the joint schedule.
The logarithmic exponent chosen before the schedule pays for that word
together with the emitter's own polynomial overhead.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0215 (charge_bound)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0333 (scan_bound)

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

set_option maxRecDepth 5000 in
/-- At the chosen stretched batch, admit the genuine interpreter at any numerical
gate count bounded by the Boolean budget, including a length-only reservation. -/
theorem JointSchedule.eventually_numeric_geometry_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree : ℕ) (power : degree+(E+2) ≤ dlog)
    (H : ℝ) (nonneg : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let J := (epochCopies S)^(epochs s.τ n)*V
      ∀ {g k reserve o field : ℕ},
        1 ≤ field → k ≤ 4*g →
        ((g+reserve+o*field:ℕ):ℝ) ≤
          H*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree →
        let bits := packetWords k reserve o field*w
        let work := GeometryAdviceRate.ticks k reserve o field w+bits+reserve+deliveryScanTicks J R V
        (work:ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks k reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  let C : ℝ := 3072*(H+1)*2
  let cost : ℕ := RoutingISA.PrivatePlacement.setup.slots+Directory.ISA.setup.slots+8*Directory.ISA.candidate.slots+200
  let coeff : ℝ := 2*C+2*cost
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have tau : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  filter_upwards [b.eventually_lengths 0,b.eventually_directory_cover,eventually_ge_atTop 1,
    eventually_rpow_gap (by norm_num : (925/1000:ℝ)<93/100) (coeff+1),
    eventually_le_rounded_width (by norm_num : (93/100:ℝ)<95/100) (by norm_num : (0:ℝ)<95/100)
      (by norm_num : (0:ℝ)<1) 1] with n length cover hn gap rounded
  intro r w R V J g k reserve o field fieldPos count size bits work
  let L := logWidth r n
  let N := (n:ℝ)^(925/1000:ℝ)
  have hr := stretch_one b.ρ n
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have npos := zero_lt_one.trans_le one
  have lpos : 1 ≤ L := (indexWidths hr hn).1
  have lreal : 1 ≤ (L:ℝ) := by exact_mod_cast lpos
  have word : (w:ℝ) ≤ 1*(L:ℝ)^(E+2) := by
    change ((L^(E+2):ℕ):ℝ) ≤ _
    simp
  have measured := charge_bound (σ := 92/100) (E := E+2) (D := degree) (by norm_num)
    hr hn fieldPos count size word
  rw [show (1:ℝ)+1=2 by norm_num] at measured
  change (GeometryAdviceRate.ticks k reserve o field w + bits:ℕ) ≤
    (r:ℝ)*(C*(n:ℝ)^(92/100:ℝ)*(L:ℝ)^(degree+(E+2))) at measured
  have logs : (L:ℝ)^(degree+(E+2)) ≤ (n:ℝ)^((s.τ:ℝ)/2000) :=
    (pow_le_pow_right₀ lreal power).trans length.logs
  have base : (n:ℝ)^(92/100:ℝ)*(L:ℝ)^(degree+(E+2)) ≤ N := calc
    _ ≤ (n:ℝ)^(92/100:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) := by gcongr
    _ = (n:ℝ)^((92/100:ℝ)+(s.τ:ℝ)/2000) := (Real.rpow_add npos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by linarith only [s.tau_small,s.alpha_small])
  have geometry : (GeometryAdviceRate.ticks k reserve o field w + bits:ℕ) ≤ (r:ℝ)*(C*N) := by
    apply measured.trans
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left base hC) (Nat.cast_nonneg r)
  have jfit : J ≤ R*V := Nat.mul_le_mul_right V cover.2.2
  have rowBound : ((R*V:ℕ):ℝ) ≤ (r:ℝ)*N := calc
    _ ≤ (n:ℝ)^(2*(s.α:ℝ))*(r*(n:ℝ)^(9/10:ℝ)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul length.teams.2 length.cover.2.2.2.1 (Nat.cast_nonneg _) (by positivity)
    _ = (r:ℝ)*(n:ℝ)^(2*(s.α:ℝ)+9/10) := by rw [Real.rpow_add npos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith only [s.alpha_small])) (Nat.cast_nonneg r)
  have rpos : 0 < (r:ℝ) := by exact_mod_cast hr
  have nval : 1 ≤ N := Real.one_le_rpow one (by norm_num)
  have rN : 1 ≤ (r:ℝ)*N := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) nval
  have scan : (deliveryScanTicks J R V:ℝ) ≤ 2*cost*((r:ℝ)*N) := calc
    _ ≤ (cost:ℝ)*(((R*V:ℕ):ℝ)+1) := by exact_mod_cast scan_bound J R V jfit
    _ ≤ (cost:ℝ)*(2*((r:ℝ)*N)) := mul_le_mul_of_nonneg_left (by linarith only [rowBound,rN]) (Nat.cast_nonneg cost)
    _ = _ := by ring
  have wpos : 1 ≤ w := Nat.one_le_pow _ _ lpos
  have reserved : reserve ≤ bits := (show reserve ≤ packetWords k reserve o field by unfold packetWords; omega).trans
    (Nat.le_mul_of_pos_right _ wpos)
  have add : (reserve:ℝ) ≤ (r:ℝ)*(C*N) := ((Nat.cast_le (α := ℝ)).mpr
    (reserved.trans (Nat.le_add_left bits (GeometryAdviceRate.ticks k reserve o field w)))).trans geometry
  have all : (work:ℝ) ≤ (r:ℝ)*(coeff*N) := by
    change ((GeometryAdviceRate.ticks k reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ):ℝ) ≤ _
    rw [Nat.cast_add,Nat.cast_add]
    dsimp only [coeff]
    nlinarith only [geometry,add,scan]
  have strict : coeff*N < (n:ℝ)^(93/100:ℝ) := by
    change (coeff+1)*N ≤ _ at gap
    nlinarith only [gap,zero_lt_one.trans_le nval]
  have final := all.trans_lt (mul_lt_mul_of_pos_left strict rpos)
  refine ⟨final,?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact ((Nat.cast_le (α := ℝ)).mpr (show GeometryAdviceRate.ticks k reserve o field w+bits ≤ work by
    dsimp only [work]; omega)).trans (final.le.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using rounded) (Nat.cast_nonneg r)))

set_option maxRecDepth 5000 in
/-- The whole physical packet, its native evaluation, the reserved profile and
both genuine delivery scans fit the 0.93 bound on the already selected batch.
The threshold precedes the query and wire types as well as the sparse frames.
-/
theorem JointSchedule.eventually_geometry_reconstruction_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree : ℕ) (power : degree+(E+2) ≤ dlog)
    (H : ℝ) (nonneg : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let J := (epochCopies S)^(epochs s.τ n)*V
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active reserve o field : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field →
        ((history.size+emit.size+3*(reserve-active)+3+reserve+o*field:ℕ):ℝ) ≤
          H*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree →
        let g := (geometryTable history order fit emit x).size
        let bits := packetWords g reserve o field*w
        let work := GeometryAdviceRate.ticks g reserve o field w+bits+reserve+deliveryScanTicks J R V
        (work:ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks g reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_numeric_geometry_charge degree power H nonneg] with n charge
  intro r w R V J X Y P _ _ _ active reserve o field hist order fit emit x fieldPos size
  exact charge fieldPos (exportRows_size hist order fit emit x) size

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomRate

/-! # Uniform polynomial size of the chosen signed report and task windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally

private theorem vertex_before_stop (c : CubeArena.Layout) : c.vertexCap ≤ c.stop := by
  obtain ⟨_,_,v,p,b,s⟩ := c.separated
  omega

/-- A single polynomial envelope covers the chosen geometry, all report
slots and the private scratch and burst windows. The coefficients depend
only on the fixed cube format. -/
theorem parameters_polynomial (dim b h K sym : ℕ) :
    ∃ C D : ℕ, ∀ (n z : ℕ) (p : CubeArena.Sizes), 1 ≤ z → n+1 ≤ z → p.Le (4*z^2) →
      let arena := p.selected dim b h K sym
      ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (g : GeometryDirectories)
        (bundles marked params expBits gadgets w header body u v gates : ℕ),
        bundles ≤ z → marked ≤ 2*(4*z)^60 → p.teams*(params*expBits) ≤ z →
        params ≤ z → gadgets ≤ z → w ≤ z → u ≤ z → v ≤ z → gates ≤ z →
        let l : Layout := ⟨arena,id,physicalParameters arena g n bundles marked params expBits gadgets w header body⟩
        p.Le (C*z^D) ∧ l.ScalarRoom w u v gates (C*z^D) := by
  obtain ⟨e,stop⟩ := CubeArena.uniform_exponent dim b h K sym
  let D := max 61 (2*e)
  let C := max (max 8 (6^e)) (max (18*4^60+6) (argumentWidth dim b h K sym))
  refine ⟨C,D,?_⟩
  intro n z p hz hn source arena id g bundles marked params expBits gadgets w header body u v gates
    bundle mark uses par labels hw hu hv hg l
  let scale := z^D
  have c8 : 8 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have c6 : 6^e ≤ C := (le_max_right ..).trans (le_max_left ..)
  have cs : 18*4^60+6 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cw : argumentWidth dim b h K sym ≤ C := (le_max_right ..).trans (le_max_right ..)
  have e61 : 61 ≤ D := le_max_left ..
  have e2 : 2*e ≤ D := le_max_right ..
  have raises (a : ℕ) (leD : a ≤ D) : z^a ≤ scale := Nat.pow_le_pow_right hz leD
  have pos : 1 ≤ scale := Nat.one_le_pow _ _ hz
  have linear : z ≤ scale := by simpa using raises 1 (by omega)
  have quadratic := raises 2 (by omega)
  have const : 4*scale ≤ C*scale := Nat.mul_le_mul_right _ (show 4 ≤ C from le_trans (by decide : 4≤8) c8)
  have simple := (Nat.le_mul_of_pos_left scale (lt_of_lt_of_le (by decide : 0<8) c8))
  have thin := linear.trans simple
  have small := (Nat.mul_le_mul_left 4 quadratic).trans const
  have bits := Nat.le_mul_of_pos_right (argumentWidth dim b h K sym) (show 0<scale by omega)
  have width : argumentWidth dim b h K sym ≤ C*scale := bits.trans
    (Nat.mul_le_mul_right _ cw)
  have p2 : 1 ≤ z^2 := Nat.one_le_pow _ _ hz
  have A : 4*z^2+2 ≤ 6*z^2 := by omega
  have V := (vertex_before_stop arena).trans ((stop _ p source).trans (Nat.pow_le_pow_left A e))
  rw [Nat.mul_pow,←pow_mul] at V
  have vertex := V.trans (Nat.mul_le_mul c6 (raises _ e2))
  rw [Nat.mul_pow] at mark
  have mBound : marked ≤ (2*4^60)*z^60 := by rwa [Nat.mul_assoc]
  have markedRoom := mBound.trans (Nat.mul_le_mul (le_trans (by decide : 2*4^60≤18*4^60+6) cs) (raises 60 (by omega)))
  have z60 : 1 ≤ z^60 := Nat.one_le_pow _ _ hz
  have add : 9*marked+6 ≤ (18*4^60+6)*z^60 := by rw [Nat.add_mul]; omega
  have supp := Nat.mul_le_mul bundle add
  rw [show z*((18*4^60+6)*z^60)=(18*4^60+6)*z^61 by ring] at supp
  have finalSupp := supp.trans (Nat.mul_le_mul cs (raises 61 e61))
  have cell := source.2.2.2.1.trans small
  obtain ⟨ab,sy,tr,ce,ca,ro,te,st⟩ := source
  refine ⟨⟨ab.trans small,sy.trans small,tr.trans small,ce.trans small,ca.trans small,ro.trans small,
    te.trans small,st.trans small⟩,⟨?_,par.trans thin,?_,?_,hw.trans thin,hu.trans thin,hv.trans thin,hg.trans thin⟩⟩
  · exact ⟨cell,bundle.trans thin,markedRoom,uses.trans thin,labels.trans thin,hw.trans thin,vertex,width,finalSupp⟩
  · exact (Nat.pow_le_pow_left hn 2).trans (quadratic.trans simple)
  · exact hn.trans thin

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedSuffix

/-! # Complete materializer input after appending the owned cube vertices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyRAM DiagonalTallyMaterialize

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0434B (reads_ofFn)

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- The allocated descriptor count pays exactly one per cell gadget and weighted copy. -/
theorem cellOperand_count_exact {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cellOperands cs q).length=cs.length*l.gadgets+teamWeighted cs := by
  have end_ := (cells_fold_fields cs q).2.2
  rw [cellEnd_fold,cellEnd] at end_
  omega

theorem ReportAllocation.cellCount (h : ReportAllocation pre post banks l cs q) :
    (cellOperands cs q).length ≤ post.bound.cells*post.bound.gadgets+post.bound.uses := by
  have len : cs.length ≤ post.bound.cells := h.postCells ▸ h.owned_le
  rw [cellOperand_count_exact,h.gadgets]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ len) h.uses

/-- Every five-word descriptor of an owned vertex and every pointer it reaches lies
above the frame's tally pointers, including the slot-82 pointer to literal one. -/
theorem packet_reads_high (f : DiagonalTallyCubeSuffix.Frame)
    (dir trueAddr : ℕ) (ids : Fin f.count → ℕ) (p : ℕ)
    (idLo : dir+45 ≤ f.ids) (zeroLo : dir+45 ≤ f.zeroAddr) (oneLo : dir+45 ≤ trueAddr)
    (rowLo : dir+45 ≤ p) {a : ℕ} (read : operandReads p (f.packetOperands dir trueAddr ids) a) : dir+45 ≤ a := by
  have single {i : Fin f.count} {p' : ℕ} (pp : dir+45 ≤ p')
      (r : operandReads p' [packetOperand f.parameters (f.ids+i.val) f.zeroAddr (dir+82) trueAddr (ids i)] a) :
      dir+45 ≤ a := by
    simp only [operandReads,packetOperand,List.length_cons,List.length_nil,Nat.zero_add,List.mem_singleton,
      exists_eq_left,or_false] at r
    omega
  obtain ⟨i,r⟩ := reads_ofFn p a _ read
  exact single (by omega) r

/-- Read back the cell descriptors and the actual selected vertex IDs in the memory
returned by the native suffix program. Its terminal count fits the fixed alignment
reservation, and none of its source words is a frame pointer rewritten by allocation. -/
theorem ReportAllocation.fullSource {w : ℕ} (h : ReportAllocation pre post banks l cs q)
    (m mt : Memory w) (trueAddr : ℕ) {count : ℕ} (ids : Fin count → ℕ) (vertices : count ≤ post.bound.vertices)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (oneLo : banks.bankStart ≤ trueAddr) (oneHi : trueAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (literalPtr : (m (l.frame+82)).val=trueAddr) (zeroValue : (m l.zeroAddr).val=0)
    (trueValue : (m trueAddr).val=1) (selected : ∀ i : Fin count,(m (post.ids+i.val)).val=ids i)
    (coordFit : ∀ i, l.parameters+ids i<2^w) (wpos : 0<w)
    (image : readings mt=(post.suffixFrame (cellOperands cs q).length count l.zeroAddr l.parameters).image
      l.frame (readings m)) :
    let cells := cellOperands cs q
    let f := post.suffixFrame cells.length count l.zeroAddr l.parameters
    let os := cells++f.packetOperands l.frame trueAddr ids
    DiagonalTallyMaterialize.supplied mt post.fresh post.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ post.bound.operands ∧
      ∀ a, operandReads post.descriptors os a → outsidePointers l.frame a ∧ a≠l.frame+34 := by
  intro cells f os
  have row : q.descriptors=post.descriptors := h.initial ▸ rfl
  have start : f.start=cellEnd cs q := by simp [f,cells,DiagonalTallyCubeSuffix.Frame.start,AfterTasks.suffixFrame,cellEnd,row]
  have old' : DiagonalTallyMaterialize.supplied m f.start f.descriptors cells := by
    rw [start]
    change DiagonalTallyMaterialize.supplied m (cellEnd cs q) post.descriptors (cellOperands cs q)
    rwa [← row]
  have bef := h.frameBefore
  have ext := h.bankBefore
  have limit : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have middle := h.preBefore
  have dst : post.start ≤ f.ids := by
    simp only [f,AfterTasks.suffixFrame,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have ⟨space,sep⟩ := post.suffix_room h.cellCount vertices l.zeroAddr l.parameters
  change f.start+5*count<post.fresh at space
  change f.ids+count<f.start at sep
  have noRead {a : ℕ} (read : operandReads f.descriptors cells a) : banks.bankStart ≤ a :=
    (h.read_extent zeroLo zeroHi (by simpa [f,AfterTasks.suffixFrame,row] using read)).1
  obtain ⟨source,countRead⟩ := f.supplied_after_append m mt l.frame post.fresh trueAddr cells ids image rfl old'
    (fun _ read => by have := noRead read; omega) (by omega) (by omega) sep.le
    (by change l.zeroAddr<f.start; omega) (by omega) (by change l.zeroAddr≠l.frame+35; omega) (by omega)
    literalPtr zeroValue trueValue selected space.le coordFit wpos
  refine ⟨source,?_,?_,?_⟩
  · simpa only [os,List.length_append] using countRead
  · simp only [os,DiagonalTallyCubeSuffix.Frame.packetOperands,List.length_append,List.length_ofFn]
    exact Nat.add_le_add h.cellCount vertices
  · intro a read
    rw [reads_append] at read
    have high : l.frame+45 ≤ a := by
      rcases read with first|packet
      · have := noRead first
        omega
      · apply packet_reads_high f l.frame trueAddr ids (post.descriptors+5*cells.length) (by omega)
          (by change l.frame+45 ≤ l.zeroAddr; omega) (by omega) _ packet
        change l.frame+45 ≤ f.start
        omega
    simp only [outsidePointers]
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeArenaGuardBoot

/-! # Recovering the real padding frame from the native public group prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Padding BorderVNP.Cube.Tally VPVNP.BurstRAM
open LocalRow

/-- The actual public group return supplies the chosen axis, both secondary
bank scalars and the full powers table. Its protected boot words survive
the two subsequent directory writers. These are the pre-transmission inputs
to `Layout.padding_published`. -/
theorem Layout.published_before_writers {w : ℕ} (a : Layout) (pub : Arg → Word w) (f : BroadcastFrame)
    (B : Bootstrap w) (axis : Fin (a.n+1)) {raw : List Bool} {entry final : Memory w}
    {scheduled : ℕ → ℕ} (old : Fin 81 → Word w) (baseFields : B.old=a.extension old)
    (boot : BootPins pub f (B.extension a.header.d a.n a.header.blocks a.b a.h a.s) raw entry)
    (stat : B.stat a.header.d a.n a.header.blocks a.b a.h a.s = a.header)
    (room : a.stop < 2^w) (bankFit : bankWidth a.n a.b a.h a.K a.s < 2^w)
    (low : (pub 0).val+112 ≤ a.header.header)
    {owner : Fin a.header.d → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (scanned : a.ScannerWords (readings pub 0) f.team axis.val owner (readings pub) scheduled rows)
    (prefixWords : ∀ x < a.header.header, scheduled x = readings entry x)
    (controls : ℕ)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val controls axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings final)) :
    Published (arenaPointers a) B pub final f.team axis a.header.d a.header.blocks a.b a.h a.K a.s := by
  obtain ⟨_,_,_,_,_,_,power,gw,gt,ot,op,ph,_⟩ := a.group_order
  have headerLow := a.writer_order.1
  have keep (x : ℕ) (hx : x < a.pairDirectory) : readings final x = scheduled x :=
    (pair.outside x (Or.inl hx)).trans ((a.cellWriter _ controls axis).written_outside scheduled a.cells x
      (Or.inl (hx.trans_le ph)))
  constructor
  · exact (keep (readings pub 0) (by change (pub 0).val < _; omega)).trans scanned.teamID
  · intro j _
    have under : (pub 0).val+31+j.val < a.header.header := by have := j.isLt; omega
    apply Fin.ext
    exact (keep _ (by omega)).trans ((prefixWords _ under).trans (congrArg Fin.val (boot.extension j)))
  · intro j v hv
    rw [baseFields]
    exact arena_literal a old room bankFit j v hv
  · rw [stat]
    exact (keep _ (by omega)).trans scanned.chosen
  · refine ⟨f.dst,readings entry,?_⟩
    intro j hj
    rw [stat]
    obtain ⟨seven,eight⟩ := secondary_banks a.header a.n (selectorWidth a.n a.K a.h) f.dst (readings entry)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (keep _ (by omega)).trans (scanned.setup.blocks.trans seven.symm)
    · have e : j=8 := List.mem_singleton.mp hj
      subst j
      exact (keep _ (by omega)).trans (scanned.setup.bank.trans eight.symm)
  · refine ⟨readings entry,?_⟩
    have val : axis.val ≤ a.n := by have := axis.isLt; omega
    exact (keep (a.powerBase+axis.val) (by omega)).trans
      ((scanned.setup.powers axis.val val).trans (installed_power (readings entry) axis).symm)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end
