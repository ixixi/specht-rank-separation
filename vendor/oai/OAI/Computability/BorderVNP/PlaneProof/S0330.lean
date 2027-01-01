module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0320
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import OAI.Computability.BorderVNP.PlaneProof.S0198
public import OAI.Computability.BorderVNP.PlaneProof.S0300
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0280
public import OAI.Computability.BorderVNP.PlaneProof.S0309

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedSiteEpoch

/-!
# Uniform calibrated geometry on the complete public state

One fixed site schedule works on any public representation of the actual
input and successor networks. The inequalities and final tensor sum use
the same histogram as the representation's program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K]

set_option maxHeartbeats 1600000 in
/-- One calibrated schedule for every admissible enriched-state program,
at every deep enough level, with its actual public terminal motions. -/
theorem exists_enriched_executions (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{u,v} d := by
  let I := Cube D
  obtain ⟨C,hC,setup⟩ := terminal_catalog_minimum
  obtain ⟨L,hL,hgen,final⟩ := setup I (1/4) (by norm_num)
  let A : ℝ := Fintype.card I*C
  obtain ⟨ν,hν,H,hH,cal⟩ := site_calibration (I := I) e hm
  obtain ⟨b,hb,coeff⟩ := cal L A hL.le (mul_nonneg (Nat.cast_nonneg _) hC)
  obtain ⟨h,hh,hs,prepare⟩ := exists_source_path e hm hH hν
  obtain ⟨source,hinit⟩ := prepare b (SiteRoutes.startingSites I L h)
  let path := source.asPath
  obtain ⟨V,hV,segment⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  obtain ⟨a,t,cap,Cout,u,clears,hout,ht,finish⟩ := final V hV
  obtain ⟨weight,hw,E,hE,k0⟩ := coeff hh (fun i => (source.pattern i).bins.Bin)
    (fun i => (source.pattern i).mean) (fun i => ((source.pattern i).motion : ℝ)) Cout
    (fun i => (source.pattern i).mean_nonneg) (fun i => Nat.cast_nonneg _) hout
  obtain ⟨k,⟨hk,round⟩,hk2⟩ := (k0.and (eventually_ge_atTop 2)).exists
  obtain ⟨startFloor,leaves⟩ := path.initial_leaves (L := L) hh
  let floor := max startFloor (∑ i, (source.pattern i).floor)
  let S : SiteSchedule e := ⟨L,hL,hgen,h,hh,hs,H,ν,b,hb,k,hk2,source,hinit,a,t,u,clears,ht,cap,A,Cout,
    floor,weight,hw,E,hE⟩
  refine ⟨S,?_⟩
  intro d hd
  let high := S.high d
  have hhigh : path.threshold a 1 ≤ high := by
    change S.drop + (1 + ∑ i, (source.pattern i).floor) ≤ d+1+S.drop
    have hf : (∑ i, (source.pattern i).floor) ≤ d := (le_max_right ..).trans hd
    omega
  obtain ⟨hstart,_,floors,vol⟩ := path.levels_at_start a high 1 hhigh
  refine ⟨⟨hstart,floors⟩,?_,?_⟩
  · intro P bits input route
    exact leaves (k := k) (bits := bits) weight a high hstart
      (by change startFloor ≤ d+1+S.drop+1; have := (le_max_left startFloor _).trans hd; omega)
      hinit input route
  · intro P fp bits states view F valid measured names flat initial σ hmin
    have canon (i : F.Hist flat) : (F.terminal flat i).canonical :=
      F.terminal_canonical hb (F.saved_canonical (fun j c q => ⟨names.capacity j c q,names.number j c q⟩)
        names.stored) flat i
    have fits (i : F.Hist flat) : FitsCatalog (F.terminal flat i) V (1/4) := by
      let state := (F.system.layer b).state ((F.system.histories b le_rfl (leavesEquiv k (states 0) b flat)).term i)
      change FitsCatalog (view b state) V (1/4)
      intro c
      obtain ⟨act,distinct⟩ := ((view b state).active_iff c.val).mp c.property
      have short := (valid state).short _ act
      exact ⟨short.trans (by change 2*h ≤ 1/4; linarith),
        segment _ _ _ ((valid state).sites _) ((valid state).sites _) distinct short⟩
    have finalData (i : F.Hist flat) :=
      finish (S.finish_level d) (F.terminal flat i) (canon i) (fits i) (σ i) (hmin i)
    choose out origins charges first using finalData
    let depth := path.depth a high
    have maxTile (i : Fin b) : (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ Fintype.card (I → Deck (high+1)) := by
      exact_mod_cast vol (i.val+1)
    obtain ⟨bound,tensor⟩ := round depth view F (Fintype.card (I → Deck (high+1))) (Nat.cast_nonneg _)
      maxTile measured flat initial out
    exact ⟨⟨out,origins,charges,first,bound,tensor⟩⟩

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportBundle

/-! # Executing the complete native kernel for a delivered bottom bundle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyPacketEmit
open DiagonalTallyBits TallySidecar
open Packing.BottomReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0298 (decoded_field)

/-- Chronological write of the packed metadata, the private checker bindings, and the
actual reference and descriptor tables for all copies of the marked positions. -/
def bundleImage {w : ℕ} (m : Memory w) (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (H : ℕ) (ps : List Position) (rel : ℕ → ℕ) : ℕ → ℕ :=
  f.image .unary (Writer.write (readings (outputMemory m g.side (words H ps))) g.dst
    (((g.rows rel ps.length)++[g.zeroRow ps.length]).flatMap CellSparse.Packet.record))

/-- All output cursors of the current bundle, including the private-stack report cursor. -/
structure BundleResult (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (n : ℕ) (r : Reg → ℕ) : Prop where
  /-- Persistent decoded metadata immediately after the count and triples. -/
  packed : r 20=f.side+1+3*n
  /-- Compact external use-report pointer after all marked copies. -/
  external : r 22=f.external+f.nrefs .unary
  /-- Corresponding use cursor inside the private macro assignment. -/
  privateUse : r 24=g.useStart+n*g.copies
  /-- Supplemental checker packet cursor, including the zero-padding row. -/
  supplement : r 28=g.dst+9*n+6
  /-- Number of supplemental records, including the padding record. -/
  supplementCount : r 29=g.previousRows+n+1
  /-- Next five-word operand descriptor. -/
  descriptors : r 30=f.descriptors+5*f.nrows .unary
  /-- Next indirect bit-address vector. -/
  refs : r 31=f.refs+f.nrefs .unary
  /-- Accumulated local operand count. -/
  operands : r 32=f.prior+f.nrows .unary

/-- Exact physical execution on a genuine decoded box, with no table of selected rows
in the common advice. The number of copies affects the operand writer and the lane
strides, while the sidecar is read just once per bottom bundle. -/
theorem bundleKernel_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (p H : ℕ) (ps : List Position) (rel : ℕ → ℕ)
    (load : f.Loaded (readings s)) (lg : g.loaded (.ofWords s m))
    (fit : f.Fits .unary w) (fg : g.Fits w ps.length rel)
    (marks : f.marked=ps.length) (hp : (s 16).val=p) (hh : (s 17).val=H) (hw : H ≤ w)
    (rawRoom : p+(1+3*ps.length)*H<2^w) (sideRoom : g.side+(1+3*ps.length)<2^w)
    (separate : p+(1+3*ps.length)*H ≤ g.side ∨ g.side+(1+3*ps.length) ≤ p)
    (valid : Fits H ps) (raw : WordsAt m p (words H ps))
    (rows : ∀ i (hi : i<ps.length), rel i=ps[i].stagedReportRel)
    (refSep : f.side<f.refs) (descSep : f.side<f.descriptors) :
    ∃ es t mt, Runs pub mac bundleKernel s m es t mt ∧
      traceCost es ≤ TallySidecar.headerSetup.slots+DiagonalTallyBits.ticks 1 H+rowsSetup.slots+
        DiagonalTallyBits.ticks (3*ps.length) H+(28*ps.length+23)+f.cost .unary+advancePacked.slots ∧
      readings mt=bundleImage m f g H ps rel ∧ BundleResult f g ps.length (readings t) := by
  have side : f.side=g.side := load.side.symm.trans lg.1.2.1
  obtain ⟨a,t₁,m₁,r₁,c₁,h₁⟩ := Writer.decode_write_runs pub mac s m g p H ps rel lg fg hp hh hw
    rawRoom sideRoom separate valid raw rows
  have l₁ : f.Loaded (readings t₁) := by
    obtain ⟨a,b,c,d,e,h,i,j,k,l⟩ := load
    constructor <;> first | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans a
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans b
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans c
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans d
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans e
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans h
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans i
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans j
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans k
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans l
  let before := readings (outputMemory m g.side (words H ps))
  let rows' := ((g.rows rel ps.length)++[g.zeroRow ps.length]).flatMap CellSparse.Packet.record
  have out₁ : readings m₁=Writer.write before g.dst rows' := h₁.image
  have len : rows'.length=9*ps.length+6 := by
    simp [rows',List.flatMap_append,g.rows_words_length,Writer.Frame.zeroRow,CellSparse.Packet.record,CellSparse.Packet.port]
  have hdr₁ : (m₁ f.side).val=f.marked := by
    change readings m₁ f.side=_
    rw [out₁,side,Writer.write_outside _ _ _ _ (by rw [len]; have := fg.disjoint; omega),marks]
    have hd := decoded_field m g.side H ps hw valid 0 (by simp [fields])
    simpa [before,readings,fields] using hd
  obtain ⟨b,t₂,m₂,r₂,c₂,h₂,ext,desc,refs,oper⟩ :=
    DiagonalTallyOperandArray.writer_runs f .unary pub mac t₁ m₁ l₁ fit hdr₁
  have img : readings m₂=bundleImage m f g H ps rel := by rw [h₂,out₁]; rfl
  have hdr₂ : (m₂ f.side).val=f.marked := by
    change readings m₂ f.side=_
    rw [h₂,DiagonalTallyOperandArray.Frame.image,written_before _ _ _ descSep,written_before _ _ _ refSep]
    exact hdr₁
  have ptr : (t₂ 20).val=f.side := (congrArg Fin.val (r₂.keepsReg (by decide))).trans l₁.side
  have hs := fit.sideEnd
  have hm := fit.small
  have hwpos : w≠0 := by rintro rfl; simp at hm
  have safe : advancePacked.safeReadOnly w (readings pub) (readings m₂) (readings t₂) := by
    simp [advancePacked,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,ptr,hdr₂,hwpos]; omega
  obtain ⟨c,t₃,r₃,c₃,e₃⟩ := advancePacked.runReadOnly pub mac m₂ t₂ safe
  have pack : readings t₃ 20=f.side+1+3*ps.length := by
    rw [e₃]
    simp [advancePacked,Code.block,Code.evalNat,Function.update,addressOp,readings,ptr,hdr₂,marks]; omega
  refine ⟨_,_,_,r₁.seq (r₂.seq r₃),?_,img,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    omega
  · have keep (j : Reg) (h : advancePacked.keeps j=true) := congrArg Fin.val (r₃.keepsReg h)
    have keep' (j : Reg) (h : (DiagonalTallyOperandArray.writer .unary).keeps j=true) :=
      congrArg Fin.val (r₂.keepsReg h)
    exact ⟨pack,(keep 22 (by decide)).trans ext,
      (keep 24 (by decide)).trans ((keep' 24 (by decide)).trans h₁.useLane),
      (keep 28 (by decide)).trans ((keep' 28 (by decide)).trans h₁.output),
      (keep 29 (by decide)).trans ((keep' 29 (by decide)).trans h₁.count),
      (keep 30 (by decide)).trans desc,(keep 31 (by decide)).trans refs,(keep 32 (by decide)).trans oper⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACellControlEmit

/-! # Emitting both sparse control tables in one ownership branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM Packing.Directory.ISA TypedTaskBuilder
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0310 (pushEval pushSafe)

private def written (z : NatState) (a : ℕ) (rs : List Reg) : NatState :=
  ⟨Function.update z.reg 20 (a+rs.length),putNat z.mem a (rs.map z.reg)⟩

private theorem pushAt_run (pub : Arg → ℕ) (z : NatState) (w : ℕ) (stride base : Reg) (rs : List Reg)
    (one : z.reg 1=1) (hb : base ≠ 20) (hr : ∀ r ∈ rs, r ≠ 20)
    (fit : z.reg base+z.reg stride*z.reg 19+rs.length < 2^w) :
    let a := z.reg base+z.reg stride*z.reg 19
    (pushAt stride base rs).fixedSafe w pub z ∧ (pushAt stride base rs).fixedEval pub z=written z a rs := by
  intro a
  let g : Code := .block [.binary .mul 20 stride 19,.binary .add 20 base 20]
  let u : NatState := ⟨Function.update z.reg 20 a,z.mem⟩
  have first : g.fixedEval pub z=u := by
    simp (config := {decide:=true}) [g,Code.block,Code.fixedEval,Code.evalNat,addressOp,hb,u,a]
  have safe : g.fixedSafe w pub z := by
    simp (config := {decide:=true}) [g,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,hb]
    omega
  change (g.fixedSafe w pub z ∧ (pushWords rs).fixedSafe w pub (g.fixedEval pub z)) ∧
    (pushWords rs).fixedEval pub (g.fixedEval pub z)=_
  rw [first]
  have h1 : u.reg 1=1 := by simp [u,one]
  have ptr : u.reg 20=a := by simp [u]
  have map : rs.map u.reg=rs.map z.reg := by apply List.map_congr_left; intro r h; exact Function.update_of_ne (hr r h) ..
  refine ⟨⟨safe,pushSafe rs pub u w h1 (by rwa [ptr])⟩,?_⟩
  rw [pushEval rs pub u a h1 ptr hr,map]
  simp only [written,u,Function.update_idem]

private abbrev rs6 : List Reg := [22,23,24,25,26,27]
private abbrev rs4 : List Reg := [28,29,30,31]

private def both (l : Layout) (mem : ℕ → ℕ) (i j : ℕ) (z : NatState) : NatState :=
  let a := l.six+6*j
  let b := l.four+4*j
  ⟨Function.update (Function.update z.reg 20 (b+4)) 19 (j+1),
    putNat (putNat z.mem a (l.rowSix mem i)) b (l.rowFour i)⟩

/-- The native branch writes exactly the six and four public fields in their designated spans. -/
private theorem emit_exact (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (w i j : ℕ)
    (z : NatState) (h : l.Gathered mem i j z) (hj : j < l.cells) (fit : l.Room w) :
    emit.fixedSafe w pub z ∧ emit.fixedEval pub z=both l mem i j z := by
  let u := written z (l.six+6*j) rs6
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have jj : z.reg 19=j := h.ready 19 (by decide)
  have six : z.reg 17=l.six := h.ready 17 (by decide)
  have k6 : z.reg 4=6 := h.ready 4 (by decide)
  have x := pushAt_run pub z w 4 17 rs6 one (by decide) (by decide) (by
    rw [six,k6,jj]; change l.six+6*j+6 < 2^w; have := fit.result.2; omega)
  rw [six,k6,jj] at x
  have y4 : u.reg 3=4 := by simpa (config := {decide:=true}) [u,written,Layout.regValue] using h.ready 3 (by decide)
  have yb : u.reg 11=l.four := by simpa (config := {decide:=true}) [u,written,Layout.regValue] using h.ready 11 (by decide)
  have yj : u.reg 19=j := by simpa [u,written] using jj
  have y1 : u.reg 1=1 := by simpa [u,written] using one
  have y := pushAt_run pub u w 3 11 rs4 y1 (by decide) (by decide) (by
    rw [yb,y4,yj]; change l.four+4*j+4 < 2^w; have := fit.result.1; omega)
  rw [yb,y4,yj] at y
  let v := written u (l.four+4*j) rs4
  have finalJ : v.reg 19=j := by simpa [v,written] using yj
  have final1 : v.reg 1=1 := by simpa [v,written] using y1
  have map4 : rs4.map u.reg=l.rowFour i := by simpa (config := {decide:=true}) [rs4,u,written] using h.four
  let a := pushAt 4 17 rs6
  let b := pushAt 3 11 rs4
  change (a.fixedSafe w pub z ∧ b.fixedSafe w pub (a.fixedEval pub z) ∧
    (Code.binary .add 19 19 1).fixedSafe w pub (b.fixedEval pub (a.fixedEval pub z))) ∧
    (Code.binary .add 19 19 1).fixedEval pub (b.fixedEval pub (a.fixedEval pub z))=_
  have ax : a.fixedEval pub z=u := x.2
  have by' : b.fixedEval pub u=v := y.2
  rw [ax,by']
  refine ⟨⟨x.1,y.1,?_⟩,?_⟩
  · change v.reg 19+v.reg 1 < 2^w
    rw [finalJ,final1]; have := fit.result.1; omega
  · simp only [Code.fixedEval,Code.evalNat,addressOp,finalJ,final1]
    change NatState.mk (Function.update (Function.update u.reg 20 (l.four+4*j+rs4.length)) 19 (j+1))
      (putNat u.mem (l.four+4*j) (rs4.map u.reg)) = _
    rw [map4]
    simp only [both,u,written,h.six,Function.update_idem,rs4,List.length_cons,List.length_nil]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedPrivateClock

/-! # Uniform clock of the concrete private machine on genuine sparse cells

The typed compiler, private generator and bytecode execution all use their
measured finite-code bounds. A threshold and stretching exponent are chosen
before the batch, the public directory, the exterior bits and the field values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open Filter TeamScales CellMacro CellMacro.Generator CellSparse CompactMachine VPVNP.BurstRAM

private theorem small_width {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx : x ≤ 1) : width n x ≤ n := by
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by exact_mod_cast hn) hx)
  simpa only [width,Real.rpow_one,Nat.floor_natCast] using h

private theorem compact_digits {n r M E : ℕ} (hr : 1 ≤ r) (hM : M ≤ n) (hE : E ≤ n) :
    (4*(M+E+1)^3).size+1 ≤ 10*(logWidth r n+1) := by
  have le : 4*(M+E+1)^3 ≤ 32*(n+2)^3 := by
    have a := Nat.pow_le_pow_left (show M+E+1 ≤ 2*(n+2) by omega) 3
    rw [mul_pow] at a
    omega
  have h := size_of_polynomial_field le
  have d := size_le_logWidth n r hr
  norm_num [show (32:ℕ).size=6 by decide] at h
  omega

/-- The real typed routine fits both private limits, and its exact path sum equals
the cell contraction, solely from the public format, raw field width and actual
cell size constraints. No execution-clock or compiler-run premise is needed. -/
theorem eventually_private_cell (A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w U : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E →
      c.directory.StaticBounds A M → c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass c.directory ≤ A*(M+1)^2 →
      Packet.RawFields c.directory c.privateWires U → U.size+1 ≤ B*(logWidth r n+1)^j →
      (∀ rec ∈ c.directory.records, (Packet.record rec).length ≤ H) →
      (∀ fs ∈ c.directory.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ c.directory.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
      c.directory.ProfileWidths →
      (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ width n (1/2) ∧
        cellClock w c ≤ n^25 ∧
        ∑ o ∈ choices cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
          o.2.value = c.weight := by
  obtain ⟨K,e,_,_,compile⟩ := CellPrivate.translateClock_physical A T B j 10 1 H R k
  let coeff := K+B+2
  let degree := max j e
  obtain ⟨ω,hω,physical⟩ := eventually_cell_resources A coeff degree
  refine ⟨ω,hω,?_⟩
  filter_upwards [physical,eventually_ge_atTop 1] with n bound hn
  intro r M E w U hr hrω hM hE hw hwn c hext hs hc hrec hrep hmass hraw hU hformat htable hbits hwidth
  let L := logWidth r n+1
  let X := M+E+1
  have hL : 1 ≤ L := by dsimp only [L]; omega
  have hX : 1 ≤ X := by dsimp only [X]; omega
  have bigJ := Nat.pow_le_pow_right hL (show j ≤ degree from le_max_left ..)
  have bigE := Nat.pow_le_pow_right hL (show e ≤ degree from le_max_right ..)
  have cubic := compact_digits hr (hM.trans (small_width hn _ (by norm_num))) (hE.trans (small_width hn _ (by norm_num)))
  have time := compile c.directory c.privateWires M E U (4*X^3) L hL hs hmass hraw hU hc
    (by simpa only [pow_one,X,L] using cubic) hformat htable hbits
  have boundTime : CellPrivate.translateClock c.directory c.privateWires ≤ coeff*X^96*L^degree :=
    time.trans (Nat.mul_le_mul (Nat.mul_le_mul (by dsimp [coeff]; omega)
      (Nat.pow_le_pow_right hX (show 63 ≤ 96 by decide))) bigE)
  have rawWords (v : ℕ) (hv : v ∈ Packet.words c.directory c.privateWires) : v.size ≤ coeff*L^degree := by
    have val := Packet.words_bounded _ _ hraw v hv
    rcases (max_choice 3 U) with eq|eq
    · rw [eq] at val
      have s := Nat.size_le_size val
      have hp : 1 ≤ L^degree := Nat.one_le_pow _ _ hL
      have cmin : 2 ≤ coeff := by dsimp [coeff]; omega
      exact s.trans ((show (3:ℕ).size ≤ coeff by exact cmin).trans (Nat.le_mul_of_pos_right _ hp))
    · rw [eq] at val
      have u : U.size ≤ B*L^j := (Nat.le_succ _).trans hU
      exact (Nat.size_le_size val).trans (u.trans (Nat.mul_le_mul (by dsimp [coeff]; omega) bigJ))
  obtain ⟨q,clock⟩ := bound r M E w hr hrω hM hE hw hwn c hext hs hc hrec hrep hmass rawWords boundTime
  exact ⟨q,clock,cell_value c hw hwidth clock⟩

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskSupplement

/-! # Owned task rows for the actual sidecar-augmented private directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellSparse CellPacket CompactMachine

variable {Site : Type} (l : Layout) (mem : ℕ → ℕ) (p : ℕ → Placed Site)
variable (supp : ℕ → Supplement.Layout) (geom : ℕ → ℕ) (extra : ℕ → List Record)

/-- The actual typed task, after the four reserved descriptors have been patched. -/
noncomputable def augmented (j : ℕ) : TypedBatch.Task :=
  let c := globalCell l mem j
  ⟨Supplement.task (supp c) (l.atCell mem p c) (geom c) (extra c),l.call c⟩

/-- The private macro input includes exactly the genuine supplemental row list. -/
def augmentedInput (c : ℕ) : CellInput :=
  let q := l.atCell mem p c
  ⟨{q.directory with records := q.rows++extra c},q.privateWires,q.external⟩

private theorem supplemented_length (q : Placed Site) (a : Supplement.Layout) (g : ℕ) (xs : List Record) :
    (Supplement.task a q g xs).chunks.length=q.parts.length+3 := by
  simp only [Supplement.task,List.length_append,Supplement.prefixChunks,Packet.Source.chunks_length,
    Supplement.prefixParts,Supplement.tailChunks,List.length_cons,List.length_map,List.length_nil,Placed.parts,
    Packet.Source.plan,List.length_append]

/-- The actual native seven-word task already has the right descriptor range for
the patched packet. The reserve is three descriptors beyond the ordinary plan. -/
theorem augmented_stored {w : ℕ} (room : l.Room mem w) (after : Memory w) (hout : readings after=l.published mem)
    {j : ℕ} (hj : j < l.before mem l.cells) :
    let c := globalCell l mem j
    mem (l.sorted+l.padded+c) < mem (l.sorted+l.padded+(l.stops+c)) →
    mem (l.sorted+l.padded+(l.stops+c))-mem (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3) →
    mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length →
    (augmented l mem p supp geom extra j).Stored after l.tasks j := by
  intro c ord len ext
  apply stored_parameters l mem room after hout hj
  have end' : l.sorted+mem (l.sorted+l.padded+(l.stops+c)) =
      l.sorted+mem (l.sorted+l.padded+c)+1+3*((p c).parts.length+3) := by omega
  change l.row mem c=parameters ⟨Supplement.task (supp c) (l.atCell mem p c) (geom c) (extra c),l.call c⟩
  simp only [Layout.row,parameters,end',ext]
  rw [supplemented_length]
  rfl

/-- After the genuine prepass each owned global call points to the packet for its
augmented directory. Argument shape and its equality with the typed generator input
come from the physical supplemental chunk construction. -/
theorem augmented_placedRows {w n : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hf : CellDispatch.Frame.ofMemory pub after=⟨l.team,l.calls,l.cells⟩)
    (owners : ∀ c < l.cells, readings after (l.call c)=l.owner mem c)
    (cap : ∀ j < l.before mem l.cells, ((augmented l mem p supp geom extra j).cell.burst w).length ≤ TeamScales.width n (1/2)) :
    TypedBatch.PlacedRows pub after (augmented l mem p supp geom extra) (l.before mem l.cells) n
      (augmentedInput l mem p extra) := by
  refine ⟨?_,cap⟩
  rw [hf]
  intro c hc own
  have ha : (CellDispatch.Frame.mk l.team l.calls l.cells).address c=l.call c := by
    simp [CellDispatch.Frame.address,Layout.call,Nat.add_comm,Nat.mul_comm]
  change readings after ((CellDispatch.Frame.mk l.team l.calls l.cells).address c)=l.team at own
  rw [ha,owners c hc] at own
  refine ⟨l.before mem c,l.before_strict mem hc own,?_⟩
  simp only [augmented,global_at l mem hc own,ha,true_and,augmentedInput]
  exact Supplement.payload_eq (supp c) _ (geom c) (extra c)

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleDirectoryStep

/-! # Native execution of one complete cell in the stable bundle directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA RoutingISA.CellPacket
open BottomReports
open BottomReports.Writer (write)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0299 (controlField)

/-- All loop controls, current compact ordinals, and the exact accumulated writes. -/
structure Scan (l : Layout) (g : ℕ → List BundleHeader) (m₀ : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  cells : z.reg 31 = l.cells
  payload : z.reg 32 = l.payload
  left : z.reg 33 = l.rank
  right : z.reg 34 = l.stopRank
  ranges : z.reg 35 = l.ranges+2*i
  dest : z.reg 36 = l.output
  six : z.reg 37 = 6
  cell : z.reg 38 = i
  first : z.reg 39 = «prefix» g i
  cursor : z.reg 52 = l.output+6*«prefix» g i
  one : z.reg 63 = 1
  mem : z.mem = l.image g m₀ i

set_option maxRecDepth 4000 in
/-- Setup reads the real published frame and the four pointed-to controls. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (g : ℕ → List BundleHeader) {width : ℕ}
    (loaded : l.loaded (pub 0).val (readings m)) (fit : l.Fits w width) :
    BoundedRun pub mac setup s m setup.slots (Scan l g (readings m) 0) := by
  obtain ⟨hf,hc,hn,hb,hr,ho,hp,hi⟩ := loaded
  have hframe := fit.frameEnd
  have hcontrol := fit.controlEnd
  have hmarkers := fit.markers
  have hbound := fit.rankEnd
  have hw : w ≠ 0 := by rintro rfl; simp at hframe
  let z := NatState.ofWords s m
  have zmem : z.mem = readings m := rfl
  have zero : readings pub 0 = l.frame := hf
  have safe : setup.fixedSafe w (readings pub) z := by
    simp [setup,controlField,readFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOp,addressOpFits,Function.update,zero,zmem,hc,hn,hb,hi,hw]
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change Scan l g (readings m) 0 (setup.fixedEval (readings pub) z)
  constructor <;>
    simp [setup,controlField,readFrame,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      Function.update,zero,zmem,hc,hn,hb,hr,ho,hp,hi,Layout.image,Layout.stopRank,Nat.add_assoc]

/-- Execute the live marker reads, the exact scalar copy, and both ordinal stores. -/
theorem cell_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (g : ℕ → List BundleHeader) (m₀ : ℕ → ℕ)
    {width i : ℕ} (fit : l.Fits w width) (secs : l.Sections g width m₀)
    (total : «prefix» g l.cells = l.bundles) (hi : i < l.cells) (h : Scan l g m₀ i (.ofWords s m)) :
    BoundedRun pub mac cellStep s m (15+5*(cellWords g i).length) (Scan l g m₀ (i+1)) := by
  let lo := l.start m₀ i
  let last := l.stop m₀ i
  let d := l.output+6*«prefix» g i
  let xs := cellWords g i
  let z := NatState.ofWords s m
  have hwidth : xs.length = 6*(g i).length := fields_length _
  have hend : lo+xs.length = last := secs.extent i hi
  have bounds := secs.rankBound i hi
  have hmax := prefix_mono g (show i+1 ≤ l.cells from hi)
  rw [total,prefix_succ] at hmax
  have hmark := fit.markers
  have hrend := fit.rankEnd
  have hpend := fit.payloadEnd
  have hout := fit.outputEnd
  have hrange := fit.rangesEnd
  have rankRead (a : ℕ) (ha : l.rank ≤ a) (hb : a < l.rank+width) : z.mem a = m₀ a := by
    have hr := apart_word fit.rangesRank ha hb
    have hd := apart_word fit.outputRank ha hb
    rw [show z.mem = _ from h.mem]
    exact l.image_outside g m₀ i a (by omega) (by omega)
  have ra : z.mem (l.rank+i) = m₀ (l.rank+i) := rankRead _ (by omega) (by omega)
  have rb : z.mem (l.stopRank+i) = m₀ (l.stopRank+i) := rankRead _ (by unfold Layout.stopRank; omega)
    (by unfold Layout.stopRank; omega)
  have hlast : last < 2^w := by dsimp [last,Layout.stop]; omega
  have hd : d+xs.length < 2^w := by dsimp [d]; omega
  have hleft : z.reg 33 = l.rank := h.left
  have hright : z.reg 34 = l.stopRank := h.right
  have hpay : z.reg 32 = l.payload := h.payload
  have hcell : z.reg 38 = i := h.cell
  have hone : z.reg 63 = 1 := h.one
  have hsafe : openSection.fixedSafe w (readings pub) z := by
    simp [openSection,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,
      addressOpFits,Function.update,hleft,hright,hpay,hcell,hone,ra,rb]
    unfold Layout.stopRank at *; omega
  obtain ⟨a,t,mt,step,ca,he⟩ := openSection.runFixed pub mac s m hsafe
  change NatState.ofWords t mt = openSection.fixedEval (readings pub) z at he
  have tm : readings mt = z.mem := congrArg NatState.mem he
  have regs (j : Reg) (j40 : j ≠ 40) (j41 : j ≠ 41) (j50 : j ≠ 50) (j51 : j ≠ 51) :
      readings t j = z.reg j := by
    exact congrArg Fin.val (step.keepsReg (by simp [openSection,Code.block,Code.keeps,j40,j41,j50,j51]))
  have ts : readings t 50 = lo := by
    change (NatState.ofWords t mt).reg 50 = lo
    simpa [openSection,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,
      lo,Layout.start,hleft,hcell,hpay,hone,ra] using congrFun (congrArg NatState.reg he) 50
  have te : readings t 51 = last := by
    change (NatState.ofWords t mt).reg 51 = last
    simpa [openSection,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,
      last,Layout.stop,hright,hcell,hpay,rb] using congrFun (congrArg NatState.reg he) 51
  have td : readings t 52 = d := (regs 52 (by decide) (by decide) (by decide) (by decide)).trans h.cursor
  have tu : readings t 63 = 1 := (regs 63 (by decide) (by decide) (by decide) (by decide)).trans h.one
  have stored : WordsAt (readings mt) lo xs := by
    intro j
    have ha : l.payload ≤ lo+j.val := by dsimp [lo,Layout.start]; omega
    have hb : lo+j.val < l.payload+width := by have := j.isLt; dsimp [last,Layout.stop] at hend; omega
    have hr := apart_word fit.rangesPayload ha hb
    have hd' := apart_word fit.outputPayload ha hb
    rw [tm,show z.mem = _ from h.mem,l.image_outside _ _ _ _ (by omega) (by omega)]
    exact secs.words i hi j
  have sep : lo+xs.length ≤ d ∨ d+xs.length ≤ lo := by
    have hsep := fit.outputPayload
    dsimp [apart] at hsep
    dsimp [lo,Layout.start,d]
    dsimp [last,lo,Layout.start,Layout.stop] at hend
    omega
  obtain ⟨b,u,mu,copy,cb,_,ud,um⟩ := copy_runs pub mac t mt lo d xs ts (te.trans hend.symm) td tu stored sep hd
  let y := NatState.ofWords u mu
  have ur (r : Reg) (h40 : r ≠ 40) (h41 : r ≠ 41) (h50 : r ≠ 50) (h51 : r ≠ 51)
      (h52 : r ≠ 52) (h53 : r ≠ 53) : y.reg r = z.reg r :=
    (congrArg Fin.val (copy_keeps copy r h50 h52 h53)).trans (regs r h40 h41 h50 h51)
  have u35 : y.reg 35 = l.ranges+2*i := (ur 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ranges
  have u36 : y.reg 36 = l.output := (ur 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.dest
  have u37 : y.reg 37 = 6 := (ur 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.six
  have u38 : y.reg 38 = i := (ur 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.cell
  have u39 : y.reg 39 = «prefix» g i := (ur 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.first
  have u63 : y.reg 63 = 1 := (ur 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.one
  have u52 : y.reg 52 = l.output+6*«prefix» g (i+1) := by
    change (NatState.ofWords u mu).reg 52 = _
    rw [ud,hwidth,prefix_succ,Nat.mul_add]; dsimp [d]; omega
  have mem : y.mem = write (l.image g m₀ i) d xs := um.trans (by rw [tm,show z.mem = _ from h.mem])
  have closeSafe : closeSection.fixedSafe w (readings pub) y := by
    simp [closeSection,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      addressOp,addressOpFits,Function.update,u35,u36,u37,u38,u52,u63]
    omega
  obtain ⟨c,v,mv,close,cc,ve⟩ := closeSection.runFixed pub mac u mu closeSafe
  refine ⟨_,v,mv,step.seq (copy.seq close),?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    change traceCost a ≤ 7 at ca
    change traceCost c ≤ 7 at cc
    change traceCost b ≤ 5*(cellWords g i).length+1 at cb
    omega
  · rw [ve]
    change Scan l g m₀ (i+1) (closeSection.fixedEval (readings pub) y)
    have regKeep (r : Reg) (hr : r.val ≤ 34) : y.reg r = z.reg r :=
      ur r (by rintro rfl; contradiction) (by rintro rfl; contradiction) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    have regs31 := (regKeep 31 (by decide)).trans h.cells
    have regs32 := (regKeep 32 (by decide)).trans h.payload
    have regs33 := (regKeep 33 (by decide)).trans h.left
    have regs34 := (regKeep 34 (by decide)).trans h.right
    constructor <;>
      simp [closeSection,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
        regs31,regs32,regs33,regs34,u35,u36,u37,u38,u39,u63,u52,Nat.mul_succ,Nat.add_assoc,
        Layout.image,write,mem,d,xs]

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedEnriched

/-! # The physical site epoch on the complete assigned state

The circuit and the geometry use one enriched program on the very same
subdivided leaves. Its terminal index identifies the full saved state and
the final physical site motion on that state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget)

/-- A site-to-site execution of the actual named program, from the installed
subdivisions through the chosen physical motion of each terminal histogram. -/
structure EnrichedExecution where
  /-- Complete public state on each installed subdivision. -/
  flat : Fin (S.fanIn^S.rounds) → A 0
  /-- Genuine geometric subdivision of its given site network. -/
  initialSites : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = input i
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  originalPotential : ∀ i, (initialSites i).routes.potential S.weight = (route i).potential S.weight
  /-- Actual terminal motion chosen on each stored pin vector. -/
  selected : F.Hist flat → Cube D → Fin S.motions
  minimum : ∀ q, S.Minimizes (F.terminal flat q) (selected q)
  /-- Physical return value of this same execution. -/
  output : EnrichedOutput F flat initialSites selected

namespace EnrichedExecution

variable {F input route} (run : EnrichedExecution F input route)

/-- Public number of an actual enriched terminal histogram. -/
noncomputable def enum := (Fintype.equivFin (F.Hist run.flat)).symm

/-- The returned site expansion on the supplied valued inputs. Its term
numbering enumerates the full enriched history, including all multiplicities. -/
noncomputable def expansion : SiteExpansion (outputDepth := d+1) S.positiveFanIn input route S.weight S.error where
  terms := Fintype.card (F.Hist run.flat)
  pack q := flattenPack S.rounds (F.terminal run.flat (run.enum q)).pack
  routes q := (run.output.out (run.enum q)).routes.flatten
  tensor x := by
    have h := run.output.tensor x
    rw [funext run.originalPack] at h
    exact h.trans (run.enum.sum_comp (fun i => (flattenPack S.rounds (F.terminal run.flat i).pack).tensor x)).symm
  bound q := by
    have h := run.output.bound (run.enum q)
    rwa [funext run.originalPotential] at h

/-- The exact branch count fields, with no conversion through another machine's
choice type. -/
noncomputable def word {w : ℕ → ℕ} (room : F.Fits w) (q : F.Hist run.flat) :=
  flatWord (F.codec room) run.flat q

/-- An accepted branch specifies one actual enriched histogram. -/
theorem word_injective {w : ℕ → ℕ} (room : F.Fits w) : Function.Injective (run.word room) :=
  flatWord_injective (F.codec room) run.flat

variable {w : ℕ → ℕ} (room : F.Fits w) {W : ℕ → Type} [∀ i, Fintype (W i)]
    (rep : Represents A W) (step : Steps S.fanIn S.rounds W
      (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w))
    (ok : LocalCorrect (F.codec room) rep step) {X V : Type} [Fintype X] [Fintype V]
    (pre : Frame X (Fin (S.fanIn^S.rounds) × W 0)) (post : Frame (X ⊕ W S.rounds) V)
    (x : X → Bool) (start : ∀ i, rep 0 (fun j => pre.eval x (i,j)) (run.flat i))

/-- The exact enriched root, including its assigned words, before final site routing. -/
noncomputable abbrev root (q : F.Hist run.flat) := (flatChoice F.system run.flat).term q

include ok start in
/-- The validity output tests exactly the physical histograms of this execution.
On their true words the inner circuit represents the entire stored state. -/
theorem checked (g : Slot S.fanIn
    (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w) S.rounds → Bool) :
    ((wrappedEpoch pre step post).eval (Sum.elim x g) (.inr ()) = true ↔ ∃ q, g = run.word room q) ∧
      ∀ q, g = run.word room q →
        rep S.rounds (fun j => (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inl j)) (run.root q) := by
  rw [wrappedEpoch_flag]
  exact flatEpoch_correct (F.codec room) rep step ok run.flat (fun i j => pre.eval x (i,j)) start g

include ok start in
/-- The actual post-frame receives this very root's stored pin assignment.
Its output therefore describes the corresponding flattened pack and site routes. -/
theorem correct
    (result : (V → Bool) → (p : Pack D (Fin (S.fanIn^S.rounds) × P) (fun z => bits z.2) K) →
      SiteRoutes p (Cube D) (d+1) S.budget → Prop)
    (finish : ∀ q z, rep S.rounds z (run.root q) →
      result (post.eval (Sum.elim x z)) (flattenPack S.rounds (F.terminal run.flat q).pack) (run.output.out q).routes.flatten)
    (g : Slot S.fanIn
      (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w) S.rounds → Bool) :
    let f := wrappedEpoch pre step post
    (f.eval (Sum.elim x g) (.inr ()) = true ↔ ∃ q, g = run.word room q) ∧
    ∀ q, g = run.word room q → result (fun j => f.eval (Sum.elim x g) (.inl j))
      (flattenPack S.rounds (F.terminal run.flat q).pack) (run.output.out q).routes.flatten := by
  intro f
  obtain ⟨guard,stored⟩ := run.checked room rep step ok pre post x start g
  refine ⟨guard,fun q hq => ?_⟩
  rw [show (fun j => f.eval (Sum.elim x g) (.inl j)) = _ from wrappedEpoch_state pre step post x g]
  exact finish q _ (stored q hq)

end EnrichedExecution
end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSelectedOperands

/-! # Physical old-cable operands of the same selected geometric successor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- The common stage is chosen using only the physical child tables. It
works for every word tuple on those same tables. -/
def OperandNodeReads {lev d copies V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ}
    (O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w)
    (level : lev+1=d+2*src.word) (hk : 0<copies)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool)
    (f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
      (Result src.bins e d src.word copies V E seeds w)) : Prop :=
  let old := parallelName site
  let slot := parallelName row
  let physSeed := (seedLevel level).trans seed
  let hole := nextDummy e (raw child) slot (parallelDummy dummy) physSeed
  ∃ (L : Labels src.bins (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) src.word)
    (g : src.bins.DensePlacement child L ω slot m),
    let s := src.bins.densePlacedStep child L ω slot g
    src.bins.SampleDeviation child L ω hk src.motion ∧
    Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) ∧
    O.OnStage e s old slot physSeed x ∧
    ∀ z : Words (Seed src.bins lev) e.count w → Bool,
      let y := f.eval (Sum.elim x z)
      (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
        (s.directory e old physSeed.toEmbedding hole hist).dense.Reads (src.bins.successorSites src.word e)
          (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) (y ∘ Sum.inl)

omit [NeZero D] [Field K] in
private theorem parallel_width {copies prior W : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin copies → PlacedPack D P bits K (Cube D) prior) (cap : ∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) :
    (∑ c, (raw child).layout.width c) ≤ copies*W := by
  change (∑ c : Σ i, (child i).pack.layout.Edge, (child c.1).pack.layout.width c.2) ≤ _
  rw [Fintype.sum_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => cap i)

set_option maxHeartbeats 2100000 in
/-- Compile a complete measured combining node. All constants precede its
level, fan-in, name capacities, port type and count width. The same selected
dense receipt covers every accepted profile from this input. -/
theorem selectedOperands_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0<P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d copies : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1=d+2*src.word) (hk : 0<copies) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ copies W ≤ w →
        copies*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        Nat.clog 2 (widthMultiplier e*(copies*W)+1) ≤ w →
        ∃ O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w,
        ∃ f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word copies V E seeds w),
          O.keyBits = operandBits D src.bins.Bin lev ∧ O.frame.size ≤ f.size ∧
          (∀ T l, copies*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+copies*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound copies V E w (Fintype.card Data) (Fintype.card src.bins.types) q
              (lev+1) src.word vol T +
              ((1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card src.bins.Bin)*(2*Fintype.card src.bins.Bin+1)+1) +
                seeds*((sitePattern (n := src.word) src.bins).bins+90*q*(d+2*src.word+1)) +
                (copies*V+copies*E+seeds+1)*F*l^s)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            OperandNodeReads src O level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,cost,hP,select⟩ := selectedFront_frames src.bins src.compiled
  obtain ⟨C,p,F,s,build⟩ := backend_table_frames src.bins e hm src.word
  refine ⟨P₀,cut,cost,C,p,F,s,hP,?_⟩
  intro P bits lev d copies hd hr level hk hc Data instData V E seeds W w field seed vol q den fit run fitV hn hs he wfits
  obtain ⟨front,fs,fr⟩ := select lev d copies (src.floor_pos.trans_le hd) hr level hk hc V E W w field den fit run fitV
  obtain ⟨pf,back,pfs,exposes,bs,br⟩ := build (P := P) (bits := bits) d lev copies V E seeds w hr level Data field seed hn hs he
  let O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w :=
    ⟨NumericTable src.bins Data d src.word copies V E w,inferInstance,numericWidth src.bins d src.word,
      pf.subst front,numericPins src.bins d src.word copies V E w level field,numericColumns src.bins Data d src.word copies V E w,
      numericCode src.bins level,CanonicalPlacement.perm (fun t : src.bins.types => t.val.radius) src.bins.chart⟩
  let node := (back.subst (withWords front)).select Sum.inr
  refine ⟨O,node,?_,?_,?_,?_⟩
  · change numericWidth src.bins d src.word = operandBits D src.bins.Bin lev
    unfold numericWidth operandBits
    rw [level]
  · change (pf.subst front).size ≤ node.size
    simpa only [node,Frame.select_size,Frame.subst_size,withWords_size] using Nat.add_le_add_left pfs front.size
  · intro T l hE hW hD hL hG
    rw [show node.size=front.size+back.size by simp [node,withWords_size]]
    exact Nat.add_le_add (fs T hE hW) (bs l hD hL hG)
  intro child site row dummy x good present ready cap
  obtain ⟨occ,old,cls,L,ω,occTrue,saved,labels,dev,sampled⟩ :=
    fr child site row dummy x present ready (fun i => (good i).short) (fun i => (good i).midpoint) cap
  obtain ⟨stage,⟨receipt⟩⟩ := src.run_selected lev hd hk child good L ω (parallelName row) dev
  let trace := receipt.trace
  have certified (z : Words (Seed src.bins lev) e.count w → Bool) := br child site row dummy occ old cls L ω occTrue saved labels (copies*W) (parallel_width child cap)
    wfits trace.geometry trace.moved trace.chart trace.project z
  refine ⟨L,ω,trace.geometry,dev,⟨trace.realizes ▸ receipt⟩,⟨rfl,nextDummy e (raw child) (parallelName row) (parallelDummy dummy) ((seedLevel level).trans seed),?_⟩,?_⟩
  · have z0 := fun _ : Words (Seed src.bins lev) e.count w => false
    have old := (certified z0).1
    rw [exposes] at old
    change Ready e _ _ _ _ _ _ _ _ _ _ ((pf.subst front).eval x)
    have join : (pf.subst front).eval x = pf.eval (front.eval x) := funext fun j => Frame.subst_eval pf front x j
    rw [join,sampled]
    exact old
  · intro z
    have hx : node.eval (Sum.elim x z) = back.eval (Sum.elim (front.eval x) z) ∘ Sum.inr := by
      funext j
      simp only [node,Frame.select_eval,Frame.subst_eval,withWords_eval,Function.comp_apply]
    rw [hx,sampled]
    exact (certified z).2

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySubdivisionBatch

/-! # Subdivided child directories at the input of a normalized epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

/-- The actual directory which the first checked stage reads at an epoch boundary. -/
noncomputable def initialDirectory {d : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) (hh : 0<h) :
    Directory (r.initialPlacedPack hh) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges :=
  ⟨(row.siteRoutes r h).site,(row.siteRoutes r h).edge,stripeDummy p r row dummy⟩

/-- A static epoch input runs one copy of the concrete site-route subdivision for each child.
Every measured physical child supplies the exact charged/present directory expected by the
normalized shortening kernel. -/
theorem subdivision_batch (hh : 0<h) :
    ∃ C e : ℕ, ∀ (d copies : ℕ) (s : Shape) (w : ℕ), (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w →
      ∃ f : Frame (Fin copies × Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w)
          (Fin copies × (Fin (s.subdivide ⌈L/h⌉₊).edges ⊕
            Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges w w)),
        f.size ≤ 1 + copies*(300*(s.sites+2*s.edges+1)*
          (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
          1 + (s.subdivide ⌈L/h⌉₊).sites*C*(d+2)^e + (s.subdivide ⌈L/h⌉₊).edges*(2+3*w)*8) ∧
        ∀ {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (i : Fin copies) (p : Pack D P bits K)
          (r : SiteRoutes p (Cube D) d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) x,
          Ready enum p r row dummy (fun j => x (i,j)) →
          (initialDirectory p r row dummy hh).Reads (SiteRoutes.startingSites (Cube D) L h)
            (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) (fun j => f.eval x (i,j)) := by
  obtain ⟨C,e,rows⟩ := subdivision_frame (L := L) enum hh
  refine ⟨C,e,?_⟩
  intro d copies s w fit
  obtain ⟨one,hs,he⟩ := rows d s w fit
  let next := s.subdivide ⌈L/h⌉₊
  let X := Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w
  let Y := Fin next.edges ⊕ Raw (SiteFields D q d L h) next.sites next.edges w w
  let cell (i : Fin copies) := one.subst (Frame.initial (fun j : X => (i,j)))
  obtain ⟨all,ha,ea⟩ := exists_parallelFrames (out := fun _ : Fin copies => Y) cell
  let f := all.select (fun j : Fin copies × Y => ⟨j.1,j.2⟩)
  refine ⟨f,?_,?_⟩
  · have hv := ha.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun (i : Fin copies) _ =>
        show (cell i).size ≤ _ by simpa [cell] using hs)) 1)
    simpa [f] using hv
  · intro P K _ bits i p r row dummy x ready
    have hx : (Frame.initial (fun j : X => (i,j))).eval x = fun j => x (i,j) := funext fun _ => by simp
    have ev : (fun j => f.eval x (i,j)) = one.eval (fun j => x (i,j)) := by
      funext j
      simp [f,ea,cell,hx]
    rw [ev]
    obtain ⟨geometry,present⟩ := he p r row dummy _ ready
    exact ⟨geometry,present⟩

/-- The routed input used by a normalized execution is the same original network and the
same integral move data passed to the public subdivision. Only its depth index is transported. -/
theorem actual_initial {D d j : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (pack : init.pack=p) (routes : HEq init.routes r) : HEq z (r.initialPlacedPack hh) := by
  subst d
  subst p
  have eq := eq_of_heq routes
  subst r
  exact heq_of_eq init.realizes

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end
