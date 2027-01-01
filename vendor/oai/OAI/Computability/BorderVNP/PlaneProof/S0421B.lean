module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0415
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0075
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0413
public import OAI.Computability.BorderVNP.PlaneProof.S0317

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeArenaGeometryRate

/-! # Polynomial word bounds for the actual cube header following geometry

The source scalars determine the secondary address and the declaration cap.
Bounding these derived quantities uses the geometry allocation and the actual
partition of padded bits into full packet incidences and singleton slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical CubeHeaderInstall

variable {ι : Type*} {scale : ι → ℕ}

/-- Both summands of the declaration cap are bounded by the ordered product
label pairs and their public padding widths. -/
theorem declarationCap_le (n d blocks b h s : ℕ) :
    declarationCap n d blocks b h s ≤
      (blocks*(d^(n+1))^2)*(h*s)+(d^(n+1))^2*(blocks*(h*b)) := by
  have packets := packet_count n d blocks 1
  simp only [padded,Nat.mul_one] at packets
  have packetBound := (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) n)).trans packets
  have slots := Fintype.card_congr (splitSlot n d blocks (h*b))
  rw [Fintype.card_sum] at slots
  have singles : Fintype.card (SingleSlot n d blocks (h*b)) ≤ (d^(n+1))^2*(blocks*(h*b)) := calc
    _ ≤ Fintype.card (Slot n d blocks (h*b)) := (Nat.le_add_left _ _).trans_eq slots.symm
    _ = _ := by simp [Slot,Label,pow_two]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ packetBound) singles

/-- With the template fixed, the complete declaration cap grows polynomially
in the alphabet and the number of padded blocks. -/
theorem declarationCap_poly {d blocks : ι → ℕ} (n b h s : ℕ)
    (symbols : Poly scale d) (padding : Poly scale blocks) :
    Poly scale (fun i => declarationCap n (d i) (blocks i) b h s) := by
  have z := (symbols.pow (n+1)).pow 2
  exact (((padding.mul z).mul (Poly.const (h*s))).add
    (z.mul (padding.mul (Poly.const (h*b))))).mono (fun _ => declarationCap_le ..)

/-- The native arena size for the header actually installed at the geometry
sentinel is bounded by polynomials in the public length parameters. -/
theorem geometryArena_poly (n b h K s : ℕ)
    (fresh profile gates outputs width word d blocks cells cables rows teams stride : ι → ℕ)
    (hf : Poly scale fresh) (hp : Poly scale profile) (hg : Poly scale gates)
    (ho : Poly scale outputs) (hw : Poly scale width) (hword : Poly scale word)
    (hd : Poly scale d) (hb : Poly scale blocks) (hc : Poly scale cells)
    (hwire : Poly scale cables) (hr : Poly scale rows) (ht : Poly scale teams)
    (hs : Poly scale stride) :
    Poly scale (fun i =>
      (⟨geometryInputs (fresh i) (profile i) (gates i) (outputs i) (width i) (word i)
          (d i) n (blocks i) b h s,n,b,h,K,s,cells i,cables i,rows i,teams i,stride i⟩ : Layout).stop) := by
  apply LengthBounds.arena
  refine ⟨?_,hd,Poly.const (n+1),hb,declarationCap_poly n b h s hd hb,hc,hwire,hr,ht,hs⟩
  have base := ((Poly.const 8).add ((Poly.const 4).mul hg)).add ((Poly.const 2).mul hp)
  have output := ho.mul (hw.add (Poly.const 1))
  have workspace := (base.add output).mul (hword.add (Poly.const 2))
  exact (hf.add workspace).mono (fun _ => GeometryAdvice.Allocation.stop_le ..)

/-- The hardware word occurring in the geometry allocation is itself a
polynomially bounded scalar for every fixed logarithmic power. -/
theorem scheduleWord_poly (order batch : ι → ℕ) (E : ℕ) :
    Poly (fun i => batch i*order i) (fun i => (TeamScales.logWidth (batch i) (order i))^E) := by
  apply Poly.pow
  refine ⟨2,fun i => ?_⟩
  change TeamScales.logWidth (batch i) (order i) ≤ (batch i*order i+2)^2
  rw [Shortening.PublicCapacity.public_logWidth]
  have le : Nat.clog 2 (2*order i*batch i) ≤ 2*order i*batch i :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    _ ≤ 2*order i*batch i := le
    _ = 2*(batch i*order i) := by ring
    _ ≤ (batch i*order i+2)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- Polynomially bounded words fit the selected logarithmic-power machine
simultaneously for every admissible instance of a sufficiently large length. -/
theorem Poly.eventually_word (order batch value : ι → ℕ) (E : ℕ)
    (space : Poly (fun i => batch i*order i) value) :
    ∃ N : ℕ, ∀ i, N ≤ order i → 1 ≤ batch i →
      value i < 2^((TeamScales.logWidth (batch i) (order i))^(E+2)) := by
  obtain ⟨e,he⟩ := space
  obtain ⟨N,word⟩ := Filter.eventually_atTop.mp (Diagonal.eventually_polynomial_words (2^e) e E)
  refine ⟨N,fun i orderLarge batchPos => ?_⟩
  have bound := Nat.pow_le_pow_left (show batch i*order i+2 ≤ 2*(batch i*order i+1) by omega) e
  rw [mul_pow] at bound
  exact ((he i).trans bound).trans_lt (word _ orderLarge _ batchPos)

/-- A single threshold works for every admissible geometric arena, including
multiple choices of geometry or batch at the same input length. -/
theorem eventually_geometry_word (order batch : ι → ℕ) (L : ι → Layout) (E : ℕ)
    (space : Poly (fun i => batch i*order i) (fun i => (L i).stop)) :
    ∃ N : ℕ, ∀ i, N ≤ order i → 1 ≤ batch i →
      (L i).stop < 2^((TeamScales.logWidth (batch i) (order i))^(E+2)) :=
  space.eventually_word order batch _ E

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeSelectedSize

/-! # The actual padded cube dimensions in the arena word estimate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical

/-- A singleton comes from one ordered pair of labels and one padded bit.
Restricting to pairs which share a symbol can only reduce this cardinality. -/
theorem singleSlots_le (n d blocks bc : ℕ) : Fintype.card (SingleSlot n d blocks bc) ≤ padded n d blocks bc := by
  classical
  have sub := Fintype.card_subtype_le
    (fun p : Label (n+1) d × Label (n+1) d ↦ ¬∀ i, p.1 i ≠ p.2 i)
  have q := Nat.mul_le_mul_right (blocks*bc) sub
  simpa only [SingleSlot,Fintype.card_prod,Fintype.card_fin,Label,Fintype.card_fun,padded,pow_two,
    Nat.mul_comm (blocks*bc)] using q

/-- The declaration cap written in the physical header is bounded in terms
of the actual block count and label alphabet. -/
theorem declaration_le (n d blocks b h s : ℕ) :
    declarationCap n d blocks b h s ≤
      blocks*(d^(n+1))^2*(h*s) + blocks*(h*b)*(d^(n+1))^2 := by
  have count := packet_count n d blocks 1
  have p : Fintype.card (Packet n d blocks) ≤ blocks*(d^(n+1))^2 := by
    simpa only [padded,Nat.mul_one] using (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^n*1)).trans count
  exact Nat.add_le_add (Nat.mul_le_mul_right (h*s) p) (singleSlots_le n d blocks (h*b))

/-- The selected uniform block count is at most four times the integral
exterior-volume budget. This applies before the summand and profile are chosen. -/
theorem blocksFor_le_four (traffic bc Z : ℕ) :
    blocksFor (traffic:ℝ) bc Z ≤ 4*traffic := by
  unfold blocksFor
  apply Nat.ceil_le.mpr
  push_cast
  by_cases h : bc*Z^2=0
  · have zero : (bc:ℝ)*(Z:ℝ)^2=0 := by exact_mod_cast h
    rw [zero,div_zero]
    positivity
  · have pos : 0 < ((bc*Z^2:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero h
    have one : 1 ≤ ((bc*Z^2:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero h
    push_cast at pos one
    apply (div_le_iff₀ pos).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one (show 0 ≤ 4*(traffic:ℝ) by positivity)

variable {ι : Type*} {scale : ι → ℕ}

/-- The geometry allocator supplies the base; the selected square arrays,
declared cap and packet/singleton dimensions need no independent room oracle. -/
theorem selected_arena (base symbols traffic cells cables maxRows teams stride profile : ι → ℕ)
    (n b h K s : ℕ) (addr : Poly scale base) (d : Poly scale symbols) (V : Poly scale traffic)
    (cc : Poly scale cells) (ce : Poly scale cables) (cap : Poly scale maxRows)
    (R : Poly scale teams) (str : Poly scale stride) :
    let B := fun i ↦ blocksFor (traffic i : ℝ) (h*b) ((symbols i)^(n+1))
    let stat := fun i ↦ (⟨base i,symbols i,n+1,B i,profile i,declarationCap n (symbols i) (B i) b h s⟩ :
      CubeHeaderInstall.Inputs)
    Poly scale (fun i ↦ (⟨stat i,n,b,h,K,s,cells i,cables i,maxRows i,teams i,stride i⟩ : Layout).stop) := by
  intro B stat
  have hB : Poly scale B := ((Poly.const 4).mul V).mono (fun i ↦ blocksFor_le_four ..)
  have z := (d.pow (n+1)).pow 2
  have caps : Poly scale (fun i ↦ declarationCap n (symbols i) (B i) b h s) :=
    (((hB.mul z).mul (Poly.const (h*s))).add ((hB.mul (Poly.const (h*b))).mul z)).mono
      (fun i ↦ declaration_le ..)
  exact LengthBounds.arena stat cells cables maxRows teams stride
    ⟨addr,d,Poly.const _,hB,caps,cc,ce,cap,R,str⟩ n b h K s

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportRanges

/-! # Cursor advances and occupied physical intervals of report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports

/-- The number of compact packed source scalars in a list of genuine original bundles. -/
def packedWords (bs : List ReportBundle) := (bs.map fun b => 1+3*b.positions.length).sum

/-- Scalar length of the emitted supplemental checker rows for these genuine bundles. -/
def supplementWords (bs : List ReportBundle) := (bs.map fun b => 9*b.positions.length+6).sum

/-- Both cursor increments count actual emitted scalar words. -/
theorem bundle_fold_fields (bs : List ReportBundle) (q : LocalReportCursor) :
    let e := bs.foldl LocalReportCursor.advance q
    e.packed=q.packed+packedWords bs ∧ e.refs=q.refs+weightedCopies bs ∧
      e.descriptors=q.descriptors+5*weightedCopies bs ∧ e.supplement=q.supplement+supplementWords bs := by
  induction bs generalizing q with
  | nil => simp [packedWords,weightedCopies,supplementWords]
  | cons b bs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨p,r,d,s⟩ := ih (q.advance b)
    simp only [LocalReportCursor.advance,ReportCursor.afterBundle] at p r d s
    simp only [packedWords,weightedCopies,supplementWords,List.map_cons,List.sum_cons,Nat.mul_add]
    simp only [LocalReportCursor.advance,ReportCursor.afterBundle] at ⊢
    simp only [packedWords,weightedCopies,supplementWords] at p r d s
    omega

/-- Global streams after the count writer and every original bundle of one cell. -/
theorem cell_after_fields {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).packed=q.packed+packedWords c.bundles ∧
    (c.after q).refs=q.refs+l.gadgets*l.countWidth+weightedCopies c.bundles ∧
    (c.after q).descriptors=q.descriptors+5*(l.gadgets+weightedCopies c.bundles) := by
  obtain ⟨p,r,d,_⟩ := bundle_fold_fields c.bundles (c.localStart q)
  rw [← c.global_end q]
  exact ⟨p,r,by simpa [ReportCell.localEnd,ReportCell.localStart,ReportCursor.afterCounts,Nat.mul_add,Nat.add_assoc] using d⟩

/-- Total compact source-word stream of the selected team. -/
def teamPacked {l : ReportLayout} (cs : List (ReportCell l)) := (cs.map fun c => packedWords c.bundles).sum

/-- The actual terminal global cursors, including the fixed count block for every owned cell. -/
theorem cells_fold_fields {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    let e := cs.foldl (fun a c => c.after a) q
    e.packed=q.packed+teamPacked cs ∧ e.refs=q.refs+cs.length*(l.gadgets*l.countWidth)+teamWeighted cs ∧
      e.descriptors=q.descriptors+5*(cs.length*l.gadgets+teamWeighted cs) := by
  induction cs generalizing q with
  | nil => simp [teamPacked,teamWeighted]
  | cons c cs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨p,r,d⟩ := ih (c.after q)
    obtain ⟨cp,cr,cd⟩ := cell_after_fields c q
    simp only [teamPacked,teamWeighted,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add]
    simp only [teamPacked,teamWeighted,Nat.mul_add] at p r d
    rw [Nat.mul_add] at cd
    omega

/-- Half-open containment of the entire store block, allowing zero-word arrays. -/
def ReportWrite.within (s : ReportWrite) (a b : ℕ) := a ≤ s.address ∧ s.address+s.data.length ≤ b

private theorem row_length (b : ReportBundle) (q : LocalReportCursor) :
    ((b.rows q).flatMap CellSparse.Packet.record).length=9*b.positions.length+6 := by
  rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
  simp [Writer.Frame.zeroRow,
    CellSparse.Packet.record,CellSparse.Packet.port]

/-- The four physical output streams over a contiguous sequence of original bundles. -/
def bundleRange (q e : LocalReportCursor) (s : ReportWrite) :=
  s.within q.packed e.packed ∨ s.within q.refs e.refs ∨
    s.within q.descriptors e.descriptors ∨ s.within q.supplement e.supplement

theorem bundle_write_range (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (s : ReportWrite) (hs : s∈b.writes l q) : bundleRange q (q.advance b) s := by
  simp only [ReportBundle.writes,operandWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|(rfl|rfl)
  · exact Or.inl ⟨le_rfl,by simp [LocalReportCursor.advance,ReportCursor.afterBundle,TallySidecar.fields_length]; omega⟩
  · exact Or.inr (Or.inr (Or.inr ⟨le_rfl,by rw [row_length]; change q.supplement+(9*b.positions.length+6) ≤ q.supplement+9*b.positions.length+6; omega⟩))
  · exact Or.inr (Or.inl ⟨le_rfl,by simp [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrefs,
      LocalReportCursor.advance,ReportCursor.afterBundle,ReportBundle.useCount]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨le_rfl,by simp [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
      LocalReportCursor.advance,ReportCursor.afterBundle,ReportBundle.useCount]⟩))

theorem bundleWrites_range (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor)
    (s : ReportWrite) (hs : s∈bundleWrites l bs q) :
    bundleRange q (bs.foldl LocalReportCursor.advance q) s := by
  induction bs generalizing q with
  | nil => simp [bundleWrites] at hs
  | cons b bs ih =>
    rw [bundleWrites,List.mem_append] at hs
    simp only [List.foldl_cons]
    obtain ⟨p,r,d,a⟩ := bundle_fold_fields bs (q.advance b)
    rcases hs with hb|ht
    · have h := bundle_write_range b l q s hb
      unfold bundleRange ReportWrite.within at h ⊢
      omega
    · have h := ih (q.advance b) ht
      unfold bundleRange ReportWrite.within at h ⊢
      have hp : q.packed ≤ (q.advance b).packed := by change _ ≤ q.packed+1+3*b.positions.length; omega
      have hr : q.refs ≤ (q.advance b).refs := Nat.le_add_right ..
      have hd : q.descriptors ≤ (q.advance b).descriptors := Nat.le_add_right ..
      have ha : q.supplement ≤ (q.advance b).supplement := by change _ ≤ q.supplement+9*b.positions.length+6; omega
      omega

/-- The three globally contiguous output streams shared by all cells of one owner. -/
def cursorRange (q e : ReportCursor) (s : ReportWrite) :=
  s.within q.packed e.packed ∨ s.within q.refs e.refs ∨ s.within q.descriptors e.descriptors

/-- All other stores lie in the true global cell's supplemental rows, counter pair,
width word or freshly guessed tail of the receiving bank. -/
def cellRange {l : ReportLayout} (c : ReportCell l) (s : ReportWrite) :=
  let a := l.supplement+c.number*l.supplementStride
  s.within a (a+supplementWords c.bundles) ∨ s.within (l.counters+2*c.number) (l.counters+2*c.number+2) ∨
    s.within (l.tailWidths+c.number) (l.tailWidths+c.number+1) ∨
    s.within (c.external+c.supplied) (c.external+c.supplied+c.tailWidth)

theorem cell_write_range {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (s : ReportWrite) (hs : s∈c.writes q) : cursorRange q (c.after q) s ∨ cellRange c s := by
  obtain ⟨p,r,d⟩ := cell_after_fields c q
  simp only [ReportCell.writes,List.mem_append] at hs
  rcases hs with (hc|hb)|hf
  · simp only [operandWrites,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> left
    · apply Or.inr; apply Or.inl
      simp [ReportWrite.within,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,r]
    · apply Or.inr; apply Or.inr
      simp [ReportWrite.within,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrows,d,Nat.mul_add]
  · have h := bundleWrites_range l c.bundles (c.localStart q) s hb
    obtain ⟨_,_,_,a⟩ := bundle_fold_fields c.bundles (c.localStart q)
    change bundleRange (c.localStart q) (c.localEnd q) s at h
    change (c.localEnd q).supplement=(c.localStart q).supplement+supplementWords c.bundles at a
    simp only [bundleRange,c.global_end q,ReportCell.localStart,ReportCursor.afterCounts,a] at h
    unfold cursorRange cellRange ReportWrite.within at *
    omega
  · right
    simp only [ReportCell.finalWrites,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> simp [cellRange,ReportWrite.within,c.bits_length]

/-- Each store from the whole chronological preparation belongs to an actual owned
cell or to one of the three persistent arrays between its initial and final cursors. -/
theorem cellWrites_range {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    cursorRange q (cs.foldl (fun a c => c.after a) q) s ∨ ∃ c∈cs, cellRange c s := by
  induction cs generalizing q with
  | nil => simp [cellWrites] at hs
  | cons c cs ih =>
    simp only [cellWrites,List.mem_append] at hs
    simp only [List.foldl_cons]
    obtain ⟨p,r,d⟩ := cell_after_fields c q
    obtain ⟨ep,er,ed⟩ := cells_fold_fields cs (c.after q)
    rcases hs with hc|ht
    · rcases cell_write_range c q s hc with h|h
      · left; unfold cursorRange ReportWrite.within at h ⊢; omega
      · exact Or.inr ⟨c,List.mem_cons_self,h⟩
    · rcases ih (c.after q) ht with h|⟨v,hv,h⟩
      · left; unfold cursorRange ReportWrite.within at h ⊢; omega
      · exact Or.inr ⟨v,.tail _ hv,h⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportOperandSource

/-! # Reading the source fields and absolute pointer arrays of actual report operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

/-- Read a block after the full native write history. -/
def present {w : ℕ} (m : Memory w) (s : ReportWrite) := CellPacket.WordsAt (readings m) s.address s.data

/-- The genuine output segments give every pointer that the operand materializer probes. -/
theorem arraysAt_of_present {w : ℕ} (m : Memory w) (f : Frame) (k : Kind)
    (read : ∀ s∈operandWrites f k,present m s) : f.ArraysAt k (readings m) := by
  have refs := read ⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩ (by simp [operandWrites])
  have desc := read ⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩ (by simp [operandWrites])
  constructor
  · intro i hi
    simpa using desc ⟨i,by simpa using hi⟩
  · intro i hi
    simpa using refs ⟨i,by simpa using hi⟩

private theorem source_fields (ps : List Position) (i : ℕ) :
    (ps.flatMap Position.fields)[3*i]?=(ps[i]?).map Position.parameter ∧
    (ps.flatMap Position.fields)[3*i+1]?=(ps[i]?).map Position.place := by
  induction ps generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i => simpa [Position.fields,Nat.mul_succ,Nat.add_assoc] using ih i

/-- Real packed scalar positions read the immutable parameter name and exponent place of each
specific clone. The bounds also handle bundles with no copies without any division probe. -/
theorem ReportBundle.sourceWords {w : ℕ} (b : ReportBundle) (q : ReportCursor) (m : Memory w)
    (stored : present m ⟨q.packed,fields b.positions⟩) (i : Fin b.useCount) :
    let a := q.packed+3*(i.val/b.header.copies)+1
    (m a).val=(b.source i).parameter ∧ (m (a+1)).val=(b.source i).place := by
  have hi := i.isLt
  change i.val<b.positions.length*b.header.copies at hi
  have hb : 0<b.header.copies := by
    by_contra! hz
    have e : b.header.copies=0 := by omega
    simp [e] at hi
  let j := i.val/b.header.copies
  have hj : j<b.positions.length := (Nat.div_lt_iff_lt_mul hb).mpr hi
  have h0 : 3*j+1<(fields b.positions).length := by rw [fields_length]; omega
  have h1 : 3*j+1+1<(fields b.positions).length := by rw [fields_length]; omega
  have a0 := stored ⟨3*j+1,h0⟩
  have a1 := stored ⟨3*j+1+1,h1⟩
  have src := source_fields b.positions j
  have f0 : (fields b.positions)[3*j+1]?=some (b.source i).parameter := by
    simpa [fields,source,List.getElem?_eq_getElem hj,j] using src.1
  have f1 : (fields b.positions)[3*j+1+1]?=some (b.source i).place := by
    simpa [fields,source,List.getElem?_eq_getElem hj,j] using src.2
  simp only [List.getElem?_eq_getElem h0,List.getElem?_eq_getElem h1,Option.some.injEq] at f0 f1
  change (m (q.packed+3*j+1)).val=_ ∧ (m (q.packed+3*j+1+1)).val=_
  constructor
  · simpa only [readings,Nat.add_assoc] using a0.trans f0
  · simpa only [readings,Nat.add_assoc] using a1.trans f1

/-- Every five-word descriptor is available to the native materializer at its actual position. -/
def residents {w : ℕ} (m : Memory w) : ℕ → List Operand → Prop
  | _,[] => True
  | p,o::os => o.resident m p ∧ residents m (p+5) os

/-- Concatenation preserves the five-word physical stride. -/
theorem residents_append {w : ℕ} (m : Memory w) (p : ℕ) (xs ys : List Operand)
    (hx : residents m p xs) (hy : residents m (p+5*xs.length) ys) : residents m p (xs++ys) := by
  induction xs generalizing p with
  | nil => simpa using hy
  | cons x xs ih =>
    exact ⟨hx.1,ih (p+5) hx.2 (by simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hy)⟩

/-- Per-ordinal physical reads imply readiness of the whole finite block. -/
theorem residents_ofFn {w n : ℕ} (m : Memory w) (p : ℕ) (os : Fin n → Operand)
    (each : ∀ i, (os i).resident m (p+5*i.val)) : residents m p (List.ofFn os) := by
  induction n generalizing p with
  | zero => simp [residents]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using each 0,ih (p+5) (fun i => os i.succ) ?_⟩
    intro i
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using each i.succ

/-- From actual operand reads, only address ranges and ordinary arithmetic bounds remain
to obtain the verified materializer's full source condition. -/
theorem supplied_of_residents {w : ℕ} (m : Memory w) (p limit : ℕ) (os : List Operand)
    (inputs : residents m p os) (room : p+5*os.length ≤ limit)
    (bounds : ∀ o∈os, o.before limit ∧ o.fits w) : supplied m limit p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    simp only [List.length_cons,Nat.mul_succ] at room
    have head := bounds o List.mem_cons_self
    exact ⟨by omega,head.1,inputs.1,head.2,ih (p+5) inputs.2 (by omega)
      (fun x hx => bounds x (.tail _ hx))⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportBitsRead

/-! # Absolute readback and uniqueness of the compact report choice bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord

/-- Each physical raw bit in a list occupies one ordinary word. -/
def literalBitsAt (m : ℕ → ℕ) (p : ℕ) (bs : List Bool) := CellPacket.WordsAt m p (bs.map Bool.toNat)

/-- Read a list of bundles in the same order as the actual use report tail. -/
def useBitsAt (m : ℕ → ℕ) : ℕ → List ReportBundle → Prop
  | _,[] => True
  | p,b::bs => (∀ i : Fin b.useCount,m (p+i.val)=(b.uses i).toNat) ∧
    useBitsAt m (p+b.useCount) bs

private theorem ofFn_bits {n : ℕ} (m : ℕ → ℕ) (p : ℕ) (f : Fin n → Bool)
    (h : literalBitsAt m p (List.ofFn f)) (i : Fin n) : m (p+i.val)=(f i).toNat := by
  simpa using h ⟨i.val,by simp⟩

private theorem count_bits {u H : ℕ} (m : ℕ → ℕ) (p : ℕ) (f : Fin u → Fin H → Bool)
    (h : literalBitsAt m p (List.ofFn fun g => List.ofFn (f g)).flatten) :
    ∀ g j, m (p+g.val*H+j.val)=(f g j).toNat := by
  induction u generalizing p with
  | zero => exact fun g => g.elim0
  | succ u ih =>
    rw [literalBitsAt,List.ofFn_succ,List.flatten_cons,List.map_append] at h
    intro g
    refine Fin.cases ?_ (fun i j => ?_) g
    · intro j
      simpa using ofFn_bits m p (f 0) h.left j
    · have hr : literalBitsAt m (p+H) (List.ofFn fun g => List.ofFn (f g.succ)).flatten := by
        simpa only [literalBitsAt,List.length_map,List.length_ofFn] using h.right
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (p+H) (fun g => f g.succ) hr i j

private theorem use_bits (m : ℕ → ℕ) (p : ℕ) (bs : List ReportBundle)
    (h : literalBitsAt m p (bs.flatMap fun b => List.ofFn b.uses)) : useBitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [literalBitsAt,List.flatMap_cons,List.map_append] at h
    exact ⟨ofFn_bits m p b.uses h.left,ih (p+b.useCount) (by
      simpa only [literalBitsAt,List.length_map,List.length_ofFn,ReportBundle.useCount] using h.right)⟩

/-- Any later memory retaining the genuine contiguous choice words supplies the checked
gadget fields and exactly one use bit per represented marked copy. -/
theorem ReportCell.readBits {l : ReportLayout} (c : ReportCell l) (m : ℕ → ℕ)
    (h : literalBitsAt m (c.external+c.supplied) c.bits) :
    (∀ g j, m (c.external+c.supplied+g.val*l.countWidth+j.val)=(c.counts g j).toNat) ∧
    useBitsAt m (c.external+c.supplied+l.gadgets*l.countWidth) c.bundles := by
  rw [literalBitsAt,bits,List.map_append] at h
  refine ⟨count_bits _ _ _ h.left,use_bits _ _ _ ?_⟩
  simpa [literalBitsAt,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const] using h.right

/-- Checking a fixed-width gadget multiplicity forces every physically guessed digit of it. -/
theorem countBits_unique {n : ℕ} (a b : Fin n → Bool)
    (h : value (List.ofFn a)=value (List.ofFn b)) : a=b :=
  List.ofFn_injective (eq_of_length_value (by simp) h)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
