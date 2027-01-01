module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0235
public import OAI.Computability.BorderVNP.PlaneProof.S0236
public import OAI.Computability.BorderVNP.PlaneProof.S0198
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0207
public import OAI.Computability.BorderVNP.PlaneProof.S0181
public import OAI.Computability.BorderVNP.PlaneProof.S0231
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0199
public import OAI.Computability.BorderVNP.PlaneProof.S0190
public import OAI.Computability.BorderVNP.PlaneProof.S0222

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellLocalSweep

/-! # Preparing short per-factor packets during the private site scan

The sweep parameters are computed before its box traversal. Each box materializes its
start, base, stride, factor count and copy count, and retains its one-copy factor list.
A factor invocation then receives only the block header, its own ordinal and its own table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0236 (sweep_eq_sequence)

/-- Sweep parameters, starting occurrence and a single resolved box. -/
abbrev BlockArg := Params × ℕ × BoxBlock

/-- Materialized block header, copy count and its one-copy list of factors. -/
abbrev BlockData := (Params × BlockFields) × (ℕ × List Factor)

/-- Encode the sweep parameters, starting occurrence and box for a single visit. -/
abbrev blockArgCode := prodCode paramsCode (prodCode Nat.bits blockCode)
/-- Encode the parameters and materialized block fields together with the copy count and
the factor list for one copy. -/
abbrev blockDataCode := prodCode (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))

/-- Compute the fields shared across the factors of one repeated box. -/
def prepare (b : BlockArg) : BlockData :=
  ((b.1,b.2.1,b.2.2.base,b.2.2.stride,b.2.2.factors.length),b.2.2.copies,b.2.2.factors)

/-- Actual procedure reading a box and computing its factor count once before the factor loop. -/
noncomputable def prepareBlock : Procedure blockArgCode blockDataCode prepare := by
  let p := Procedure.first paramsCode (prodCode Nat.bits blockCode)
  let tail := Procedure.second paramsCode (prodCode Nat.bits blockCode)
  let start := (Procedure.first Nat.bits blockCode).comp tail
  let box := (Procedure.second Nat.bits blockCode).comp tail
  let fs := blockFactors.comp box
  let count := (Procedure.listLength Typed.factor (.truth [] [])).comp fs
  let fields := start.pair ((blockBase.comp box).pair ((blockStride.comp box).pair count))
  exact (p.pair fields).pair ((blockCopies.comp box).pair fs)

/-- Project one short factor packet from an indexed traversal of the stored one-copy list. -/
noncomputable def itemPacket : Procedure (prodCode blockDataCode (prodCode Nat.bits Typed.factor)) code
    (fun x => (x.1.1,x.2)) := by
  let owner := Procedure.first blockDataCode (prodCode Nat.bits Typed.factor)
  let ctx := (Procedure.first (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))).comp owner
  exact ctx.pair (Procedure.second blockDataCode (prodCode Nat.bits Typed.factor))

/-- The precise command tree printed from prepared scalar fields and the list of factors. -/
def blockTree (mode : Pass) (b : BlockData) : Stmt :=
  .loop (.lit b.2.1) (sequence (b.2.2.zipIdx.map (fun fj =>
    body mode b.1.1 fj.1 (index (b.1,fj.2,fj.1) 0) (offset (b.1,fj.2,fj.1) 0) (.index 0))))

/-- Print one loop header and each stored factor's one-copy body. -/
noncomputable def blockPrinter (mode : Pass) : Statement blockDataCode (blockTree mode) := by
  let t := Procedure.second (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))
  let copies := (Procedure.first Nat.bits (listCode Typed.factor)).comp t
  let fs := (Procedure.second Nat.bits (listCode Typed.factor)).comp t
  let row := (printer mode).comp itemPacket
  let cmds := sequenceMapIdx (f := fun (b : BlockData) j f => body mode b.1.1 f
    (index (b.1,j,f) 0) (offset (b.1,j,f) 0) (.index 0)) (.truth [] []) fs row
  exact loopStmt (litAddr copies) cmds

/-- The prepared box printer emits precisely its original sparse fragment. -/
noncomputable def fragment (mode : Pass) : Statement blockArgCode (fun b =>
    b.2.2.fragment b.2.1 (body mode b.1)) := by
  have eq (b : BlockArg) : blockTree mode (prepare b) = b.2.2.fragment b.2.1 (body mode b.1) := rfl
  exact ((blockPrinter mode).comp prepareBlock).congrFun (fun x => congrArg (CellMacro.Generator.serialized 8) (eq x))

/-- Native box visit input. Its first part is the already prepared sweep parameter tuple. -/
abbrev SweepInput := Params × Directory

/-- Encode the fixed sweep parameters and the directory to traverse. -/
abbrev sweepCode := prodCode paramsCode Typed.directory
/-- Extend a sweep input with the index and contents of the box being visited. -/
abbrev visitCode := prodCode sweepCode (prodCode Nat.bits blockCode)

/-- Find the globally correct start of this particular block and transfer its local tuple. -/
noncomputable def visitPacket : Procedure visitCode blockArgCode (fun x =>
    (x.1.1,(((x.1.2.blocks).take x.2.1).map fun b => b.copies*b.factors.length).sum,x.2.2)) := by
  let owner := Procedure.first sweepCode (prodCode Nat.bits blockCode)
  let item := Procedure.second sweepCode (prodCode Nat.bits blockCode)
  let p := (Procedure.first paramsCode Typed.directory).comp owner
  let d := (Procedure.second paramsCode Typed.directory).comp owner
  let i := (Procedure.first Nat.bits blockCode).comp item
  let b := (Procedure.second Nat.bits blockCode).comp item
  let start := getBlockStart.comp (d.pair i)
  exact p.pair (start.pair b)

/-- Mathematical visit addressed by an indexed box row. -/
def visitTree (mode : Pass) (x : SweepInput) (j : ℕ) (b : BoxBlock) : Stmt :=
  b.fragment (((x.2.blocks.take j).map fun t => t.copies*t.factors.length).sum) (body mode x.1)

/-- Prepare and run this particular visited box. -/
noncomputable def visitStmt (mode : Pass) : Statement visitCode (fun x => visitTree mode x.1 x.2.1 x.2.2) :=
  ((fragment mode).comp visitPacket).congrFun (fun _ => rfl)

private theorem visit_sequence (mode : Pass) (x : SweepInput) :
    sequence (x.2.blocks.zipIdx.map (fun bj => visitTree mode x bj.2 bj.1)) =
      sweep (body mode x.1) x.2.blocks 0 := by
  rw [sweep_eq_sequence,List.mapIdx_eq_zipIdx_map]
  simp only [Nat.zero_add,visitTree]

/-- Sweep the boxes in public order, with fixed precomputed sweep parameters. -/
noncomputable def sweepPrinter (mode : Pass) : Statement sweepCode (fun x => sweep (body mode x.1) x.2.blocks 0) := by
  let blocks := getBlocks.comp (Procedure.second paramsCode Typed.directory)
  let out := sequenceMapIdx (f := visitTree mode) (⟨0,0,0,[]⟩ : BoxBlock) blocks (visitStmt mode)
  exact out.congrFun (fun x => congrArg (CellMacro.Generator.serialized 8) (visit_sequence mode x))

/-- Prepare parameters once from the caller and run the fixed local-packet sweep. -/
noncomputable def sweepStmt {α : Type} {ea : α → List Bool} {dir : α → Directory} {ps : α → Params}
    (mode : Pass) (hd : Procedure ea Typed.directory dir) (hp : Procedure ea paramsCode ps) :
    Statement ea (fun x => sweep (body mode (ps x)) (dir x).blocks 0) :=
  (sweepPrinter mode).comp (hp.pair hd)

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalFactorLength

/-! # Binary input length and native clock for a single private factor

The local factor call quotes the sweep parameters, the four block fields, the ordinal,
and the actual factor. Its input length is linear in the scalar count and the largest
binary width, including the stored gadget identifiers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0198 (list_length_le port_length_le)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0212 (factor_length_le)

private theorem naturals_width (xs : List ℕ) {U : ℕ} (h : ∀ x ∈ xs, x ≤ U) :
    (Typed.naturals xs).length ≤ xs.length*(2*U.size+2)+1 :=
  list_length_le Nat.bits xs U.size fun x hx => by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (h x hx)

private theorem booleans_width (xs : List Bool) :
    (Typed.booleans xs).length ≤ xs.length*4+1 :=
  list_length_le Procedure.boolCode xs 1 (fun _ _ => le_rfl)

/-- The typed encoding of a factor scales with its transported scalar count,
including every stored gadget ID. -/
theorem typed_factor_length (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 32*(factor f).length*(U.size+1) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨_,hw⟩,_⟩ := hf
    have w := naturals_width ws hw
    have r := booleans_width rs
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil,List.length_map]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | gadget ws rs =>
    obtain ⟨⟨_,hw⟩,hr⟩ := hf
    have w := naturals_width ws hw
    have r := naturals_width rs hr
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | unary i p =>
    obtain ⟨⟨_,hi,hp⟩,_⟩ := hf
    have h := Nat.size_le_size hi
    have hp' := port_length_le p hp
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      Nat.size_eq_bits_len]
    change _ ≤ 32*5*(U.size+1)
    omega

/-- The same typed factor size charged to its one-copy table mass. -/
theorem typed_factor_length_of_mass (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 160*f.staticMass*(U.size+1) := by
  exact (typed_factor_length f hf).trans (by
    calc 32*(factor f).length*(U.size+1) ≤ 32*(5*f.staticMass)*(U.size+1) :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (factor_length_le f))
         _ = _ := by ring)

/-- A fixed bound for both matrix dimensions bounds the raw one-factor packet. -/
theorem factor_words_of_tableBound (f : Factor) {A : ℕ} (ht : f.TableBound A) :
    (factor f).length ≤ 5*(A+1) := by
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs =>
    obtain ⟨hw,hr⟩ := ht
    simp only [factor,vector,List.length_cons,List.length_append,List.length_nil,List.length_map]
    omega
  | unary i p => change 5 ≤ 5*(A+1); omega

namespace Emit.Local

/-- The three sweep parameters, four block fields and factor ordinal fit in the numeric bound. -/
def ScalarFields (x : Input) (U : ℕ) : Prop :=
  x.1.1.1 ≤ U ∧ x.1.1.2.1 ≤ U ∧ x.1.1.2.2 ≤ U ∧
  x.1.2.1 ≤ U ∧ x.1.2.2.1 ≤ U ∧ x.1.2.2.2.1 ≤ U ∧ x.1.2.2.2.2 ≤ U ∧ x.2.1 ≤ U

/-- Exact local tuple length, with a separator allowance, is bounded by the table
dimension and maximum binary scalar width. -/
theorem code_length (x : Input) {A U : ℕ} (hs : ScalarFields x U)
    (hf : FactorFields x.2.2 U) (ht : x.2.2.TableBound A) :
    (code x).length+1 ≤ 512*(A+1)*(U.size+1) := by
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈⟩ := hs
  have h := (typed_factor_length x.2.2 hf).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 32 (factor_words_of_tableBound x.2.2 ht)))
  simp only [code,paramsCode,fieldsCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [h,Nat.size_le_size s₁,Nat.size_le_size s₂,Nat.size_le_size s₃,
    Nat.size_le_size s₄,Nat.size_le_size s₅,Nat.size_le_size s₆,Nat.size_le_size s₇,
    Nat.size_le_size s₈,Nat.zero_le (A*U.size),Nat.zero_le A,Nat.zero_le U.size]

/-- The native printer depends polynomially on the actual binary scalar width.
This applies also to marker IDs whose numerical values exceed a polynomial
in the input order. -/
theorem printer_meter_fields_width (mode : Pass) (A : ℕ) :
    ∃ C j : ℕ, ∀ (x : Input) (U : ℕ),
      ScalarFields x U → FactorFields x.2.2 U → x.2.2.TableBound A →
      (printer mode).meter x ≤ C*(U.size+1)^j := by
  obtain ⟨C,j,hm⟩ := printer_meter mode
  refine ⟨C*(512*(A+1))^j,j,fun x U hs hf ht => ?_⟩
  exact (hm x).trans (by
    calc C*((code x).length+1)^j ≤ C*(512*(A+1)*(U.size+1))^j :=
           Nat.mul_le_mul_left C (Nat.pow_le_pow_left (code_length x hs hf ht) j)
         _ = _ := by rw [mul_pow,Nat.mul_assoc])

/-- A polynomial bound on field widths suffices for one native local factor,
irrespective of the numerical values represented by the marker words. -/
theorem printer_meter_width_scale (mode : Pass) (A B k : ℕ) :
    ∃ C j : ℕ, ∀ (x : Input) (U L : ℕ), U.size+1 ≤ B*(L+1)^k →
      ScalarFields x U → FactorFields x.2.2 U → x.2.2.TableBound A →
      (printer mode).meter x ≤ C*(L+1)^j := by
  obtain ⟨C,j,h⟩ := printer_meter_fields_width mode A
  refine ⟨C*B^j,k*j,fun x U L hscale hs hf ht => ?_⟩
  exact (h x U hs hf ht).trans (by
    calc C*(U.size+1)^j ≤ C*(B*(L+1)^k)^j :=
           Nat.mul_le_mul_left C (Nat.pow_le_pow_left hscale j)
         _ = _ := by rw [mul_pow,pow_mul,Nat.mul_assoc])

/-- A fixed-dimensional local table with polynomially bounded scalar values
takes only polynomial time in the binary size of the order to print on its
actual native stack program. -/
theorem printer_meter_polynomial_fields (mode : Pass) (A B k : ℕ) :
    ∃ C j : ℕ, ∀ (n U : ℕ) (x : Input), U ≤ B*(n+2)^k →
      ScalarFields x U → FactorFields x.2.2 U → x.2.2.TableBound A →
      (printer mode).meter x ≤ C*(n.size+1)^j := by
  obtain ⟨C,j,h⟩ := printer_meter_width_scale mode A (B.size+k+1) 1
  refine ⟨C,j,fun n U x hu hs hf ht => h x U n.size ?_ hs hf ht⟩
  have hwidth := CellMacro.Generator.size_of_polynomial_field hu
  simp only [pow_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hwidth ⊢
  omega

end Emit.Local
end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellRecordEmitCost

/-! # Actual native cost of constructing every public wiring descriptor

The native compiler counts stored boxes once. Its common mapping environment
is this one scalar, so the possibly high-degree profile procedure only sees
one fixed-dictionary record with binary addresses. The degree in the length
of the complete directory is at most ten.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The emitted leaf's input consists of one count followed by one actual record. -/
def RowInputs (D : Directory) (H : ℕ) : Prop :=
  ∀ r ∈ D.records, (prodCode Nat.bits Typed.record (D.boxes.length,r)).length ≤ H

/-- A raw per-record field count and the maximum binary integer width control
the small words submitted to the isolated compiler. -/
theorem rowInputs_of_fields (D : Directory) (p : ℕ) {U B : ℕ} (h : RawFields D p U)
    (hrows : ∀ r ∈ D.records, (Packet.record r).length ≤ B) :
    RowInputs D ((64*B+3)*(U.size+1)) := by
  intro r hr
  have := typed_record_length_of_field_count D p h hrows r hr
  have := Nat.size_le_size h.lengths.1
  simp only [prodCode,pairBits_length,Nat.size_eq_bits_len]
  rw [Nat.add_mul]
  omega

/-- The pointwise clock uses the input length for one record separately from
the encoded size of the complete directory. -/
noncomputable def recordScale (D : Directory) (H : ℕ) :=
  (Typed.directory D).length + H + smallGuard.bound.eval H + 4

private theorem directory_lengths (D : Directory) :
    (boxesCode D.boxes).length + (recordsCode D.records).length ≤ (Typed.directory D).length := by
  simp only [Typed.directory,prodCode,pairBits_length,boxesCode,recordsCode]
  omega

private theorem map_envelope (X : ℕ) (hx : 1 ≤ X) :
    X*(X+(4*X)^9+(6*X^2)^2+1) ≤ 300000*X^10 := by
  have h2 := Nat.pow_le_pow_right (show 0<X by omega) (show 2 ≤ 10 by decide)
  have h5 := Nat.pow_le_pow_right (show 0<X by omega) (show 5 ≤ 10 by decide)
  have h1 := Nat.pow_le_pow_right (show 0<X by omega) (show 1 ≤ 10 by decide)
  nlinarith only [h2,h5,h1,Nat.zero_le (X^10)]

/-- Actual runtime of the complete fixed public-record serializer at its real directory
and bounded per-record inputs, with a degree-ten dependence on total metadata length. -/
theorem getRecordGuards_cost : ∃ K : ℕ, ∀ D H, RowInputs D H →
    getRecordGuards.cost D ≤ K*(recordScale D H)^10 := by
  let mapper := Procedure.listMapWith (f := fun n r => CellMacro.Generator.serialized 8 (countedGuard n r))
    (.box 0 0 0 0) [] smallGuard
  let gather := getBoxCount.pair getRecords
  let J := Procedure.listJoinWords.bound.eval 1
  let G := gather.bound.eval 1
  obtain ⟨K,hK⟩ := Procedure.cost_listMapWith Nat.bits Typed.record id (.box 0 0 0 0) []
  refine ⟨300000*K+16*J+G+40, fun D H hrow => ?_⟩
  let X := recordScale D H
  let C := smallGuard.bound.eval H
  let L := H+C
  let data := (D.boxes.length,D.records)
  let frames := D.records.map fun r => CellMacro.Generator.serialized 8 (countedGuard D.boxes.length r)
  have hsize : (Typed.directory D).length + L + 4 = X := by simp [L,C,X,recordScale,Nat.add_assoc]
  have hx : 1 ≤ X := by omega
  have hd := directory_lengths D
  have hbl := list_length_le_code (listCode Typed.factor) D.boxes
  have hrl := list_length_le_code Typed.record D.records
  have hbits : D.boxes.length.bits.length ≤ D.boxes.length := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  change D.boxes.length ≤ (boxesCode D.boxes).length at hbl
  change D.records.length ≤ (recordsCode D.records).length at hrl
  have hdlen : (prodCode Nat.bits (listCode Typed.record) data).length+1 ≤ 4*X := by
    simp only [data,prodCode,pairBits_length]
    change 2*D.boxes.length.bits.length+(recordsCode D.records).length+1+1 ≤ _
    omega
  have hrows : D.records.length+1 ≤ X := by omega
  have hout (r : Record) (hr : r ∈ D.records) :
      (CellMacro.Generator.serialized 8 (countedGuard D.boxes.length r)).length ≤ L := by
    apply (smallGuard.output_length_le (D.boxes.length,r)).trans
    exact Nat.add_le_add (hrow _ hr) (Procedure.eval_nat_mono _ (hrow _ hr))
  have hcost (r : Record) (hr : r ∈ D.records) : smallGuard.cost (D.boxes.length,r) ≤ C :=
    (smallGuard.cost_le_bound _).trans (Procedure.eval_nat_mono _ (hrow _ hr))
  have hs : Procedure.tabSpan (prodCode Nat.bits (listCode Typed.record)) D.records.length data L ≤ 6*X^2 := by
    unfold Procedure.tabSpan
    have hh : (D.records.length+1)*(L+1) ≤ X*X := Nat.mul_le_mul hrows (by omega)
    have hp : X ≤ X^2 := Nat.le_self_pow (by decide) _
    rw [pow_two] at hp ⊢
    omega
  have hm := hK (f := fun n r => CellMacro.Generator.serialized 8 (countedGuard n r)) smallGuard data (L := L) (C := C) hout hcost
  change mapper.cost data ≤ K*(D.records.length+1)*(C+_+_+1) at hm
  have hm' : mapper.cost data ≤ (300000*K)*X^10 := by
    apply hm.trans
    calc _ ≤ K*X*(X+(4*X)^9+(6*X^2)^2+1) := by gcongr; dsimp [L] at hsize; omega
         _ = K*(X*(X+(4*X)^9+(6*X^2)^2+1)) := Nat.mul_assoc ..
         _ ≤ K*(300000*X^10) := Nat.mul_le_mul_left _ (map_envelope X hx)
         _ = _ := by ring
  have hf := listCode_length_map_bound id (fun r => CellMacro.Generator.serialized 8 (countedGuard D.boxes.length r))
    D.records L hout
  change (listCode id frames).length ≤ D.records.length*(2*L+2)+1 at hf
  have hf' : (listCode id frames).length+1 ≤ 4*X^2 := by
    have hh := Nat.mul_le_mul (show D.records.length ≤ X by omega) (show 2*L+2 ≤ 2*X by omega)
    rw [Nat.mul_left_comm X 2 X,← pow_two] at hh
    have hp := Nat.one_le_pow 2 X hx
    omega
  have hpow (k : ℕ) (hk : k ≤ 10) : X^k ≤ X^10 := Nat.pow_le_pow_right (by omega) hk
  have hj : Procedure.listJoinWords.cost frames ≤ (16*J)*X^10 := by
    apply (Procedure.cost_listJoinWords frames).trans
    calc _ ≤ J*(4*X^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf' 2)
         _ = (16*J)*X^4 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (hpow _ (by decide))
  have hg := gather.cost_pow D (d := 4) (by dsimp [gather]; cqf_degree)
  have hg' := hg.trans (Nat.mul_le_mul_left G ((Nat.pow_le_pow_left (show (Typed.directory D).length+1 ≤ X by omega) 4).trans (hpow _ (by decide))))
  have hh := Procedure.cost_comp mapper gather D
  change (mapper.comp gather).cost D ≤ mapper.cost data + (4*(prodCode Nat.bits (listCode Typed.record) data).length+2) + gather.cost D at hh
  have hj' := Procedure.cost_comp Procedure.listJoinWords (mapper.comp gather) D
  change (Procedure.listJoinWords.comp (mapper.comp gather)).cost D ≤ Procedure.listJoinWords.cost frames + (4*(listCode id frames).length+2) + (mapper.comp gather).cost D at hj'
  unfold getRecordGuards
  rw [Procedure.cost_congrFun]
  change (Procedure.listJoinWords.comp (mapper.comp gather)).cost D ≤ (300000*K+16*J+G+40)*X^10
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  have hp₁ : X ≤ X^10 := by simpa using hpow 1 (by decide)
  have hp₂ := hpow 2 (by decide)
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellReportFieldWidth

/-! # Local subtotal word widths in the actual supplied bit layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Finish

open CellMacro.Generator DiagonalTallyCellReports

/-- The binary field for counts up to and including the cap uses exactly its bit length. -/
theorem countWidth_eq (cap : ℕ) : Nat.clog 2 (cap+1) = cap.size := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.size_le,Nat.clog_le_iff_le_pow (by decide)]
  omega

/-- If the common count cap is polynomially bounded, each canonical source
report has logarithmic width, independently of how many sites and reports exist. -/
theorem reportWidth_le {base gadgets cap n B j r : ℕ} {bits : List ℕ}
    (hr : 1 ≤ r) (hcap : cap ≤ B*(n+2)^j)
    (h : bits ∈ countFields base gadgets (Nat.clog 2 (cap+1))) :
    bits.length ≤ (B.size+j)*(TeamScales.logWidth r n+1) := by
  rw [countField_length _ _ _ h,countWidth_eq]
  have hc := size_of_polynomial_field hcap
  have hw := size_le_logWidth n r hr
  have hm := Nat.mul_le_mul_left j (Nat.add_le_add_right hw 1)
  have hb : B.size ≤ B.size*(TeamScales.logWidth r n+1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.add_mul]
  omega

/-- For a complete cell whose report bank is the canonical sequence of count
fields, the field bound applies to every actual report passed to the printer. -/
theorem directoryReportWidth_le (D : Directory) {base gadgets cap n B j r : ℕ} (hr : 1 ≤ r)
    (hcap : cap ≤ B*(n+2)^j)
    (layout : D.reportedCounts = countFields base gadgets (Nat.clog 2 (cap+1))) :
    ∀ bits ∈ D.reportedCounts, bits.length ≤ (B.size+j)*(TeamScales.logWidth r n+1) := by
  rw [layout]
  exact fun _ h => reportWidth_le hr hcap h

end CellSparse.Packet.Emit.Finish

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdviceAllocation

/-! # Concrete allocation of public geometry scratch and its extended frame words

Above the existing frame and public input-address range, reserve the gate valuation, gathered
output bits, packed result words, deinterleaved literal bits, and finally the decoded packet.
The output reference list is the suffix of this last array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding
variable {w u o b : ℕ}

/-- Address where gathered output bits start, just after the shared gate valuation. -/
def temp (fresh u k : ℕ) := fresh+2+u+k

/-- Address where the final native words start, just after the gathered output bits. -/
def dest (fresh u k o b : ℕ) := temp fresh u k + o*b

/-- Address where the deinterleaved source bits start. -/
def dense (fresh u k o b : ℕ) := dest fresh u k o b + o

/-- Address where the decoded gate packet and output-reference list start. -/
def packed (fresh u k o b w : ℕ) :=
  dense fresh u k o b + GeometryOutput.packetCount u k o b*w

/-- One-past-the-last word of the complete geometry allocation. -/
def stop (fresh u k o b w : ℕ) :=
  packed fresh u k o b w + GeometryOutput.packetCount u k o b

/-- The output reader's directory derived from the preceding five contiguous regions. -/
def output (fresh u k o b w : ℕ) : GeometryOutput.Layout :=
  ⟨packed fresh u k o b w+(6+3*k+u),temp fresh u k,dest fresh u k o b,o,b⟩

/-- Number of bits per physical processor and their common literal offset. -/
def stripe (fresh u k o b off ell : ℕ) : Stripe :=
  ⟨off,ell,dense fresh u k o b,GeometryOutput.packetCount u k o b⟩

/-- The entire reservation is polynomial in the circuit's input/output and gate counts
and the machine word width. This bound includes even zero-width output words. -/
theorem stop_le (fresh u k o b w : ℕ) :
    stop fresh u k o b w ≤ fresh + (8+4*k+2*u+o*(b+1))*(w+2) := by
  unfold stop packed dense dest temp GeometryOutput.packetCount
  nlinarith only [Nat.zero_le k,Nat.zero_le u,Nat.zero_le o,Nat.zero_le b,Nat.zero_le w,
    Nat.zero_le (k*w),Nat.zero_le (u*w),Nat.zero_le (o*w)]

/-- A single upper bound on the end sentinel suffices for every scalar address and
every separation premise of the native geometry reader. -/
theorem placement (pub : Arg → Word w) (fresh : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ)
    (frameRoom : (pub 0).val+112 ≤ fresh) (srcBefore : ∀ i, src i < fresh)
    (width : b ≤ w) (room : stop fresh u t.size o b w < 2^w) :
    GeometryOutput.Placement pub (output fresh u t.size o b w) fresh (packed fresh u t.size o b w)
      (dense fresh u t.size o b) src t := by
  unfold stop packed dense dest temp at room
  constructor
  case input =>
    constructor
    case sourceFit => intro i; have := srcBefore i; omega
    case sourceQuery => intro i; exact Or.inl (srcBefore i)
    case sourcePacked => intro i; left; have := srcBefore i; unfold packed dense dest temp; omega
    all_goals dsimp only [gateBase,packed,dense,dest,temp]; omega
  case output =>
    constructor
    case width => exact width
    all_goals dsimp only [output,packed,dense,dest,temp] at *; unfold GeometryOutput.packetCount at *; omega
  case count | width | directory => rfl
  case temporary => exact Or.inr (by simp [gateBase,output,temp])
  case frameFit => omega
  case frameOutside =>
    intro i lo hi
    exact ⟨Or.inl (by omega),Or.inl (by unfold packed dense dest temp; omega)⟩

/-- The deinterleaver's allocation and the geometry input-list source ranges fit at
the same end sentinel. No scratch word overlaps any profile bit below `fresh`. -/
theorem stripe_fits (pub : Arg → Word w) (fresh off ell : ℕ) (f : BroadcastFrame)
    (t : Table (Fin u ⊕ Fin 0) o b) (frameRoom : (pub 0).val+112 ≤ fresh)
    (ellPos : 0 < ell) (literalRoom : off+ell ≤ f.literal)
    (capacity : GeometryOutput.packetCount u t.size o b*w ≤ f.processors*ell)
    (room : stop fresh u t.size o b w < 2^w) :
    (stripe fresh u t.size o b off ell).Fits f w (pub 0).val := by
  refine ⟨ellPos,literalRoom,capacity,?_,?_⟩
  all_goals dsimp only [stripe,stop,packed,dense,dest,temp] at *; omega

/-- Choose the geometry operands inside the 81-word extended frame. Every other
operand retains its value for the tally, cube, public directory and entry routines. -/
def fields (old : Fin 81 → Word w) (fresh u k o b off ell : ℕ) (j : Fin 81) : Word w :=
  let l := output fresh u k o b w
  match j.val+31 with
  | 96 => word w off
  | 97 => word w ell
  | 98 => word w (dense fresh u k o b)
  | 99 => word w (packed fresh u k o b w)
  | 100 => word w (GeometryOutput.packetCount u k o b)
  | 101 => word w w
  | 104 => word w l.refs
  | 105 => word w l.temp
  | 106 => word w l.dest
  | 107 => word w l.count
  | 108 => word w l.width
  | _ => old j

/-- Existing core, tally, cube and placement-frame operands retain their selected
values when the geometry fields are filled. -/
theorem fields_other (old : Fin 81 → Word w) (fresh u k o b off ell : ℕ) (j : Fin 81)
    (other : j.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
    fields old fresh u k o b off ell j = old j := by
  unfold fields
  split <;> simp_all

private theorem atField (m : Memory w) (pub : Arg → Word w) (fs : Fin 81 → Word w)
    (j : ℕ) (hj : 31 ≤ j) (ht : j ≤ 111) :
    ExtendedFrame.installed m (pub 0).val fs ((pub 0).val+j) = fs ⟨j-31,by omega⟩ := by
  simpa only [Nat.add_assoc,Nat.add_sub_of_le hj] using
    ExtendedFrame.installed_at m (pub 0).val fs (⟨j-31,by omega⟩ : Fin 81)

/-- The exact memory image of the 81-word native frame installer supplies every
geometry-stage operand with its intended value. -/
theorem installed (m : Memory w) (pub : Arg → Word w) (old : Fin 81 → Word w)
    (fresh u k o b off ell : ℕ) (ho : off < 2^w) (he : ell < 2^w)
    (room : stop fresh u k o b w < 2^w) :
    let a := stripe fresh u k o b off ell
    let m' := ExtendedFrame.installed m (pub 0).val (fields old fresh u k o b off ell)
    a.At w (readings pub) (readings m') ∧
      GeometryAdvicePrepare.frame98 pub m' a.dense (packed fresh u k o b w) a.words ∧
      (output fresh u k o b w).loaded pub m' := by
  have hw : w < 2^w := Nat.lt_pow_self (by decide)
  have hcount : GeometryOutput.packetCount u k o b < 2^w := by unfold stop at room; omega
  have hd : dense fresh u k o b < 2^w := by unfold stop packed at room; omega
  let fs := fields old fresh u k o b off ell
  have field (j : ℕ) (lo : 31 ≤ j) (hi : j ≤ 111) := atField m pub fs j lo hi
  dsimp only
  change (stripe fresh u k o b off ell).At w (readings pub)
      (readings (ExtendedFrame.installed m (pub 0).val fs)) ∧ _
  simp (config := {decide := true}) [Stripe.At,stripe,frameField,readings,GeometryAdvicePrepare.frame98,
    GeometryOutput.Layout.loaded,field,fs,fields,word_val _ off ho,word_val _ ell he,
    word_val _ _ hd,word_val _ _ hcount,word_val _ _ hw]

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeBudgetValue

/-! # The charged signed value of an evaluator continuation

The finite enumeration uses the actual chronological private choice blocks. It works
on a post-prefix RAM image, including all writes already made by the startup table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0047 (Tapes tapesFinite)

variable {w : ℕ}

/-- Returning native histories satisfying all three paper resource cutoffs on the current RAM image. -/
abbrev BoundedReturns (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) := {p : Returns c pub mac s m // Within ticks burst clock p.val.1}

/-- On any actual RAM image, the exact chronological choice blocks uniquely identify
every bounded return, including its final registers and memory. -/
instance finiteBoundedReturns (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) : Finite (BoundedReturns c pub mac s m ticks burst clock) := by
  let := tapesFinite ticks clock
  let key (x : BoundedReturns c pub mac s m ticks burst clock) : Tapes ticks clock :=
    ⟨x.val.val.1.map TeamRAM.Event.choices, by
      constructor
      · rw [List.length_map]
        have h := x.property.cost
        rw [RAMBuckets.cost_eq_length_add_probes] at h
        omega
      · intro b hb
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
        exact x.property.choices e he⟩
  apply Finite.of_injective key
  intro a b he
  have tapes : a.val.val.1.map TeamRAM.Event.choices = b.val.val.1.map TeamRAM.Event.choices := congrArg Subtype.val he
  have hr := a.val.property.execute
  rw [tapes,b.val.property.execute] at hr
  have same := (Option.some.inj hr).symm
  obtain ⟨_,ht,hm⟩ := a.val.property.eq_of_shared_events b.val.property (congrArg (· ++ []) same)
  exact Subtype.ext (Subtype.ext (Prod.ext same (Prod.ext ht hm)))

/-- Actual signed continuation value at a specified tick, burst and private-choice cutoff. -/
noncomputable def boundedValue (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) : ℤ :=
  letI := Fintype.ofFinite (BoundedReturns c pub mac s m ticks burst clock)
  ∑ p : BoundedReturns c pub mac s m ticks burst clock, pathWeight p.val.val.1

/-- Removing startup and common-tag dispatch from the fully charged initialized machine
leaves precisely the selected body's signed value at the remaining instruction budget. -/
theorem startup_selected_value (f : BroadcastFrame) (eval : Code) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {L : Layout} (fields : ProcessorFields L) (s : Bank w)
    {pre u mu hs b mb} (start : Runs pub mac unitStartup s (processorMemory fields w) pre u mu)
    (header : Runs pub mac readBroadcast u mu hs b mb) (stable : f.Stable (readings b))
    (he : eval.withoutAccept = true) (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    nativeValue (processorMachine (withStartup eval) pub mac s fields) ticks burst clock =
      boundedValue (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb
        (ticks-(pre.length+hs.length+2)) burst clock := by
  let := Fintype.ofFinite (BoundedReturns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb
    (ticks-(pre.length+hs.length+2)) burst clock)
  let := Fintype.ofFinite (NativePath (processorMachine (withStartup eval) pub mac s fields) ticks burst clock)
  let E := chargedStartupEquiv f eval start header stable fields rfl he ticks burst clock fit
  change (∑ p : NativePath _ ticks burst clock, pathWeight p.val) = ∑ p : BoundedReturns _ _ _ _ _ _ _ _, pathWeight p.val.val.1
  rw [← E.sum_comp (fun z => pathWeight z.val)]
  apply Finset.sum_congr rfl
  intro x _
  have events : (E x).val = dispatchPrefix f mb pre hs ++ x.val.val.1 :=
    congrArg Prod.fst (startupReturnEquiv_val f eval start header stable x.val)
  have pos := (dispatchPrefix_effects f start header).2
  rw [events]
  simp only [pathWeight,List.map_append,List.prod_append] at pos ⊢
  rw [pos,one_mul]

/-- If all real continuations meet their remaining resource allowances, the bounded
value is the signed sum over every native return. -/
theorem boundedValue_eq_sum (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) (budget : ∀ z : Returns c pub mac s m, Within ticks burst clock z.val.1)
    [Fintype (Returns c pub mac s m)] :
    boundedValue c pub mac s m ticks burst clock = ∑ z : Returns c pub mac s m, pathWeight z.val.1 := by
  let := Fintype.ofFinite (BoundedReturns c pub mac s m ticks burst clock)
  let E : Returns c pub mac s m ≃ BoundedReturns c pub mac s m ticks burst clock :=
    ⟨fun z => ⟨z,budget z⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact (E.sum_comp (fun z => pathWeight z.val.val.1)).symm

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSegmentStage

/-!
# Depth-uniform reconstruction of the geometric histogram input

The circuit first receives ordinary stable site/cable arrays. Its outputs
can feed every candidate histogram before the selector, and the chosen-motion
histogram after the selector, by wiring the shared per-pack motion bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions PublicPopulation
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q V E k w copies l n d : ℕ} {Data M : Type*}
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- Catalogued relative point at an arbitrary positive depth. -/
noncomputable def relativeAt {I : Type*} : (z : ℕ) → 0 < z → SurfaceHost I z → HyperbolicHost I
  | 0, h, _ => False.elim (Nat.lt_irrefl 0 h)
  | z+1, _, x => relative z x

/-- The concrete public encoding of a quotient site at any positive depth. -/
noncomputable def siteAtBits {l : ℕ} (hl : 0 < l) (x : SurfaceHost (Cube D) l)
    (hx : relativeAt l hl x ∈ S) : FieldBit (↥S) (Cube D) l → Bool :=
  Sum.elim (fun u => decide (u=(⟨relativeAt l hl x,hx⟩ : ↥S)))
    (fun z => deckWires l (addressAt l hl (x z.1)) z.2)

/-- Semantics of the raw stable-name processor at one physical depth. -/
def Reconstructs [Fintype Data] (hl : 0 < l) (field : FieldBit (↥S) (Cube D) l → Data)
    (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w)) : Prop :=
  ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (valid : ∀ i v, relativeAt l hl (sites i v) ∈ S) (charged : ∀ i, (input i).layout.Edge → Bool)
    (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
    PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
    (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
      siteAtBits hl (sites v.1 v.2) (valid _ _) j) →
    (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
    (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e)) (sites i ((input i).layout.dst e)) ≤ 2*h) →
    ∃ L : Labels B input (positiveMask input sites charged) sites, PhysicalReads B enum hl field input
      (positiveMask input sites charged) sites L rows (g.eval x)

/-- Uniform public reader for raw named cables at any deep input level. -/
theorem reconstruct_frames :
    ∃ cut C e : ℕ, ∀ (l : ℕ) (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data]
      (V E k w : ℕ) (_ : V ≤ 2^k) (field : FieldBit (↥S) (Cube D) l → Data),
      ∃ g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w),
        g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
          (1+E*(C*(l+1)^e+2*Fintype.card B.types+3)) ∧ Reconstructs B enum hl field g := by
  obtain ⟨cut,C,e,rows⟩ := totalTypeRow_frames B
  refine ⟨cut,C,e,?_⟩
  intro l hl hc Data inst V E k w fit field
  cases l with
  | zero => omega
  | succ z =>
    obtain ⟨f,hf,row⟩ := rows z hc
    obtain ⟨g,gs,sem⟩ := physical_batch B enum (E := E) (w := w) field row fit
    refine ⟨g,gs.trans ?_,sem⟩
    gcongr

/-- Per-pack candidate and shift bank. -/
abbrev Motion (M : Type*) (q l copies : ℕ) := Fin copies × (M ⊕ ProductSlots q l)

/-- Real data pins for the histogram, with the selection bank on the left and
the reconstructed public rows on the right. -/
def jointPins (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) :
    JointPins (↥B.types) M (Fin E)
      (Motion M q (d+2*n) copies ⊕ Classified Data (↥B.types) V E k w)
      q (d+2*n) (d+2*n+2*n) w copies where
  home := home
  live i := .inr (.inr (i,.inl ()))
  width i j := .inr (widthPin i j)
  kind i t := .inr (.inr (i,.inr t))
  source i j := .inr (sourcePin enum field i j)
  choice i m := .inl (i,.inl m)
  shift i j := .inl (i,.inr j)

/-- Encoded outputs of the common per-pack choice and translation. -/
def motionWires [DecidableEq M] (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck l) :
    Motion M q l copies → Bool := fun z =>
  z.2.elim (fun m => decide (m=pick z.1)) (productWires l (shift z.1 ∘ enum))

/-- A single recovered set of geometric labels feeds all choices of the
motion bank, without redoing a site lookup or a shortest-lift search. -/
theorem jointReads_of_physical [DecidableEq M] {P : Type} {bits : P → ℕ} {K : Type*}
    (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : Labels B input active sites) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (owner : ∀ e, home (rows e) = e.1) (y : Classified Data (↥B.types) V E k w → Bool)
    (hd : 1 ≤ d) (physical : PhysicalReads B enum (by omega) field input active sites L rows y)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) :
    JointReads B enum (jointPins B enum home field) input active sites L rows pick shift
      (Sum.elim (motionWires enum pick shift) y) hd :=
  ⟨owner,physical.live,physical.empty,physical.widths,physical.kinds,physical.sources,
    fun _ => rfl,fun _ => rfl⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeExpansionValue

/-! # The native expansion as a sum of owned-cell products and checked residues

The pre-call code includes the real geometry reconstruction, public directories and
routing. Its returns determine the live private inputs. Each cell's independent
signed choices factor out of the actual post-call occurrence and tally continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction CellDispatch
open scoped BigOperators Classical

variable {w : ℕ}

/-- All stages that prepare the true cell-call arguments, including the complete route. -/
def prepareExpansion (epochs groups arguments : Code) : Code :=
  .block [epochs,Packing.Directory.ISA.program,groups,route,arguments]

/-- Populate the selected occurrence records and turn their checked subtotals into query bits. -/
def finishExpansion (occurrences : Code) : Code := .seq occurrences DiagonalTallyRAM.complete

private theorem expansion_split (epochs groups arguments occurrences : Code) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac (expansionBody epochs groups arguments occurrences) s m es t mt ↔
      Runs pub mac (.seq (prepareExpansion epochs groups arguments) (.seq callOwnedCells (finishExpansion occurrences))) s m es t mt :=
  Runs.block_append_iff (a := [epochs,Packing.Directory.ISA.program,groups,route,arguments])
    (b := [callOwnedCells,occurrences,DiagonalTallyRAM.complete]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (epochs groups arguments occurrences : Code)

/-- The exact dependent product of the real preparation, private call directory and
final tally paths. No extra machine choices are introduced by the equivalence. -/
noncomputable def expansionReturnEquiv :
    (Σ p : Returns (prepareExpansion epochs groups arguments) pub mac s m,
      Σ c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2,
      Returns (finishExpansion occurrences) pub mac c.val.2.1 c.val.2.2) ≃
    Returns (expansionBody epochs groups arguments occurrences) pub mac s m := by
  let prepare := prepareExpansion epochs groups arguments
  let finish := finishExpansion occurrences
  let e : Returns (.seq prepare (.seq callOwnedCells finish)) pub mac s m ≃
      Returns (expansionBody epochs groups arguments occurrences) pub mac s m :=
    Equiv.subtypeEquivRight (fun _ => (expansion_split epochs groups arguments occurrences).symm)
  exact (Equiv.sigmaCongrRight fun p : Returns prepare pub mac s m => seqReturnEquiv callOwnedCells finish pub mac p.val.2.1 p.val.2.2).trans
    ((seqReturnEquiv prepare (.seq callOwnedCells finish) pub mac s m).trans e)

/-- Event histories and final states under the expansion path correspondence. -/
theorem expansionReturnEquiv_val (p : Returns (prepareExpansion epochs groups arguments) pub mac s m)
    (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
    (z : Returns (finishExpansion occurrences) pub mac c.val.2.1 c.val.2.2) :
    (expansionReturnEquiv pub mac s m epochs groups arguments occurrences ⟨p,c,z⟩).val =
      (p.val.1 ++ (c.val.1 ++ z.val.1),z.val.2) := rfl

private theorem finish_det (hd : occurrences.deterministic = true) :
    (finishExpansion occurrences).deterministic = true := by
  simp only [finishExpansion,Code.deterministic,hd,
    show DiagonalTallyRAM.complete.deterministic = true by decide,Bool.and_self]

private theorem finish_sub (hd : occurrences.deterministic = true) :
    Subsingleton (Returns (finishExpansion occurrences) pub mac s m) := by
  constructor
  intro a b
  obtain ⟨he,hs,hm⟩ := a.property.unique_of_deterministic (finish_det occurrences hd) b.property
  exact Subtype.ext (Prod.ext he (Prod.ext hs hm))

/-- The actual post-call tally-and-entry value. Deterministic tally code either rejects
or supplies a unique serialized query to the staged matrix reader. -/
noncomputable def tallyValue (hd : occurrences.deterministic = true) : ℤ :=
  have := finish_sub pub mac s m occurrences hd
  letI := Fintype.ofFinite (Returns (finishExpansion occurrences) pub mac s m)
  ∑ z : Returns (finishExpansion occurrences) pub mac s m,
    pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2

/-- A successful unsigned subtotal and occurrence scan contributes precisely the
entry determined by its true output registers and serialized memory. -/
theorem tallyValue_of_return (hd : occurrences.deterministic = true) (hu : occurrences.unsigned = true)
    {es t mt} (r : Runs pub mac (finishExpansion occurrences) s m es t mt) :
    tallyValue pub mac s m occurrences hd = leadMultiplicity pub mac t mt := by
  let z : Returns (finishExpansion occurrences) pub mac s m := ⟨(es,t,mt),r⟩
  have := finish_sub pub mac s m occurrences hd
  let := Fintype.ofFinite (Returns (finishExpansion occurrences) pub mac s m)
  change (∑ y : Returns _ _ _ _ _, pathWeight y.val.1 * leadMultiplicity pub mac y.val.2.1 y.val.2.2) = _
  rw [Fintype.sum_subsingleton _ z]
  have unsigned : (finishExpansion occurrences).unsigned = true := by
    simp only [finishExpansion,Code.unsigned,hu,show DiagonalTallyRAM.complete.unsigned = true by decide,Bool.and_self]
  have plus : pathWeight es = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    simp [(r.unsigned_events unsigned a ha).2,TeamRAM.Sign.value]
  change pathWeight es * _ = _
  rw [plus,one_mul]

/-- Every preparation return selects the corresponding physically addressed finite cell
histories. Their signed sum multiplies one common post-call tally value. -/
theorem expansion_signed_sum (hd : occurrences.deterministic = true)
    (choices : List (Word w) → Finset Outcome) (spec : ∀ v o, o ∈ choices v ↔ mac 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : ∀ p : Returns (prepareExpansion epochs groups arguments) pub mac s m,
      let f := Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    [Fintype (Returns (prepareExpansion epochs groups arguments) pub mac s m)]
    [Fintype (Returns (expansionBody epochs groups arguments occurrences) pub mac s m)] :
    (∑ z : Returns (expansionBody epochs groups arguments occurrences) pub mac s m,
      pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2) =
    ∑ p : Returns (prepareExpansion epochs groups arguments) pub mac s m,
      let f := Frame.ofMemory pub p.val.2.2
      pathWeight p.val.1 * ((∑ es ∈ f.histories pub p.val.2.2 choices, pathWeight es) *
        tallyValue pub mac (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2 occurrences hd) := by
  let Prep := Returns (prepareExpansion epochs groups arguments) pub mac s m
  let Calls (p : Prep) := Returns callOwnedCells pub mac p.val.2.1 p.val.2.2
  let Tally (p : Prep) (c : Calls p) := Returns (finishExpansion occurrences) pub mac c.val.2.1 c.val.2.2
  let : ∀ p : Prep, Fintype (Calls p) := fun p =>
    Fintype.ofEquiv _ (cellHistoriesEquiv pub mac p.val.2.1 p.val.2.2 spec frameFit (room p)).symm
  let : ∀ (p : Prep) (c : Calls p), Fintype (Tally p c) := fun p c => by
    have := finish_sub pub mac c.val.2.1 c.val.2.2 occurrences hd
    exact Fintype.ofFinite _
  let e := expansionReturnEquiv pub mac s m epochs groups arguments occurrences
  rw [← e.sum_comp (fun z => pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [Fintype.sum_sigma,← cell_sum_with pub mac p.val.2.1 p.val.2.2 spec frameFit (room p)
    (fun t mt => tallyValue pub mac t mt occurrences hd),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ z : Tally p c, pathWeight (p.val.1 ++ (c.val.1 ++ z.val.1)) *
    leadMultiplicity pub mac z.val.2.1 z.val.2.2) = pathWeight p.val.1 *
      (pathWeight c.val.1 * ∑ z : Tally p c, pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2)
  simp only [Finset.mul_sum,pathWeight,List.map_append,List.prod_append,mul_assoc]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationJointKeys

/-! # Numeric interval-directory input for the chosen whole-pack motions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {M : Type*} [Fintype M] [DecidableEq M] (perm : M → Equiv.Perm (Cube D))
    (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

/-- Every active named old cable presents its true numeric moved-bin address
to the directory. The stage preserves all raw endpoint, width, and activity
wires, so they can be used alongside this key for cutting and scattering. -/
theorem jointAddress_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies),
      let r := Nat.clog 2 (Fintype.card B.Bin)
      ∃ f : Frame σ (σ ⊕ U × Fin (r+keyWidth q (d+2*n))),
        f.size ≤ 1 + Fintype.card U*(C*(d+1)^p) + Fintype.card U*r*(2*Fintype.card B.Bin+1) ∧
        (∀ x j, f.eval x (.inl j) = x j) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) (x : σ → Bool),
          JointReads B enum a input active sites L slot pick shift x hd →
          Represents (addressedPins a.live a.width) (parallelPacks input).layout
            (jointTags B perm word input active sites L pick shift) slot
            (addressCode enum (binCode B.Bin)) (f.eval x) := by
  obtain ⟨C,p,make⟩ := jointRows_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies U σ instU instσ a r
  obtain ⟨rows,hsize,values⟩ := make d hd w copies a
  let code := binCode B.Bin
  refine ⟨addressFrame code rows,(addressFrame_size _ _).trans (Nat.add_le_add_right hsize _),
    addressFrame_input _ _,?_⟩
  intro P bits K input active sites L slot pick shift x reads
  let tags := jointTags B perm word input active sites L pick shift
  have mask (e : (parallelPacks input).layout.Edge) : (tags e).isSome = active e.1 e.2 :=
    jointTags_mask B perm word input active sites L pick shift e
  refine addressFrame_represents enum code rows (parallelPacks input).layout tags slot a.live a.width x
    (fun e => (reads.live e).trans (mask e).symm) reads.empty ?_ ?_
  · intro e b hb
    let z : Active input active := ⟨e.1,e.2,by rw [← mask e,hb]; rfl⟩
    obtain ⟨c,hc,fields⟩ := values input active sites L slot pick shift x reads z
    have eq : c = b := Option.some.inj (hc.symm.trans hb)
    subst b
    refine ⟨fun j => fields (.inl j),fun b => ?_⟩
    have field : rows.eval x (slot e,.inr b) = PublicMovedBin.binWires B enum c (.inr b) := fields _
    rw [field]
    simp [PublicMovedBin.binWires]
  · intro e b hb
    exact reads.widths ⟨e.1,e.2,by rw [← mask e,hb]; rfl⟩

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationCandidatePhysical

/-! # Reading a single pack's candidate input from the physical cable table

The shared endpoint join runs once on all packs. For each pack its reserved
row names form the fiber of the static owner map. The candidate histogram
needs exactly this fiber and reads the joined fields through unchanged wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions PublicPopulation
open scoped Classical

variable {D q V E k w copies n d : ℕ} {Data : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (enum : Fin q ≃ Cube D) (home : Fin E → Fin copies) (i : Fin copies)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)

/-- Restrict the joined cable table to the stable names owned by one pack. -/
def candidatePins :
    CandidatePins (↥B.types) {u // home u=i} (Classified Data (↥B.types) V E k w) q (d+2*n+2*n) w where
  live u := .inr (u.val,.inl ())
  width u := widthPin u.val
  kind u t := .inr (u.val,.inr t)
  source u := sourcePin enum field u.val

variable {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (rows : (parallelPacks input).layout.Edge ↪ Fin E) (owner : ∀ e, home (rows e) = e.1)

/-- Original edge names in the reserved row fiber of their pack. -/
def candidateSlot : (input i).layout.Edge ↪ {u // home u=i} where
  toFun e := ⟨rows ⟨i,e⟩,owner ⟨i,e⟩⟩
  inj' := by
    intro e f hef
    have h := rows.injective (congrArg Subtype.val hef)
    exact eq_of_heq (Sigma.mk.inj h).2

/-- Every unused name in a pack's row fiber is also unused in the full physical table. -/
theorem candidateSlot_absent (u : {v // home v=i}) (hu : u ∉ Set.range (candidateSlot home i input rows owner)) :
    u.val ∉ Set.range rows := by
  rintro ⟨⟨j,e⟩,eq⟩
  have hi : j=i := (owner ⟨j,e⟩).symm.trans ((congrArg home eq).trans u.property)
  subst j
  exact hu ⟨e,Subtype.ext eq⟩

variable (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : Labels B input active sites)

/-- The actual classifier and endpoint join feed every candidate of a pack
before the motion selection stage has produced any outputs. -/
theorem candidateReads_of_physical (y : Classified Data (↥B.types) V E k w → Bool) (hd : 1 ≤ d)
    (physical : PhysicalReads B enum (by omega) field input active sites L rows y) :
    CandidateReads B enum (candidatePins B enum home i field) input active sites L i
      (candidateSlot home i input rows owner) y hd :=
  ⟨fun e => physical.live ⟨i,e⟩, fun u hu => physical.empty u.val (candidateSlot_absent home i input rows owner u hu),
   fun e he => physical.widths ⟨i,e,he⟩, fun e he => physical.kinds ⟨i,e,he⟩,
   fun e he => physical.sources ⟨i,e,he⟩⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end
