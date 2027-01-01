module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0235
public import OAI.Computability.BorderVNP.PlaneProof.S0258
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0206
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0221
public import OAI.Computability.BorderVNP.PlaneProof.S0180
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0223
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0205

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionChosenPacket

/-! # Deploying the chosen curve's reader and distinguished index in the actual literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM TeamContraction.ProcessorSlots Filter
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
variable [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E] {teams r multBits tally W pin : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- The concrete row pin, live pin and subtotal address operands of the chosen board.
The literal contains the actual board program and the padding-safe binary encoding
of the distinguished index on the same curve and finite ground field. -/
noncomputable def ChosenReader.nativePacket (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) : ReferencePacket W ((h+2)*pin) :=
  ReferencePacket.ofCircuit base entry (typedCircuit query (guess reader) reader.circuit)
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) extension
    ((boxPinCodec h reader.rankFits reader.boxFits).encode reader.star)

/-- The full advised reference index in the literal is independent of the live pin. -/
theorem ChosenReader.nativePacket_reference (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) :
    (reader.nativePacket base entry row col totals extension).reference =
      (boxPinCodec h reader.rankFits reader.boxFits).encode reader.star := rfl

/-- The scalar entry region is exactly the payload required by the chosen reader's
physical execution theorem, at the actual row, column and tally source addresses. -/
theorem ChosenReader.nativePacket_entry (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) :
    (reader.nativePacket base entry row col totals extension).entry =
      payload W base entry (typedCircuit query (guess reader) reader.circuit)
        (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) := rfl

private theorem circuitBudget {g pubbits v : ℕ} (x : ReaderSizes) (hpub : pubbits = x.publicBits)
    (teams base entry : ℕ) (c : BooleanTranscript.Circuit (Fin pubbits ⊕ Fin v) g)
    (src : Fin pubbits → ℕ) (extension : Fin 81 → Word x.word) (star : Fin ((x.h+2)*x.pin) → Bool) :
    let p := ReferencePacket.ofCircuit base entry c src extension star
    p.bits.length+jointBudget p.bits.length x.word+x.stagedCharge g+subtotalPrefix teams x ≤
      10000*(teams+1)*(x.stagedCharge g+1)^2 := by
  subst pubbits
  exact ReferencePacket.staged_budget teams x base entry c src extension star

/-- The charge covers precisely the selected program, complete reference packet,
native startup, and the augmented common-prefix claim bits. -/
theorem ChosenReader.nativePacket_budget (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) :
    let p := reader.nativePacket base entry row col totals extension
    p.bits.length+jointBudget p.bits.length W+reader.charge+1+teams*((h+Fintype.card (G.Entry ⊕ ι))*tally) ≤
      10000*(teams+1)*(reader.charge+1)^2 := by
  let pow := R.p^reader.power
  let x : ReaderSizes := ⟨h,adviceGateBudget (2*(k+1)) k s,Fintype.card (G.Entry ⊕ ι),
    multBits,pin,tally,Module.finrank (ZMod R.p) chart.E,reader.gridRank,W,R.p,pow,
    chart.pinRadius teams r,(pow-1)*chart.degreeSum,reader.gridCard⟩
  have hpub : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have ht := circuitBudget x hpub teams base entry (typedCircuit query (guess reader) reader.circuit)
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) extension
    ((boxPinCodec h reader.rankFits reader.boxFits).encode reader.star)
  intro p
  change p.bits.length+jointBudget p.bits.length W+reader.charge+
    (1+teams*((h+Fintype.card (G.Entry ⊕ ι))*tally)) ≤ 10000*(teams+1)*(reader.charge+1)^2 at ht
  omega

/-- The exact uniform quantifier order of the stretch schedule: for each fixed
polynomial chart bound and stage constants there is one threshold before the choice
of chart, field, selected reader, scalar operands, or extension values. -/
theorem StretchSchedule.eventually_nativePackets (S : StretchSchedule) (f : ℕ → ℕ)
    (hf : PolynomiallyBounded f) (A C factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, let batch := stretch S.ρ n
      let T := f (adviceScale S.σ S.ρ n)
      ∀ {k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
        {R : CommonField G aux q k s ord} (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
        (reader : ChosenReader chart (S.teamsPred n+1) batch (S.multBits n) (S.tally n) (S.word n) (T+6)),
        reader.charge ≤ A*(T+1)^C → ∀ (base entry row col totals : ℕ) (extension : Fin 81 → Word (S.word n)),
        let packet := reader.nativePacket base entry row col totals extension
        factor*(packet.bits.length+jointBudget packet.bits.length (S.word n)+reader.charge+1+
          (S.teamsPred n+1)*((pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*(S.tally n))) < batch := by
  obtain ⟨a,b,teamsFit⟩ := S.resources
  let H (M : ℕ) := a*(M+1)^b
  let J (M : ℕ) := A*(f M+1)^C
  let cost (M : ℕ) := factor*(10000*(H M+1)*(J M+1)^2)
  have hh : PolynomiallyBounded H := (PolynomiallyBounded.const a).mul ((PolynomiallyBounded.id.add (.const 1)).pow b)
  have hj : PolynomiallyBounded J := (PolynomiallyBounded.const A).mul ((hf.add (.const 1)).pow C)
  have hcost : PolynomiallyBounded cost := (PolynomiallyBounded.const factor).mul
    (((PolynomiallyBounded.const 10000).mul (hh.add (.const 1))).mul ((hj.add (.const 1)).pow 2))
  obtain ⟨L,e,glob⟩ := hcost.exists_global_bound
  filter_upwards [teamsFit,advice_polynomial_lt_batch S.positive S.separated (L*2^e) e,eventually_ge_atTop 1] with n teamBound room hn
  intro batch T k s ord R chart _ _ reader charge base entry row col totals extension packet
  let M := adviceScale S.σ S.ρ n
  have hM : 1 ≤ M := by dsimp only [M,adviceScale]; omega
  have hTeam : S.teamsPred n+1 ≤ H M := by dsimp only [H,M]; omega
  have hCharge : reader.charge ≤ J M := charge
  have bound := reader.nativePacket_budget base entry row col totals extension
  calc
    _ ≤ factor*(10000*(S.teamsPred n+1+1)*(reader.charge+1)^2) := Nat.mul_le_mul_left _ bound
    _ ≤ cost M := by dsimp only [cost]; gcongr
    _ ≤ L*(M+1)^e := glob M
    _ ≤ L*(2*M)^e := by gcongr; omega
    _ = (L*2^e)*M^e := by rw [mul_pow,Nat.mul_assoc]
    _ < _ := room

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPrivateTranslateBudget

/-! # Operational cost decomposition for the fixed private packet translator

This decomposition charges the true finite-stack runs on the actual input. It
does not substitute a composed worst-case polynomial for the costs of its
individual small local tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The four data-dependent private passes, each on the isolated typed directory. -/
noncomputable def passMeters (D : Directory) : ℕ :=
  getRecordGuards.meter D + factorSweep.meter D + rangeSweep.meter D +
    (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D

/-- The three sequencing operations between the four directory passes add only
a fixed linear factor. -/
theorem meter_checkStmt (D : Directory) : checkStmt.meter D ≤ 10^36*passMeters D := by
  let totals := subtotalGuardsStmt (Procedure.identity Typed.directory)
  let count := seqStmt rangeSweep totals
  let signed := seqStmt factorSweep count
  have h₁ := meter_seqStmt rangeSweep totals D
  have h₂ := meter_seqStmt factorSweep count D
  have h₃ := meter_seqStmt getRecordGuards signed D
  change count.meter D ≤ _ at h₁
  change signed.meter D ≤ _ at h₂
  change checkStmt.meter D ≤ _ at h₃
  change _ ≤ 10^36*(getRecordGuards.meter D+factorSweep.meter D+rangeSweep.meter D+totals.meter D)
  omega

/-- The guessed wire count is a single binary word. Both the source and the
fixed address-layout padding are included in the actual printer cost. -/
theorem meter_guessPrefix (k : ℕ) :
    guessPrefix.meter k ≤ 10^41*(k.bits.length+layoutSize (.lit 0)+(CellMacro.Generator.serialized 8 (.fixed .guess)).length+1) := by
  have h := meter_loopStmt (litAddr (Procedure.identity Nat.bits)) (constStmt Nat.bits (.fixed .guess)) k
  have hl := meter_litAddr (Procedure.identity Nat.bits) k
  have hi := Procedure.meter_identity Nat.bits k
  have hc := meter_constStmt Nat.bits (.fixed .guess) k
  exact h.trans (by omega)

/-- Printing the top-level program adds the binary guessing prefix and projects
the typed directory once. -/
theorem meter_programStmt (D : Directory) (k : ℕ) :
    programStmt.meter (k,D) ≤ 10^51*(passMeters D + guessPrefix.meter k + (Typed.input (k,D)).length+1) := by
  let p := Procedure.first Nat.bits Typed.directory
  let q := Procedure.second Nat.bits Typed.directory
  have hs := meter_seqStmt (guessPrefix.comp p) (checkStmt.comp q) (k,D)
  have hp := Procedure.meter_comp guessPrefix p (k,D)
  have hq := Procedure.meter_comp checkStmt q (k,D)
  have h₁ := Procedure.meter_first Nat.bits Typed.directory (k,D)
  have h₂ := Procedure.meter_second Nat.bits Typed.directory (k,D)
  have h₃ := meter_checkStmt D
  change p.meter (k,D) ≤ _ at h₁
  change q.meter (k,D) ≤ _ at h₂
  change (guessPrefix.comp p).meter (k,D) ≤ 6*(p.meter (k,D)+guessPrefix.meter k) at hp
  change (checkStmt.comp q).meter (k,D) ≤ 6*(q.meter (k,D)+checkStmt.meter D) at hq
  change _ ≤ 10^51*(passMeters D + guessPrefix.meter k + (prodCode Nat.bits Typed.directory (k,D)).length+1)
  exact hs.trans (by omega)

/-- The typed decoder's actual charge is uniformly quadratic in the literal
wire packet length, including the complete decoded tuple. -/
theorem meter_decoder : ∃ C : ℕ, ∀ (D : Directory) (k : ℕ),
    Native.decoder.meter (k,D) ≤ C*((bits D k).length+1)^2 := by
  obtain ⟨C,hC⟩ := Native.decoder_quadratic
  refine ⟨2*C+3,fun D k => ?_⟩
  have hc := Native.decoder.cost_le_bound (k,D)
  have hl := Native.decoder.output_length_le (k,D)
  change _ ≤ Native.decoder.bound.eval (bits D k).length at hc
  change (Typed.input (k,D)).length ≤ (bits D k).length + Native.decoder.bound.eval (bits D k).length at hl
  rw [hC] at hc hl
  change Native.decoder.cost (k,D)+(bits D k).length+(Typed.input (k,D)).length+1 ≤ _
  have h : (bits D k).length+1 ≤ ((bits D k).length+1)^2 := by nlinarith
  nlinarith

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse ExactQuantumFactoring.BitStackProgram

/-- All remaining compiler charges are the four explicit sparse passes. Packet
decoding is quadratic and the guessing-prefix fields contribute linearly. -/
theorem translateClock_le_passes : ∃ C : ℕ, ∀ D k,
    translateClock D k ≤ C*(Packet.Emit.passMeters D + ((Packet.bits D k).length+1)^2 + k.bits.length+1) := by
  obtain ⟨A,hA⟩ := Packet.Emit.meter_decoder
  let pad := Packet.Emit.layoutSize (.lit 0) + (CellMacro.Generator.serialized 8 (.fixed .guess)).length
  refine ⟨10^96*(A+pad+2),fun D k => ?_⟩
  have ht : translateClock D k ≤ 32*Packet.Emit.compiler.meter (k,D) := by
    simp only [translateClock,Procedure.meter,id_eq]
    omega
  have h := Procedure.meter_comp Packet.Emit.programStmt Packet.Native.decoder (k,D)
  have hp := Packet.Emit.meter_programStmt D k
  have hg := Packet.Emit.meter_guessPrefix k
  have hd := hA D k
  have hz := Packet.Native.decoder.words_le_meter (k,D)
  change _ ≤ 6*(Packet.Native.decoder.meter (k,D)+Packet.Emit.programStmt.meter (k,D)) at h
  change (Packet.bits D k).length + (Packet.Typed.input (k,D)).length + 1 ≤ Packet.Native.decoder.meter (k,D) at hz
  change Packet.Emit.guessPrefix.meter k ≤ 10^41*(k.bits.length+Packet.Emit.layoutSize (.lit 0)+
    (CellMacro.Generator.serialized 8 (.fixed .guess)).length+1) at hg
  have hg' : Packet.Emit.guessPrefix.meter k ≤ 10^41*(k.bits.length+pad+1) := by simpa [pad,Nat.add_assoc] using hg
  let s := Packet.Emit.passMeters D + ((Packet.bits D k).length+1)^2 + k.bits.length+1
  have hs : ((Packet.bits D k).length+1)^2 ≤ s := by dsimp [s]; omega
  have hs' : 1 ≤ s := by dsimp [s]; omega
  have hA' := Nat.mul_le_mul_left A hs
  have hpad := Nat.mul_le_mul_left pad hs'
  change translateClock D k ≤ 10^96*(A+pad+2)*s
  change _ ≤ 6*(Packet.Native.decoder.meter (k,D)+Packet.Emit.programStmt.meter (k,D)) at h
  change Packet.Emit.compiler.meter (k,D) ≤ _ at h
  have hp' : Packet.Emit.passMeters D + k.bits.length+1 ≤ s := by dsimp [s]; omega
  nlinarith only [ht,h,hp,hg',hd,hz,hs,hs',hA',hpad,hp']

end CellPrivate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalSweepFields

/-! # Scalar fields on the actual resolved box visits

Resolution chooses an original stored factor list or the empty default.
Its prefix ordinal is bounded by the number of records times the largest
copy count times the largest stored factor count. The three independently
computed sweep parameters may be larger than any raw directory field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

/-- A resolved box contains an original stored factor list, or the default empty list. -/
theorem resolved_factors_source (D : Directory) (b : BoxBlock) (hb : b ∈ D.blocks) :
    b.factors = [] ∨ b.factors ∈ D.boxes := by
  obtain ⟨r,_,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    by_cases hi : id < D.boxes.length
    · right
      simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using List.getElem_mem hi
    · left
      simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]

/-- Fixed dimensions of all stored factor tables transfer to every actual private visit. -/
theorem resolved_tableBound (D : Directory) {T : ℕ}
    (ht : ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) (b : BoxBlock) (hb : b ∈ D.blocks)
    (f : Factor) (hf : f ∈ b.factors) : f.TableBound T := by
  rcases resolved_factors_source D b hb with he|hs
  · simp [he] at hf
  · exact ht _ hs _ hf

/-- Every resolved one-copy list retains its bounded original count. -/
theorem resolved_factor_count (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.factors.length ≤ U := by
  rcases resolved_factors_source D b hb with he|hs
  · simp [he]
  · exact (h.boxes _ hs).1

/-- The cumulative start of any prefix uses at most the cube of the raw scalar bound. -/
theorem resolved_prefix_le (D : Directory) {p U : ℕ} (h : RawFields D p U) (i : ℕ) :
    ((D.blocks.take i).map fun b => b.copies*b.factors.length).sum ≤ U^3 := by
  have len : (D.blocks.take i).length ≤ U := calc
    _ ≤ D.blocks.length := by simp only [List.length_take]; exact min_le_right ..
    _ ≤ D.records.length := List.length_filterMap_le ..
    _ ≤ U := h.lengths.2.1
  have hsum := List.sum_le_sum (l := D.blocks.take i) (g := Function.const _ (U*U)) (fun b hb =>
    Nat.mul_le_mul (resolved_fields D h b (List.mem_of_mem_take hb)).2.1
      (resolved_factor_count D h b (List.mem_of_mem_take hb)))
  simp only [List.map_const,List.sum_replicate,nsmul_eq_mul] at hsum
  exact hsum.trans ((Nat.mul_le_mul_right (U*U) len).trans_eq (by ring))

private theorem factorFields_mono {f : Factor} {U V : ℕ} (h : FactorFields f U) (hu : U ≤ V) : FactorFields f V := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,ha⟩,_⟩ := h
    exact ⟨⟨⟨hw.trans hu,hr.trans hu⟩,fun w hm => (ha w hm).trans hu⟩,trivial⟩
  | gadget ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,ha⟩,hi⟩ := h
    exact ⟨⟨⟨hw.trans hu,hr.trans hu⟩,fun w hm => (ha w hm).trans hu⟩,fun r hm => (hi r hm).trans hu⟩
  | unary w q =>
    obtain ⟨⟨_,hw,hb,hc,hl⟩,_⟩ := h
    exact ⟨⟨trivial,hw.trans hu,hb.trans hu,hc.trans hu,hl.trans hu⟩,trivial⟩

namespace Local

/-- Numeric bounds for the three precomputed arguments of a sweep. -/
def ParamsBound (x : Params) (V : ℕ) : Prop := x.1 ≤ V ∧ x.2.1 ≤ V ∧ x.2.2 ≤ V

/-- Scalar and table fields of each actual local row. The raw fields and computed
sweep parameters share a polynomial upper bound `V`, but can have different maxima. -/
theorem visit_fields (D : Directory) (params : Params) {p U V : ℕ} (h : RawFields D p U)
    (hu : U ≤ V) (hp : ParamsBound params V) (i : Fin D.blocks.length)
    (k : Fin D.blocks[i].factors.length) :
    let b := visit (params,D) i D.blocks[i]
    let x : Input := ((prepare b).1,k.val,D.blocks[i].factors[k])
    ScalarFields x ((V+1)^3) ∧ FactorFields x.2.2 ((V+1)^3) := by
  have hb : D.blocks[i] ∈ D.blocks := List.getElem_mem ..
  have hw := resolved_fields D h D.blocks[i] hb
  have hn := resolved_factor_count D h D.blocks[i] hb
  have hstart := (resolved_prefix_le D h i).trans (Nat.pow_le_pow_left (hu.trans (Nat.le_succ _)) 3)
  have hV : V ≤ (V+1)^3 := (Nat.le_succ V).trans (Nat.le_self_pow (by decide) _)
  have hU := hu.trans hV
  obtain ⟨h₁,h₂,h₃⟩ := hp
  exact ⟨⟨h₁.trans hV,h₂.trans hV,h₃.trans hV,hstart,hw.1.trans hU,hw.2.2.1.trans hU,
      hn.trans hU,k.isLt.le.trans (hn.trans hU)⟩,
    factorFields_mono (hw.2.2.2 _ (List.getElem_mem ..)) hU⟩

/-- Three scalar parameters add one binary-width term to the combined box span. -/
theorem sweepSpan_static_le (D : Directory) (p : ℕ) (params : Params) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) (hp : ParamsBound params (B*(n+2)^j)) :
    sweepSpan (params,D)+1 ≤ (300*(8*A+4)+8*A+8)*(B.size+j+1)*(M+1)^2*(n.size+1) := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  let V := (B.size+j+1)*(n.size+1)
  have bound (x : ℕ) (hx : x ≤ B*(n+2)^j) : x.size+1 ≤ V := by
    have hb := CellMacro.Generator.size_of_polynomial_field hx
    dsimp [V]
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  have hP : (paramsCode params).length+1 ≤ 8*V := by
    have ha := bound _ h₁
    have hb := bound _ h₂
    have hc := bound _ h₃
    simp only [paramsCode,ExactQuantumFactoring.BitStackProgram.prodCode,
      ExactQuantumFactoring.BitStackProgram.pairBits_length,Nat.size_eq_bits_len]
    omega
  have hspan := blockSpan_static_le D p hs hstore h hu
  have hv : V ≤ V*(M+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  change (paramsCode params).length+blockSpan D+1 ≤ _
  calc _ ≤ 8*V+(300*(8*A+4)+8*A)*(B.size+j+1)*(M+1)^2*(n.size+1) := by omega
       _ ≤ 8*(V*(M+1)^2)+(300*(8*A+4)+8*A)*(B.size+j+1)*(M+1)^2*(n.size+1) := by gcongr
       _ = _ := by dsimp [V]; ring

end Local
end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellBoxSpanWidth

/-! # Combined private box span for arbitrary binary identifier widths

Global record IDs may be numerically large. Their contribution to the
source and resolved block tables is through their canonical binary length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The raw numerical maximum enters the block-span estimate only through its binary width. -/
theorem blockSpan_static_width (D : Directory) (p : ℕ) {A M U : ℕ} (hs : D.StaticBounds A M)
    (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U) :
    blockSpan D ≤ (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) := by
  have hw := words_length_from_static D p hs hstore
  have hd := (typed_directory_length D p h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 300 hw))
  have hm : M+1 ≤ (M+1)^2 := Nat.le_self_pow (by decide) _
  have hb := (resolved_length_le D h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 8 (hs.boxes.trans (Nat.mul_le_mul_left A hm))))
  exact (Nat.add_le_add hd hb).trans_eq (by ring)

/-- An actual degree-`d` clock on box span gives degree `2*d` in local load and
degree `j*d` in any global width scale controlling the scalar fields. -/
theorem meter_width_of_blockSpan {β : Type} {eb : β → List Bool} {f : Directory → β}
    {d : ℕ} {prog : Procedure Typed.directory eb f} (hp : Procedure.Measured blockSpan d prog id)
    (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      prog.meter D ≤ C*(M+1)^(2*d)*L^(j*d) := by
  obtain ⟨K,hK⟩ := hp
  let H := (300*(8*A+4)+8*A)*B
  refine ⟨(K+1)*(H+1)^d,by positivity,?_⟩
  intro D p M U L hL hs hstore h hu
  have hb := (blockSpan_static_width D p hs hstore h).trans (Nat.mul_le_mul_left _ hu)
  let S := (M+1)^2*L^j
  have hS : 0 < S := by dsimp [S]; positivity
  have hspan : blockSpan D+1 ≤ (H+1)*S := by
    have : (300*(8*A+4)+8*A)*(M+1)^2*(B*L^j) = H*S := by dsimp [H,S]; ring
    rw [this] at hb
    rw [Nat.add_mul,Nat.one_mul]; omega
  calc prog.meter D ≤ K*(blockSpan D+1)^d := hK D
       _ ≤ (K+1)*((H+1)*S)^d := Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left hspan d)
       _ = _ := by simp only [S,Nat.mul_pow,← pow_mul,Nat.mul_assoc]

/-- The visit counter works with every width scale that bounds the stored binary IDs. -/
theorem getVisitCount_meter_static_width (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      getVisitCount.meter D ≤ C*(M+1)^60*L^(j*30) :=
  meter_width_of_blockSpan measured_getVisitCount A B j

/-- The resolved-block routine has the same uniform bit-width guarantee. -/
theorem getBlocks_meter_static_width (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      getBlocks.meter D ≤ C*(M+1)^60*L^(j*30) :=
  meter_width_of_blockSpan measured_getBlocks A B j

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalFragmentCost

/-! # Native per-box factor-template costs on the actual local packet

Local computation pays a polynomial in binary metadata widths. Repeated box copies are
represented by a single binary loop bound. The cost for assembling the factor list is a
ninth-degree polynomial in the size of the actual one-copy block, times its factor count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- The local input passed to the factor at its original one-copy ordinal. -/
abbrev factorAt (b : BlockArg) (i : Fin b.2.2.factors.length) : Input :=
  ((prepare b).1,i.val,b.2.2.factors[i])

/-- Complete actual cost of preparing and printing a block. The bound on child calls is
separate from the encoded size, so directory traversal is never substituted into the clock
of a per-factor table printer. -/
theorem fragment_meter (mode : Pass) : ∃ K : ℕ, ∀ (b : BlockArg) (P : ℕ),
    (∀ i, (printer mode).meter (factorAt b i) ≤ P) →
    (fragment mode).meter b ≤ K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(P+1)^2 := by
  obtain ⟨K₁,prep⟩ := prepareBlock_measured
  obtain ⟨K₂,print⟩ := blockPrinter_meter mode
  refine ⟨6*(K₁+K₂*8^9),fun b P child => ?_⟩
  let n := b.2.2.factors.length+1
  let S := (blockArgCode b).length+1
  let F := P+1
  have hc := print (prepare b) P child
  have hp := prep b
  change prepareBlock.meter b ≤ K₁*S^4 at hp
  change (blockPrinter mode).meter (prepare b) ≤ K₂*n*((blockDataCode (prepare b)).length+1)^9*F^2 at hc
  have hl := Nat.pow_le_pow_left (prepare_length b) 9
  change ((blockDataCode (prepare b)).length+1)^9 ≤ (8*S)^9 at hl
  have hs : S^4 ≤ S^9 := Nat.pow_le_pow_right (by dsimp [S]; omega) (by decide)
  have hpad : S^9 ≤ n*S^9*F^2 := by
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hF : 1 ≤ F^2 := Nat.one_le_pow _ _ (by dsimp [F]; omega)
    simpa only [Nat.one_mul,Nat.mul_one] using (Nat.mul_le_mul (Nat.mul_le_mul_right (S^9) hn) hF)
  have a : prepareBlock.meter b ≤ K₁*(n*S^9*F^2) :=
    hp.trans (Nat.mul_le_mul_left _ (hs.trans hpad))
  have c : (blockPrinter mode).meter (prepare b) ≤ (K₂*8^9)*(n*S^9*F^2) := by
    apply hc.trans
    calc K₂*n*((blockDataCode (prepare b)).length+1)^9*F^2 ≤ K₂*n*(8*S)^9*F^2 := by gcongr
         _ = _ := by ring
  unfold fragment
  rw [Procedure.meter_congrFun]
  apply (Procedure.meter_comp _ _ b).trans
  calc 6*(prepareBlock.meter b+(blockPrinter mode).meter (prepare b)) ≤
        6*(K₁*(n*S^9*F^2)+(K₂*8^9)*(n*S^9*F^2)) := Nat.mul_le_mul_left _ (Nat.add_le_add a c)
       _ = _ := by dsimp [n,S,F]; ring

private theorem fragment_power (mode : Pass) (H j : ℕ) : ∃ K : ℕ, ∀ (W : ℕ) (b : BlockArg),
    (∀ i, (printer mode).meter (factorAt b i) ≤ H*(W+1)^j) →
    (fragment mode).meter b ≤ K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(W+1)^(2*j) := by
  obtain ⟨K,frag⟩ := fragment_meter mode
  refine ⟨K*(H+1)^2,fun W b child => ?_⟩
  let P := H*(W+1)^j
  have hp : P+1 ≤ (H+1)*(W+1)^j := by
    have hpow : 1 ≤ (W+1)^j := Nat.one_le_pow _ _ (by omega)
    dsimp [P]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  apply (frag b P child).trans
  calc K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(P+1)^2 ≤
        K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*((H+1)*(W+1)^j)^2 := by gcongr
       _ = _ := by rw [Nat.mul_pow,← pow_mul,Nat.mul_comm j 2]; ring

/-- The bound in the binary field width accommodates global identifiers of arbitrary
magnitude. Only the actual lengths of their transported words enter the local printer. -/
theorem fragment_meter_fields_width (mode : Pass) (A : ℕ) : ∃ C j : ℕ, ∀ (U : ℕ) (b : BlockArg),
    (∀ i, ScalarFields (factorAt b i) U) →
    (∀ f ∈ b.2.2.factors, FactorFields f U ∧ f.TableBound A) →
    (fragment mode).meter b ≤ C*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(U.size+1)^j := by
  obtain ⟨H,j,perSite⟩ := printer_meter_fields_width mode A
  obtain ⟨C,bound⟩ := fragment_power mode H j
  refine ⟨C,2*j,fun U b hs hf => bound U.size b ?_⟩
  intro i
  have h := hf b.2.2.factors[i] (List.getElem_mem ..)
  exact perSite (factorAt b i) U (hs i) h.1 h.2

/-- At each fixed table arity and row bound, polynomially bounded binary scalars give a
polylogarithmic factor in the input order. The exponent in the block's own encoded size is
uniform over the three passes. -/
theorem fragment_meter_polynomial_fields (mode : Pass) (A B k : ℕ) : ∃ C j : ℕ, ∀ (n U : ℕ) (b : BlockArg),
    U ≤ B*(n+2)^k →
    (∀ i, ScalarFields (factorAt b i) U) →
    (∀ f ∈ b.2.2.factors, FactorFields f U ∧ f.TableBound A) →
    (fragment mode).meter b ≤ C*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(n.size+1)^j := by
  obtain ⟨H,j,perSite⟩ := printer_meter_polynomial_fields mode A B k
  obtain ⟨C,bound⟩ := fragment_power mode H j
  refine ⟨C,2*j,fun n U b hu hs hf => bound n.size b ?_⟩
  intro i
  have h := hf b.2.2.factors[i] (List.getElem_mem ..)
  exact perSite n U _ hu (hs i) h.1 h.2

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSubtotalEmitCost

/-! # Aggregate native clock of the reported subtotal pass

The indexed mapper is charged at the actual list entries. The retained output of
one pass over all boxes is bounded by the compact serialization of the complete
directory, independently of the time spent computing that output. This avoids
squaring the exponent of the inner box scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

private theorem reports_length (D : Directory) : (reportsCode D.reportedCounts).length ≤ (Typed.directory D).length := by
  simp only [Typed.directory,prodCode,pairBits_length,reportsCode]
  omega

private noncomputable def reportSource := getReports.comp (Procedure.identity Typed.directory)

private theorem reportSource_meter (D : Directory) :
    reportSource.meter D ≤ (reportSource.bound.eval 1+3)*((Typed.directory D).length+1) := by
  have h := reportSource.cost_pow D (d := 1) (by unfold reportSource; cqf_degree)
  have hr := reports_length D
  rw [pow_one] at h
  change reportSource.cost D + (Typed.directory D).length + (reportsCode D.reportedCounts).length+1 ≤ _
  rw [Nat.add_mul]; omega

set_option maxHeartbeats 2000000 in
/-- One additional factor of the local load pays for all reported IDs. The input,
output and report-count bounds come from the compact directory. The child meter
is evaluated only on reports that occur, including zero and empty counts. -/
theorem subtotalGuards_meter_of_rows (B e j : ℕ) (he : 18 ≤ e) :
    ∃ K : ℕ, ∀ (D : Directory) (p X L : ℕ), 1 ≤ X → 1 ≤ L →
      D.reportedCounts.length ≤ B*X → (Typed.directory D).length ≤ B*X^2*L^j →
      (serialized 8 (D.program p)).length ≤ B*X^2*L^j →
      (∀ i : Fin D.reportedCounts.length, reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ B*X^e*L^j) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*X^(e+1)*L^(j*9) := by
  obtain ⟨Q,hQ⟩ := meter_sequenceMapIdx Typed.directory Typed.naturals []
  let A := B+1
  let G := reportSource.bound.eval 1+3
  let C := B+(4*A)^9+(8*A^2)^2+1
  refine ⟨Q*(G*A+A*C),?_⟩
  intro D p X L hX hL hn hd hp hr
  let Y := L^j
  let Z := X^e*Y^9
  let n := D.reportedCounts.length
  let raw := (prodCode Typed.directory reportsCode (D,D.reportedCounts)).length
  let words := B*X^2*Y
  let span := Procedure.tabSpan (prodCode Typed.directory reportsCode) n (D,D.reportedCounts) words
  have hA : 1 ≤ A := Nat.succ_pos _
  have hY : 1 ≤ Y := Nat.one_le_pow j L hL
  have hZ : 1 ≤ Z := Nat.mul_pos (Nat.one_le_pow _ _ hX) (Nat.one_le_pow _ _ hY)
  have hpow (k q : ℕ) (hk : k ≤ e) (hq : q ≤ 9) : X^k*Y^q ≤ Z :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hX hk) (Nat.pow_le_pow_right hY hq)
  have hxy : 1 ≤ X^2*Y := Nat.mul_pos (Nat.one_le_pow _ _ hX) hY
  have hw : words+1 ≤ A*(X^2*Y) := by
    dsimp [words,A]
    rw [Nat.succ_mul,Nat.mul_assoc]
    omega
  have hnm : n+1 ≤ A*X := by
    change D.reportedCounts.length+1 ≤ (B+1)*X
    rw [Nat.succ_mul]; omega
  have hraw : raw+1 ≤ (4*A)*(X^2*Y) := by
    have hv := reports_length D
    change (Typed.directory D).length ≤ words at hd
    simp only [raw,prodCode,pairBits_length]
    rw [Nat.mul_assoc]
    omega
  have hspan : span ≤ (8*A^2)*(X^3*Y) := by
    have hpair := Nat.mul_le_mul hnm hw
    rw [show (A*X)*(A*(X^2*Y)) = A^2*(X^3*Y) by ring] at hpair
    have h₀ : A*(X^2*Y) ≤ A^2*(X^3*Y) := Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.mul_le_mul_right Y (Nat.pow_le_pow_right hX (by decide)))
    have h₁ : A*X ≤ A^2*(X^3*Y) := by
      apply Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      exact (Nat.le_self_pow (by decide) X).trans (Nat.le_mul_of_pos_right _ hY)
    change raw+n+(n+1)*(words+1)+1 ≤ _
    rw [Nat.mul_assoc] at hraw ⊢
    omega
  have h₀ : B*X^e*Y ≤ B*Z := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by simpa using hpow e 1 le_rfl (by decide))
  have h₁ : (raw+1)^9 ≤ (4*A)^9*Z := by
    apply (Nat.pow_le_pow_left hraw 9).trans
    rw [Nat.mul_pow (4*A) (X^2*Y), Nat.mul_pow (X^2) Y,← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (hpow 18 9 he le_rfl)
  have h₂ : span^2 ≤ (8*A^2)^2*Z := by
    apply (Nat.pow_le_pow_left hspan 2).trans
    rw [Nat.mul_pow (8*A^2) (X^3*Y),Nat.mul_pow (X^3) Y,← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (hpow 6 2 (by omega) (by decide))
  have hbody : B*X^e*Y+(raw+1)^9+span^2+1 ≤ C*Z := by
    dsimp [C]; rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega
  have hout (i : Fin n) : (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ words :=
    (reportRow_output_length D p i).trans hp
  have hchild (i : Fin n) : reportRow.cost (D,i.val,D.reportedCounts[i]) ≤ B*X^e*Y :=
    (Procedure.cost_le_meter _ _).trans (hr i)
  have htotal := hQ (f := Gadget.row) reportSource reportRow D hout hchild
  change (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤
    Q*(reportSource.meter D+(n+1)*(B*X^e*Y+(raw+1)^9+span^2+1)) at htotal
  have hprep := reportSource_meter D
  have hdir : (Typed.directory D).length+1 ≤ A*Z :=
    (Nat.add_le_add_right hd 1).trans (hw.trans (Nat.mul_le_mul_left _ (by simpa using hpow 2 1 (by omega) (by decide))))
  have hprep' := hprep.trans (Nat.mul_le_mul_left G hdir)
  have hpre : G*(A*Z) ≤ G*A*(X*Z) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hX)
  have hrows := Nat.mul_le_mul hnm hbody
  rw [show (A*X)*(C*Z) = A*C*(X*Z) by ring] at hrows
  apply htotal.trans
  have hsum := Nat.add_le_add (hprep'.trans hpre) hrows
  rw [← Nat.add_mul] at hsum
  calc _ ≤ Q*((G*A+A*C)*(X*Z)) := Nat.mul_le_mul_left _ hsum
       _ = _ := by dsimp [Z,Y]; rw [Nat.pow_succ, Nat.pow_mul]; ring

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketSupplementalBatchMemory

/-! # Memory used by the supplemental record prepass over owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM Packing.Directory.ISA DiagonalResidueRAM

/-- A single owned cell's geometry and two private sidecar counters. -/
structure Cell where
  /-- Four control words and the tail address derived from the task directory. -/
  layout : Layout
  /-- Measurements of the real private and public record streams. -/
  data : Data

/-- Addresses read before changing the four descriptors and the merged count. -/
def Cell.sources (c : Cell) (tasks controls i : ℕ) : List ℕ :=
  [tasks+7*i+1,controls+4*i,controls+4*i+1,controls+4*i+2,controls+4*i+3,
    c.layout.tail+1,c.layout.tail+2,c.data.geomBase,c.layout.counters,c.layout.counters+1]

/-- The existing seven-word task row gives the exclusive descriptor endpoint. The four
local controls and the original geometry and sidecar counters supply the remaining words. -/
structure Stored {w : ℕ} (c : Cell) (tasks controls i : ℕ) (m : Memory w) : Prop where
  tailEnd : readings m (tasks+7*i+1) = c.layout.tail+12
  source : readings m (controls+4*i) = c.layout.supplement
  counters : readings m (controls+4*i+1) = c.layout.counters
  merged : readings m (controls+4*i+2) = c.layout.merged
  report : readings m (controls+4*i+3) = c.layout.reportWords
  base : readings m (c.layout.tail+1) = c.data.geomBase
  tailLen : readings m (c.layout.tail+2) = 1+c.data.geomWords+c.layout.reportWords
  geomCount : readings m c.data.geomBase = c.data.geomCount
  suppCount : readings m c.layout.counters = c.data.suppCount
  suppWords : readings m (c.layout.counters+1) = c.data.suppWords

/-- Bounds of the arithmetic operations in the fixed per-cell code. -/
structure Room (c : Cell) (w : ℕ) : Prop where
  tail : c.layout.tail+12 < 2^w
  counters : c.layout.counters+1 < 2^w
  base : c.data.geomBase+1+c.data.geomWords < 2^w
  count : c.data.geomCount+c.data.suppCount < 2^w

/-- The address belongs to neither of this cell's two output regions. -/
def Cell.Outside (c : Cell) (addr : ℕ) : Prop :=
  Supplement.Outside c.layout addr

/-- Chronological effects of the owned-cell prepass, including every descriptor store. -/
def written {w : ℕ} (m : Memory w) (cells : ℕ → Cell) : ℕ → Memory w
  | 0 => m
  | i+1 => Supplement.image (cells i).layout (cells i).data (written m cells i)

/-- The scan leaves a physical word intact throughout every interval of cells whose
descriptor and count writes avoid it. -/
theorem preserve {w i j : ℕ} (m : Memory w) (cells : ℕ → Cell) (ij : i ≤ j) (addr : ℕ)
    (outside : ∀ k, i ≤ k → k < j → (cells k).Outside addr) :
    written m cells j addr = written m cells i addr := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases done : i = j+1
    · rw [done]
    · rw [written,Supplement.image_outside _ _ _ (outside j (by omega) (by omega))]
      exact ih (by omega) fun k hk hj => outside k hk (by omega)

/-- A later owned cell reads the original producers when every earlier descriptor and
merged-count write avoids its ten source addresses. -/
theorem stored_prefix {w tasks controls i : ℕ} (m : Memory w) (cells : ℕ → Cell)
    (init : Stored (cells i) tasks controls i m)
    (separated : ∀ k < i, ∀ addr ∈ (cells i).sources tasks controls i, (cells k).Outside addr) :
    Stored (cells i) tasks controls i (written m cells i) := by
  have keep (addr : ℕ) (h : addr ∈ (cells i).sources tasks controls i) :
      readings (written m cells i) addr = readings m addr :=
    congrArg Fin.val (preserve m cells (i := 0) (Nat.zero_le _) addr (fun k _ hk => separated k hk addr h))
  constructor <;> rw [keep _ (by simp [Cell.sources])] <;> first
    | exact init.tailEnd | exact init.source | exact init.counters | exact init.merged | exact init.report
    | exact init.base | exact init.tailLen | exact init.geomCount | exact init.suppCount | exact init.suppWords

/-- The four actual triples of any owned cell survive the rest of the prepass when
later descriptor and count writes are disjoint from this cell's descriptor interval. -/
theorem descriptor_at {w i count : ℕ} (m : Memory w) (cells : ℕ → Cell) (hi : i < count)
    (j : Fin (Supplement.descriptors (cells i).layout (cells i).data).length)
    (apart : ∀ k, i < k → k < count → (cells k).Outside ((cells i).layout.tail+j.val)) :
    written m cells count ((cells i).layout.tail+j.val) =
      word w (Supplement.descriptors (cells i).layout (cells i).data)[j] := by
  rw [preserve m cells (i := i+1) hi _ (fun k hk hc => apart k hk hc),written,Supplement.image,
    putWords_read _ _ _ ⟨j.val,by simpa only [List.length_map] using j.isLt⟩]
  simp

/-- Read the actual merged public and private count at the end of the batch. -/
theorem merged_at {w i count : ℕ} (m : Memory w) (cells : ℕ → Cell) (hi : i < count)
    (self : (cells i).layout.merged < (cells i).layout.tail ∨
      (cells i).layout.tail+12 ≤ (cells i).layout.merged)
    (apart : ∀ k, i < k → k < count → (cells k).Outside (cells i).layout.merged) :
    written m cells count (cells i).layout.merged = word w ((cells i).data.geomCount+(cells i).data.suppCount) := by
  rw [preserve m cells (i := i+1) hi _ (fun k hk hc => apart k hk hc),written,Supplement.image,
    putWords_outside _ _ _ _ (by simpa only [List.length_map,Supplement.descriptors,
      List.length_cons,List.length_nil] using self),Function.update_self]

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSiteOperands

/-! # The assembled signed site decodes its actual packet operand bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Processor RoutingISA RoutingISA.Pins

/-- Construct the ordinary scalar tuple from the *same* physical geometry as the
signed wiring and the separate allocations for frame, broadcast, packet and pin arrays. -/
def operandsAtSite {R r t d link inner n w : ℕ} {E : Type}
    (G : Wiring R r t d link inner n E) (u : Fin (R+1)) (ibase hbase starbase : ℕ)
    (frame header copy : ℕ) (A : AdviceLayout) (packet : ReferencePacket w d) : PacketOperands :=
  ⟨G.pinLayout u ibase hbase starbase,frame,header,copy,A,packet.entry.length⟩

private theorem startup_public {reg k w : ℕ} (pub : Fin k → Word w) (H limit burst : Word w)
    (ing : List Bool) (i : Fin k) :
    (TeamLocalClock.Startup.input (r := reg) pub H limit burst ing) (.clock (.isa (.pub i))) =
      wordBits (pub i) := by
  have view := Bank.startup_view (r := reg) (d := 0) (fun _ => []) pub H limit burst [] [] [] ing []
  exact (congrFun view (.clock (.isa (.pub i)))).symm

variable {pc reg routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg 32 w a)

/-- After actual raw-tape startup, each of the 32 architectural public register stacks
contains exactly the encoded scalar from the allocator. Every independent stage operand
travels through the same real public word decoder. The same bank supplies the ordinary
frame hypothesis used by `jointPacket_run`. -/
theorem site_operands_loaded (B : Fin (R+1) → PacketOperands) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : Fits P lib r w a R link n e) (hw : 0 < w) (hH : 2^e ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Wires.Edge r reg w e (w+1) → Bool) (ibase hbase starbase : ℕ) :
    let T := (S.withOperands B).withPacket pack
    let G := wiring P lib T d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (Processor.machine P lib) (w+1) n (prefixCapacity r 32 reg w n+1+a) R link
    let base := j.val*stride
    (B u).Fits w → 2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks bank, ticks ≤ preludeTime (entryBudget w n e data.length) reg 32 w (last j) ∧
      StackRuns (Processor.code P lib) ticks Processor.start
        (StackCompiler.labeledInput TeamSite.Layout.input (List.ofFn (G.word pin ext int u j)))
        (beginBlock (last j)) bank ∧
      (∀ i : Arg, bank (TeamSite.Layout.site (.clock (.isa (.pub i)))) =
        wordBits ((B u).bank (S.publicWords u) i)) ∧
      PacketFrame (B u).layout (B u).broadcast (B u).advice (B u).entryWords w
        (fun _ => 0) (operand (T.publicWords u)) := by
  intro T G F data stride base scalar room cap
  obtain ⟨ticks,bank,hcost,run,hstartup,_⟩ :=
    sitePrelude P lib T d link n e fit hw hH u j pin ext int ibase hbase starbase room cap
  refine ⟨ticks,bank,hcost,run,?_,(B u).packetFrame (S.publicWords u) scalar⟩
  intro i
  exact (congrFun hstartup (.clock (.isa (.pub i)))).trans (startup_public ..)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeUnitRate

/-! # Tick budget for the real unit branch of the signed diagonal evaluator

All 81 extended frame words and the live-column test fit inside the processor
advice-bit count. The two exterior scans visit at most the exterior bit budget,
up to a fixed cost for each team. The resulting bound fits the rounded team clock
at every sufficiently large processor length, uniformly in the batch size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter

/-- The physically placed reference packet includes every bit of every frame word,
and all the bits of the distinguished index. -/
theorem ReferencePacket.dimensions_le {w d count : ℕ} (p : ReferencePacket w d)
    (room : p.bits.length ≤ count) : w ≤ count ∧ d ≤ count := by
  rw [ReferencePacket.bits_length,ReferencePacket.offset,Nat.mul_add] at room
  omega

/-- Uniform numerical bound for the complete native unit path. The bit allowance of
the physical packet controls the word width and the entire pin comparison. -/
theorem packetUnitBudget_le {w d base : ℕ} (p : ReferencePacket w d) (A : AdviceLayout)
    (f : BroadcastFrame) (L : Layout) (ξ : ℝ) (n : ℕ)
    (fit : f.Fits w base) (hlink : f.link = link ξ f.teams n)
    (room : p.bits.length ≤ A.count) (count : A.count ≤ f.processors) (width : L.width = d) :
    packetUnitBudget A.count w f L ≤ 2048*(exterior ξ f.processors n + f.teams + f.processors + 1) := by
  obtain ⟨hw,hd⟩ := p.dimensions_le room
  have b := f.readTicks_le_exterior fit ξ n hlink
  have u := f.linkCheckTicks_le_exterior ξ n (headerSetup.slots+1) 1 hlink
  change f.linkCheckTicks (headerSetup.slots+1) 1 ≤ 97*(exterior ξ f.processors n + f.teams + 1) at u
  unfold packetUnitBudget jointBudget unitBudget
  rw [width]
  change 126+(41+A.count*10+1)+(19+8*81*(w+1)+8) +
    (f.readTicks+(2+(f.linkCheckTicks (headerSetup.slots+1) 1 + (44+2+d*13)))) ≤ _
  omega

/-- At the manuscript scales the measured unit path fits Lemma 7.1's tick cap.
The threshold is independent of the processor count, chosen packet, column, register
width, public scratch locations, and field characteristic. -/
theorem eventually_packetUnitBudget_le_ticks {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (w d base : ℕ) (p : ReferencePacket w d) (A : AdviceLayout)
      (f : BroadcastFrame) (L : Layout), f.Fits w base → f.link = link ξ f.teams n →
      (f.teams:ℝ) ≤ (n:ℝ)^η → p.bits.length ≤ A.count → A.count ≤ f.processors → L.width = d →
      packetUnitBudget A.count w f L ≤ ticks ξ f.processors n := by
  have gap := Packing.eventually_le_rounded_width (show 1-ξ < 1-ξ/2 by linarith)
    (show 0 < 1-ξ/2 by linarith) (by norm_num : (0:ℝ) < 1) 8192
  filter_upwards [gap,eventually_ge_atTop 1] with n gapN hn
  intro w d base p A f L fit hlink teams room count hd
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ f.processors := fit.procs
  have bits : 1 ≤ width n (1-ξ) := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hn' (sub_nonneg.mpr hξ'))
  have teams' : f.teams ≤ width n (1-ξ) :=
    Nat.le_floor (teams.trans (Real.rpow_le_rpow_of_exponent_le hn' hη))
  have hX : width n (1-ξ) ≤ exterior ξ f.processors n :=
    Nat.le_mul_of_pos_left _ rpos
  have hr : f.processors ≤ exterior ξ f.processors n := Nat.le_mul_of_pos_right _ bits
  have roomX := (packetUnitBudget_le p A f L ξ n fit hlink room count hd).trans
    (show 2048*(exterior ξ f.processors n+f.teams+f.processors+1) ≤ 8192*exterior ξ f.processors n by omega)
  have rounded : 8192 * width n (1-ξ) ≤ width n (1-ξ/2) := by
    have floor := Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hn') (1-ξ))
    change (width n (1-ξ):ℝ) ≤ _ at floor
    rw [one_mul] at gapN
    exact_mod_cast (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 8192)).trans gapN
  apply roomX.trans
  unfold exterior ticks
  rw [Nat.mul_left_comm]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  gcongr
  exact (Nat.cast_le.mpr rounded).trans (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hn') _))

open VPVNP BurstRAM
open scoped Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- At the rounded team clock of Lemma 7.1, the actual unit-tagged computation on the
distributed packet gives the local unit column. The threshold comes before all physical
inputs, teams, layouts and packet choices. -/
theorem eventually_jointPacket_unit_value {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d e : ℕ) (S : SiteData R r reg k w a)
      (pack : Fin (R+1) → ReferencePacket w d) (fit : Fits P lib r w a R (link ξ (R+1) n) n e)
      (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r (link ξ (R+1) n) → Bool)
      (header dst ibase hbase starbase : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
      (s : Bank w) (A : AdviceLayout) (eval : Code), eval.withoutAccept = true →
      ∀ burst clock : ℕ, let G := wiring P lib (S.withPacket pack) d (link ξ (R+1) n) n e fit
        let L := G.pinLayout u ibase hbase starbase
        let F := G.processorFields u pin ext ibase hbase starbase
        let f := G.transferFrame u header dst
        let p := pack u
        (R+1:ℕ) ≤ width n η →
        PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
        f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
        ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
        A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
        readings (processorMemory F w) (f.addr f.partner 0) = 0 →
        L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
        (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
        nativeValue (processorMachine (withStartup eval) pub mac s F) (ticks ξ r n) burst clock =
          if LocalUnit u pin p.reference ext then 1 else 0 := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ hξ' hη] with n budget
  intro R r w a d e S pack fit u pin ext header dst ibase hbase starbase pub mac s A eval hc
    burst clock G L F f p teamBound scalar physical advice extended off packet star zero stride cap room apart pins
  have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
    (Nat.cast_le.mpr teamBound).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have time := budget w d (pub 0).val p A f L physical rfl team packet advice.count rfl
  exact jointPacket_unit_value P lib S pack _ n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval hc _ burst clock scalar physical advice extended off packet star zero stride cap
    room apart pins time

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalMergedCellRead

/-! # Constructing a routed cell readout from its actual original site directories

A stable physical site order fixes the prefix used to relocate each local box ordinal.
The selected merged box is the same original table and therefore the same observation
at every copy. The resulting CellRead supplies the exact reported count operand used
by the native tally program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open CellSparse
variable {Site : Type*} {count U : ℕ}

/-- Offset of a site's first box in the stable merged list of all original tables. -/
def boxOffset (order : Fin count ≃ Site) (source : Site → Directory) (v : Site) : ℕ :=
  (((List.ofFn order).take (order.symm v).val).flatMap fun j => (source j).boxes).length

private theorem split_site (order : Fin count ≃ Site) (v : Site) :
    List.ofFn order = (List.ofFn order).take (order.symm v).val ++ v ::
      (List.ofFn order).drop ((order.symm v).val+1) := by
  let i := order.symm v
  have hi : i.val < (List.ofFn order).length := by rw [List.length_ofFn]; exact i.isLt
  calc
    _ = (List.ofFn order).take i.val ++ (List.ofFn order).drop i.val := (List.take_append_drop ..).symm
    _ = _ := by rw [List.drop_eq_getElem_cons hi,List.getElem_ofFn]; simp [i]

/-- Reading a relocated local box ordinal in the physical merged table gives the
source site's original factors, at their original address within the site's box list. -/
theorem boxOffset_lookup (order : Fin count ≃ Site) (source : Site → Directory) (v : Site)
    (k : ℕ) (hk : k < (source v).boxes.length) :
    ((List.ofFn order).flatMap fun j => (source j).boxes).getD (boxOffset order source v+k) [] =
      (source v).boxes.getD k [] := by
  let before := ((List.ofFn order).take (order.symm v).val).flatMap fun j => (source j).boxes
  let after := ((List.ofFn order).drop ((order.symm v).val+1)).flatMap fun j => (source j).boxes
  have eq : (List.ofFn order).flatMap (fun j => (source j).boxes) = before ++ (source v).boxes ++ after := by
    conv_lhs => rw [split_site order v,List.flatMap_append,List.flatMap_cons]
    exact List.append_assoc .. |>.symm
  change ((List.ofFn order).flatMap fun j => (source j).boxes).getD (before.length+k) [] = _
  rw [eq,List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getD_append _ _ _ _ hk]

/-- Merge the per-site source tables and rows with all ordinal relocations calculated
from their actual order. The reported count words occur only once per whole cell. -/
def mergedReadDirectory (order : Fin count ≃ Site) (source : Site → Directory)
    (reports : Fin U → List ℕ) : Directory :=
  Directory.mergeSites (List.ofFn order) (fun j => (source j).boxes)
    (fun j => (source j).records.map (Record.rebaseBox (boxOffset order source j))) (List.ofFn reports)

/-- Original site readbacks construct the complete physical cell readout directly.
There is no assumed merged count or assumed equality of local versus merged box IDs. -/
def CellRead.ofMerged (order : Fin count ≃ Site) (source : Site → Directory)
    (reports : Fin U → List ℕ) (bank : ℕ → Bool) (observed : Site → List (Bool × Option ℕ))
    (localFit : ∀ v, ∀ r ∈ (source v).records, r.BoxRefFits (source v).boxes.length)
    (reads : ∀ v, (source v).observations bank = some (observed v))
    (passing : (mergedReadDirectory order source reports).weight bank ≠ 0)
    (zeroAddr : ℕ) (references : Fin U → ℕ) : CellRead Site U where
  count := count
  order := order
  directory := mergedReadDirectory order source reports
  bank := bank
  reportLength := List.length_ofFn
  observed := observed
  reads := Directory.mergeSites_observations (List.ofFn order) source (boxOffset order source)
    (List.ofFn reports) bank observed (fun v _ => localFit v)
    (fun v _ => boxOffset_lookup order source v) (fun v _ => reads v)
  pass := passing
  zeroAddr := zeroAddr
  references := references

/-- If the original site's factor consists of the paid-site reads, their physical
gadget frequencies coincide with its complete tagged product for every numbered ID. -/
theorem paid_readback {Param : Type*} {m : ℕ} (selected : Fin m → Fin U) (g : Fin U) :
    ((List.ofFn fun i => (false,some (selected i).val)).filterMap Prod.snd).count g.val =
      (Diagonal.CellEntries.counters (∏ i, Diagonal.CellEntries.gadget (Param := Param) (selected i))).2 g :=
  Packing.PaidPhysical.observed_count selected ⟨Fin.val,Fin.val_injective⟩ g

/-- For a successful merged call, the integer sign is the product of the physical
site signs. In particular the positive checks and scalar-position reads of the tagged
grid and paid sites leave the passing assignment weight equal to one. -/
theorem CellRead.weight_one {Site : Type*} {U : ℕ} (c : CellRead Site U)
    (positive : ∀ v, ((c.observed v).map Prod.fst).foldl Bool.xor false = false) :
    c.directory.weight c.bank = 1 := by
  have merged (sites : List Site) : ((sites.flatMap c.observed).map Prod.fst).foldl Bool.xor false = false := by
    induction sites with
    | nil => rfl
    | cons v vs ih => simp [List.flatMap_cons,positive,ih]
  have nonzero := c.pass
  unfold Directory.weight at nonzero ⊢
  rw [c.reads] at nonzero ⊢
  simp only [merged, Bool.false_eq_true, ite_false] at nonzero ⊢
  split <;> simp_all

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end
