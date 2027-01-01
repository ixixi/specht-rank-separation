module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0205
public import OAI.Computability.BorderVNP.PlaneProof.S0012
public import OAI.Computability.BorderVNP.PlaneProof.S0236
public import OAI.Computability.BorderVNP.PlaneProof.S0198
public import OAI.Computability.BorderVNP.PlaneProof.S0155
public import OAI.Computability.BorderVNP.PlaneProof.S0164
public import OAI.Computability.BorderVNP.PlaneProof.S0137
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0173
public import OAI.Computability.BorderVNP.PlaneProof.S0221
public import OAI.Computability.BorderVNP.PlaneProof.S0206

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketSupplementalMemory

/-! # The patched descriptor image and the true spliced cell input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA CellSparse CellSparse.Packet

variable {w : ℕ} {Site : Type}

/-- Addresses outside both the merged count and the four reserved triples. -/
def Outside (l : Layout) (a : ℕ) : Prop := a ≠ l.merged ∧ (a < l.tail ∨ l.tail+12 ≤ a)

/-- The native count and descriptor prepass has no other memory effects. -/
theorem image_outside (l : Layout) (d : Data) (m : Memory w) {a : ℕ} (outside : Outside l a) :
    image l d m a = m a := by
  rw [image,putWords_outside,Function.update_of_ne outside.1]
  simpa [descriptors] using outside.2

/-- The actual native descriptor stores read back as natural values when all
declared addresses and counts fit the physical words. -/
theorem descriptor_read (l : Layout) (d : Data) (m : Memory w)
    (fit : ∀ x ∈ descriptors l d, x < 2^w) :
    WordsAt (readings (image l d m)) l.tail (descriptors l d) := by
  intro i
  change (putWords _ l.tail ((descriptors l d).map (DiagonalResidueRAM.word w)) (l.tail+i.val)).val = _
  have k : i.val < ((descriptors l d).map (DiagonalResidueRAM.word w)).length := by simpa only [List.length_map] using i.isLt
  have read := congrArg Fin.val (putWords_read (Function.update m l.merged (DiagonalResidueRAM.word w (d.geomCount+d.suppCount)))
    l.tail ((descriptors l d).map (DiagonalResidueRAM.word w)) ⟨i.val,k⟩)
  change (putWords _ _ _ (l.tail+i.val)).val = (((descriptors l d).map (DiagonalResidueRAM.word w))[i.val]).val at read
  simpa only [List.getElem_map,word_val _ _ (fit _ (List.getElem_mem i.isLt))] using read

/-- Scalar and address registers loaded by the prepass suffice for the descriptor
representability proof, even though the supplemental word count depends on the sidecars. -/
theorem descriptors_fit (l : Layout) (d : Data) (s : Bank w) (m : Memory w) (input : Input l d s m)
    (baseFit : d.geomBase+1+d.geomWords < 2^w) (hw : 0 < w) :
    ∀ x ∈ descriptors l d, x < 2^w := by
  have merged := input.merged.symm.trans_lt (s 5).isLt
  have extra := input.source.symm.trans_lt (s 3).isLt
  have words := input.suppWords.symm.trans_lt (m (l.counters+1)).isLt
  have report := input.report.symm.trans_lt (s 6).isLt
  have one : 1 < 2^w := Nat.one_lt_pow hw.ne' (by decide)
  intro x hx
  simp only [descriptors,List.mem_cons,List.not_mem_nil,or_false] at hx
  omega

private theorem append_words {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ}
    (hx : WordsAt mem a xs) (hy : WordsAt mem (a+xs.length) ys) : WordsAt mem a (xs++ys) := by
  intro i
  by_cases left : i.val < xs.length
  · simpa only [List.getElem_append_left left] using hx ⟨i.val,left⟩
  · have bound : i.val-xs.length < ys.length := by have h := i.isLt; simp only [List.length_append] at h; omega
    have h := hy ⟨i.val-xs.length,bound⟩
    simp only [List.getElem_append_right (by omega : xs.length ≤ i.val)]
    simpa only [show a+xs.length+(i.val-xs.length)=a+i.val by omega] using h

private theorem keepWords (l : Layout) (d : Data) (m : Memory w) (a : ℕ) (xs : List ℕ)
    (src : WordsAt (readings m) a xs) (away : ∀ i < xs.length, Outside l (a+i)) :
    WordsAt (readings (image l d m)) a xs := by
  intro i
  change (image l d m (a+i.val)).val = _
  rw [image_outside l d m (away _ i.isLt)]
  exact src i

private theorem keepChunk (l : Layout) (d : Data) (m : Memory w) (c : Chunk)
    (h : c.Stored (readings m)) (away : ∀ a, c.base ≤ a → a < c.endSource → Outside l a) :
    c.Stored (readings (image l d m)) := by
  cases c with
  | words a xs =>
    exact keepWords l d m a xs h (fun i hi => away (a+i) (Nat.le_add_right ..) (Nat.add_lt_add_left hi _))
  | box a H bs =>
    change ∀ j, a ≤ j → j < a+H+bs.length → Outside l j at away
    refine ⟨h.1,fun i => ?_, fun i => ?_⟩
    · change (image l d m (a+i.val)).val = _
      rw [image_outside l d m (away (a+i.val) (Nat.le_add_right ..) (by have := i.isLt; omega))]
      exact h.2.1 i
    · change (image l d m (a+H+i.val)).val = _
      rw [image_outside l d m (away (a+H+i.val) (by omega) (Nat.add_lt_add_left i.isLt _))]
      exact h.2.2 i

/-- The physical post-prepass memory satisfies the initializer input for the
merged typed directory. Public geometry and the true supplemental producer supply
separate word banks, and the count and four triples come from actual prepass stores. -/
theorem stored (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record) (m : Memory w)
    (report : l.reportWords = (fieldList vector p.reports).length)
    (endPrefix : p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length = l.tail)
    (prefixRows : WordsAt (readings m) p.descriptorBase (CellPacket.descriptors (prefixChunks p)))
    (boxes : ∀ c ∈ prefixChunks p, c.Stored (readings m))
    (geom : WordsAt (readings m) base (fieldList record p.rows++fieldList vector p.reports))
    (supp : WordsAt (readings m) l.supplement (extra.flatMap record))
    (external : CompactWrite.Source m p.externalBase p.external)
    (prefixAway : ∀ i < (CellPacket.descriptors (prefixChunks p)).length, Outside l (p.descriptorBase+i))
    (boxAway : ∀ c ∈ prefixChunks p, ∀ a, c.base ≤ a → a < c.endSource → Outside l a)
    (geomAway : ∀ i < (fieldList record p.rows++fieldList vector p.reports).length, Outside l (base+i))
    (suppAway : ∀ i < (extra.flatMap record).length, Outside l (l.supplement+i))
    (extAway : ∀ i < p.external.length, Outside l (p.externalBase+i))
    (countApart : l.merged < l.tail ∨ l.tail+12 ≤ l.merged)
    (countFit : p.rows.length+extra.length < 2^w)
    (descFit : ∀ x ∈ descriptors l (measured base p.rows extra), x < 2^w) :
    (task l p base extra).Stored (image l (measured base p.rows extra) m) := by
  let d := measured base p.rows extra
  let mt := image l d m
  have gs := keepWords l d m base _ geom geomAway
  have gs' : WordsAt (readings mt) base ([p.rows.length] ++
      ((p.rows.flatMap record)++fieldList vector p.reports)) := gs
  have ts : WordsAt (readings mt) (base+1) ((p.rows.flatMap record)++fieldList vector p.reports) := gs'.right
  have use := keepWords l d m _ _ supp suppAway
  have merge : (image l d m l.merged).val = p.rows.length+extra.length := by
    rw [image,putWords_outside,Function.update_self,word_val]
    · rfl
    · exact countFit
    · simpa [descriptors] using countApart
  constructor
  · change WordsAt (readings mt) p.descriptorBase
      ((prefixChunks p ++ tailChunks l p base extra).flatMap Chunk.descriptor)
    rw [List.flatMap_append]
    apply append_words (keepWords l d m _ _ prefixRows prefixAway)
    change WordsAt (readings mt) (p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length) (CellPacket.descriptors (tailChunks l p base extra))
    rw [endPrefix,tail_descriptors l p base extra report]
    exact descriptor_read l d m descFit
  · intro c hc
    change c ∈ prefixChunks p ++ tailChunks l p base extra at hc
    rcases List.mem_append.mp hc with hp | ht
    · exact keepChunk l d m c (boxes c hp) (boxAway c hp)
    · simp only [tailChunks,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · change WordsAt (readings mt) l.merged [p.rows.length+extra.length]
        intro i
        change (image l d m (l.merged+i.val)).val = [p.rows.length+extra.length][i.val]
        simp [merge]
      · exact ts.left
      · exact use
      · exact ts.right
  · intro i hi
    change (image l d m (p.externalBase+i)).val = _
    rw [image_outside l d m (extAway i hi)]
    exact external i hi

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedBatchScan

/-! # Running every prepared typed cell of the current team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {base count : ℕ}

private theorem start (s : Bank w) (m : Memory w) (seven : 7 < 2^w)
    (width : (s 40).val=w) (table : (s 41).val=base) (length : (s 42).val=count) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready base count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    have hw : w ≠ 0 := by rintro rfl; simp at seven
    simp [setup,Code.block,Code.safeReadOnly]
    omega
  obtain ⟨es,t,r,h,hr⟩ := setup.runReadOnly pub macros m s safe
  refine ⟨es,t,r,h,?_⟩
  change readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧
    readings t 44 = _ ∧ readings t 47 = _
  rw [hr]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readings,width,table,length]

/-- Sum of fetch, private input assembly, public pointer publication and loop guard ticks. -/
def rowCharge (cost : ℕ → ℕ) (i : ℕ) := fetch.slots + cost i + publish.slots + 1

private theorem loop_run (m : Memory w) (tasks : ℕ → Task)
    (space : base+7*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) base i ∧ (tasks i).callRow+2 < 2^w ∧
      (tasks i).cell.Stored (written m tasks i) ∧ (tasks i).cell.Room w)
    (i : ℕ) (le : i ≤ count) (s : Bank w) (ready : Ready base count i s) :
    ∃ es t, Runs pub macros (.whileLt 43 42 body) s (written m tasks i) es t (written m tasks count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧ Ready base count count t := by
  by_cases last : i = count
  · subst i
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by rw [ready.2.2.1,ready.2.2.2.1]; omega
    exact ⟨_,s,.whileDone guard,by change 1 ≤ _; omega,ready⟩
  · have lt : i < count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by rwa [ready.2.2.1,ready.2.2.2.1]
    obtain ⟨row,fit,data,room⟩ := rows i lt
    obtain ⟨es,u,r,h,hu⟩ := body_run (pub := pub) (macros := macros) (tasks i) s (written m tasks i) ready row lt space fit data room
    obtain ⟨fs,z,next,hn,hz⟩ := loop_run m tasks space rows (i+1) lt u hu
    refine ⟨_,z,.whileStep guard r next,?_,hz⟩
    change 1+traceCost (es++fs) ≤ _
    rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
      sum_eq_sum_Ico_succ_bot lt]
    dsimp only [rowCharge] at hn ⊢
    omega
termination_by count-i

/-- The exact row-by-row native execution writes the true compact argument pointer
and length into each indicated call directory row at its own chronological step. -/
theorem scan_run (s : Bank w) (m : Memory w) (tasks : ℕ → Task)
    (seven : 7 < 2^w) (width : (s 40).val=w) (table : (s 41).val=base) (length : (s 42).val=count)
    (space : base+7*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) base i ∧ (tasks i).callRow+2 < 2^w ∧
      (tasks i).cell.Stored (written m tasks i) ∧ (tasks i).cell.Room w) :
    ∃ es t, Runs pub macros scan s m es t (written m tasks count) ∧
      traceCost es ≤ setup.slots + (∑ j ∈ range count, rowCharge (fun k => (tasks k).cell.cost w) j) + 1 ∧ Ready base count count t := by
  obtain ⟨es,u,r,h,hu⟩ := start (pub := pub) (macros := macros) s m seven width table length
  obtain ⟨fs,z,next,hn,hz⟩ := loop_run (pub := pub) (macros := macros) m tasks space rows 0 (Nat.zero_le _) u hu
  refine ⟨_,z,r.seq next,?_,hz⟩
  rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at hn
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionJointRate

/-! # Uniform startup and common-prefix charges for the stretched batch in §11

The binary packet contains the residue board, its query addresses, the 81 scalar
extension words and the distinguished live index. The common physical prefix gains
one branch bit and one subtotal field for every team and every coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM ResidueRates Diagonal Filter

/-- Number of new broadcast bits for the mode and all teams' rectangular count vectors. -/
def subtotalPrefix (teams : ℕ) (x : ReaderSizes) := 1+teams*((x.h+x.labels)*x.tally)

/-- Bits and native ticks of the physical startup, native matrix reader, and common
subtotal fields are bounded by a polynomial in the staged-reader charge and team count. -/
theorem ReferencePacket.staged_budget {g v : ℕ} (teams : ℕ) (x : ReaderSizes)
    (base entry : ℕ) (c : BooleanTranscript.Circuit (Fin x.publicBits ⊕ Fin v) g)
    (src : Fin x.publicBits → ℕ) (extension : Fin 81 → Word x.word)
    (star : Fin ((x.h+2)*x.pin) → Bool) :
    let p := ReferencePacket.ofCircuit base entry c src extension star
    p.bits.length + jointBudget p.bits.length x.word + x.stagedCharge g + subtotalPrefix teams x ≤
      10000*(teams+1)*(x.stagedCharge g+1)^2 := by
  intro p
  let C := x.stagedCharge g
  have paid := ReferencePacket.joint_charge_le base entry c src extension star
  change jointBudget p.bits.length x.word + p.bits.length ≤
    4096*(x.word+1)*(g+x.publicBits+(x.h+2)*x.pin+1) at paid
  have hg : g+x.publicBits ≤ C := by dsimp [C,ReaderSizes.stagedCharge]; omega
  have hp : (x.h+2)*x.pin ≤ x.publicBits := by dsimp only [ReaderSizes.publicBits]; omega
  have hh : (x.h+x.labels)*x.tally ≤ x.publicBits := by dsimp only [ReaderSizes.publicBits]; omega
  have hw : x.word ≤ C := by
    have sq := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+g+x.word+1)
    dsimp [C,ReaderSizes.stagedCharge]
    omega
  have pm : 4096*(x.word+1)*(g+x.publicBits+(x.h+2)*x.pin+1) ≤ 8192*(C+1)^2 := by
    calc
      _ ≤ 4096*(C+1)*(2*(C+1)) := by gcongr; omega
      _ = _ := by ring
  have ct : teams*((x.h+x.labels)*x.tally) ≤ teams*C := Nat.mul_le_mul_left teams (by omega)
  change p.bits.length + jointBudget p.bits.length x.word + C + (1+teams*((x.h+x.labels)*x.tally)) ≤ _
  change _ ≤ 10000*(teams+1)*(C+1)^2
  calc
    _ ≤ 8192*(C+1)^2 + C+1+teams*C := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le (teams*C*C)]

/-- Every fixed polynomial stage certificate on the §9 chart yields room for the actual
joint processor packet, the live/reference indices and all team subtotals, uniformly in
their values. Multiplying the total charge by any fixed factor still fits the batch. -/
theorem eventually_joint_reader {σ ρ : ℝ} (hs : 0 < σ) (hgap : σ < ρ) (factor A B C D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (teams T g v : ℕ) (x : ReaderSizes),
      teams ≤ adviceScale σ ρ n → T ≤ B*(adviceScale σ ρ n+1)^D → x.stagedCharge g ≤ A*(T+1)^C →
      ∀ (base entry : ℕ) (c : BooleanTranscript.Circuit (Fin x.publicBits ⊕ Fin v) g)
        (src : Fin x.publicBits → ℕ) (extension : Fin 81 → Word x.word) (star : Fin ((x.h+2)*x.pin) → Bool),
        let p := ReferencePacket.ofCircuit base entry c src extension star
        factor*(p.bits.length + jointBudget p.bits.length x.word + x.stagedCharge g + subtotalPrefix teams x)
          < stretch ρ n := by
  let T (M : ℕ) := B*(M+1)^D
  let K (M : ℕ) := A*(T M+1)^C
  let cost (M : ℕ) := factor*(10000*(M+1)*(K M+1)^2)
  have ht : PolynomiallyBounded T := (PolynomiallyBounded.const B).mul
    ((PolynomiallyBounded.id.add (.const 1)).pow D)
  have hk : PolynomiallyBounded K := (PolynomiallyBounded.const A).mul ((ht.add (.const 1)).pow C)
  have hc : PolynomiallyBounded cost := (PolynomiallyBounded.const factor).mul
    (((PolynomiallyBounded.const 10000).mul (PolynomiallyBounded.id.add (.const 1))).mul ((hk.add (.const 1)).pow 2))
  obtain ⟨a,b,hab⟩ := hc.exists_global_bound
  filter_upwards [advice_polynomial_lt_batch hs hgap (a*2^b) b,eventually_ge_atTop 1] with n bound hn
  intro teams t g v x hteams hT hstage base entry c src extension star p
  let M := adviceScale σ ρ n
  have hM : 1 ≤ M := by dsimp only [M,adviceScale]; omega
  have htM : t ≤ T M := hT
  have charge : x.stagedCharge g ≤ K M := hstage.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ htM) _))
  have estimate := ReferencePacket.staged_budget teams x base entry c src extension star
  change p.bits.length + jointBudget p.bits.length x.word + x.stagedCharge g + subtotalPrefix teams x ≤ _ at estimate
  calc
    _ ≤ factor*(10000*(teams+1)*(x.stagedCharge g+1)^2) := Nat.mul_le_mul_left factor estimate
    _ ≤ cost M := by dsimp only [cost]; gcongr
    _ ≤ a*(M+1)^b := hab M
    _ ≤ a*(2*M)^b := by gcongr; omega
    _ = (a*2^b)*M^b := by rw [mul_pow,Nat.mul_assoc]
    _ < stretch ρ n := bound

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPrivateTranslate

/-! # Fixed private translation from sparse typed packets to the cell evaluator

The initial packet holds one copy of each original site table and contains
no generator program. The deterministic private machine resolves the public
box references, constructs the repeated-site and profile checks, and prints
the specialized compact validator. Its input and output registers are
separate from the external wire bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The compiler bounds a profile's selector width by the number of stored
terms. Every profile generated from a crossing decomposition satisfies this bound. -/
def checkedProgram (D : Directory) (k : ℕ) : Stmt :=
  .seq (.loop (.lit k) (.fixed .guess))
    (.seq D.clipProfiles.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards))

/-- On the paper's profile encodings, the checked program equals the full signed validator. -/
theorem checkedProgram_eq (D : Directory) (k : ℕ) (h : D.ProfileWidths) :
    checkedProgram D k = D.program k := by
  rw [checkedProgram,D.clipProfiles_eq h]
  rfl

/-- Real procedure constructing every signed site-box fragment in scan order. -/
noncomputable def factorSweep : Statement Typed.directory (fun D => sweep (factorBody 0) D.blocks 0) :=
  Local.sweepStmt .signed (Procedure.identity Typed.directory)
    (Procedure.constant Typed.directory Local.paramsCode (0,0,0))

/-- Real procedure that prints the gadget-identifier range check with the actual
number of reported positions. -/
noncomputable def rangeSweep : Statement Typed.directory Directory.rangeGuard := by
  let count := (Procedure.listLength Typed.naturals []).comp getReports
  exact Local.sweepStmt .range (Procedure.identity Typed.directory)
    (count.pair (Procedure.constant Typed.directory (prodCode Nat.bits Nat.bits) (0,0)))

/-- The private guessing prefix depends only on the binary wire-count field. -/
noncomputable def guessPrefix : Statement Nat.bits (fun k => .loop (.lit k) (.fixed .guess)) :=
  loopStmt (litAddr (Procedure.identity Nat.bits)) (constStmt Nat.bits (.fixed .guess))

/-- All physical validity and sign checks on the isolated typed directory. -/
noncomputable def checkStmt : Statement Typed.directory (fun D =>
    .seq D.clipProfiles.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards)) :=
  seqStmt getRecordGuards (seqStmt factorSweep
    (seqStmt rangeSweep (subtotalGuardsStmt (Procedure.identity Typed.directory))))

/-- Native deterministic code constructs the complete compact validator on
the actual typed registers. All loop bounds and offsets depend on the data. -/
noncomputable def programStmt : Statement Typed.input (fun x => checkedProgram x.2 x.1) :=
  seqStmt (guessPrefix.comp (Procedure.first Nat.bits Typed.directory))
    (checkStmt.comp (Procedure.second Nat.bits Typed.directory))

/-- Full physical procedure, starting on the sparse wire packet itself. -/
noncomputable def compiler : Procedure (fun x : ℕ × Directory => bits x.2 x.1) id
    (fun x => CellMacro.Generator.serialized 8 (checkedProgram x.2 x.1)) :=
  programStmt.comp Native.decoder

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open VPVNP.RAMTape

/-- One fixed finite stack procedure consumes the packet and returns the
chronological serialized program on the output register. -/
noncomputable def translate : Fragment IO :=
  (PrivateProcedure.call Packet.Emit.compiler IO.row).seq (Fragment.moveWord .row .out)

/-- Actual per-input private time, including both moves between clean stack banks. -/
noncomputable def translateClock (D : Directory) (k : ℕ) : ℕ :=
  Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length +
    16*(serialized 8 (Packet.Emit.checkedProgram D k)).length + 18

/-- Starting from a well-formed sparse cell packet, the actual finite translator
returns the complete requested program and retains all external wire values. -/
theorem translate_run (D : Directory) (k : ℕ) (ext : List Bool) (widths : D.ProfileWidths) :
    ∃ t ≤ translateClock D k, translate.Runs t (io (Packet.bits D k) ext [])
      (io [] ext (serialized 8 (D.program k))) := by
  let out := serialized 8 (Packet.Emit.checkedProgram D k)
  let s := io (Packet.bits D k) ext []
  have hc := Packet.Emit.compiler.ticks_cost (k,D)
  obtain ⟨t,ht,hr⟩ := PrivateProcedure.call_runs Packet.Emit.compiler IO.row hc s rfl
  have hrow : Function.update s IO.row out = io out ext [] := by
    funext p
    cases p <;> rfl
  change (PrivateProcedure.call Packet.Emit.compiler IO.row).Runs t s (Function.update s IO.row out) at hr
  rw [hrow] at hr
  obtain ⟨u,hu,hm⟩ := Fragment.moveWord_run (src:=IO.row) (dst:=IO.out) (by decide) (io out ext []) rfl
  have hout : Function.update (Function.update (io out ext []) IO.row []) IO.out out = io [] ext out := by
    funext p
    cases p <;> rfl
  change (Fragment.moveWord IO.row IO.out).Runs u (io out ext [])
    (Function.update (Function.update (io out ext []) IO.row []) IO.out out) at hm
  rw [hout] at hm
  refine ⟨t+u, ?_, ?_⟩
  · change t ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length+8*out.length+12 at ht
    change u ≤ 2*(4*out.length+3) at hu
    change t+u ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length + 16*out.length + 18
    omega
  · have h := Fragment.runs_seq _ _ hr hm
    simpa only [translate,s,out,Packet.Emit.checkedProgram_eq D k widths] using h

end CellPrivate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellRecordEmitPhysicalCost

/-! # Public-record construction on the physical private clock

The complete directory can grow quadratically in the cell's load. A single
profile record is polylogarithmic for the fixed paid crossing dictionary.
Only that smaller word reaches the profile serializer. Consequently the
exponent in the load is twenty, independent of the profile leaf's clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- An arbitrary binary width scale can be used for the bounded metadata fields;
the exponent in the physical cell size is the fixed value twenty. -/
theorem getRecordGuards_meter_physical (B j : ℕ) : ∃ K k : ℕ, ∀ (D : Directory) (M E L : ℕ),
    1 ≤ L → (Typed.directory D).length ≤ B*(M+E+1)^2*L^j → RowInputs D (B*L^j) →
    getRecordGuards.meter D ≤ K*(M+E+1)^20*L^k := by
  obtain ⟨C,hC⟩ := getRecordGuards_cost
  let d := smallGuard.bound.natDegree
  let a := smallGuard.bound.eval 1*(B+1)^d
  let c := 2*B+a+4
  let e := j*(d+1)
  refine ⟨2*C*c^10+2*B+1,e*10,?_⟩
  intro D M E L hL hd hr
  let N := M+E+1
  let Z := N^2*L^e
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hp : 1 ≤ Z := Nat.mul_pos (Nat.one_le_pow _ _ hN) (Nat.one_le_pow _ _ hL)
  have hj : j ≤ e := Nat.le_mul_of_pos_right _ (by omega)
  have hjd : j*d ≤ e := by dsimp [e]; rw [Nat.mul_succ]; omega
  have hpow (k : ℕ) (hk : k ≤ e) : L^k ≤ Z := (Nat.pow_le_pow_right (by omega) hk).trans
    (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hN))
  have hplus : B*L^j+1 ≤ (B+1)*L^j := by
    rw [Nat.succ_mul]
    have := Nat.one_le_pow j L hL
    omega
  have heval : smallGuard.bound.eval (B*L^j) ≤ a*Z := by
    apply (Procedure.clock_eval_pow ..).trans
    calc _ ≤ smallGuard.bound.eval 1*((B+1)*L^j)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hplus _)
         _ = a*L^(j*d) := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]
         _ ≤ _ := Nat.mul_le_mul_left _ (hpow _ hjd)
  have hdata : (Typed.directory D).length ≤ B*Z :=
    hd.trans (by dsimp [Z,N]; rw [Nat.mul_assoc]; gcongr)
  have hscale : recordScale D (B*L^j) ≤ c*Z := by
    have h₁ := Nat.mul_le_mul_left B (hpow _ hj)
    dsimp [recordScale,c]
    nlinarith only [hdata,heval,h₁,hp]
  have hZ : Z^10 = N^20*L^(e*10) := by
    rw [show Z = N^2*L^e from rfl,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  have h₁ := (hC D (B*L^j) hr).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hscale 10))
  rw [Nat.mul_pow,hZ,← Nat.mul_assoc] at h₁
  have hdom : Z ≤ N^20*L^(e*10) := by
    rw [← hZ]
    exact Nat.le_self_pow (by decide) _
  have hdata' := hdata.trans (Nat.mul_le_mul_left B hdom)
  have h1 : 1 ≤ N^20*L^(e*10) := hp.trans hdom
  have ho := getRecordGuards.output_length_le_cost D
  unfold Procedure.meter
  change _ ≤ (2*C*c^10+2*B+1)*N^20*L^(e*10)
  rw [Nat.mul_assoc (2*C*c^10+2*B+1),Nat.add_mul,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_assoc 2 C (c^10),Nat.mul_assoc 2 (C*c^10),Nat.mul_assoc 2 B]
  dsimp only [id_eq] at ho ⊢
  omega

/-- The stored one-copy mass, numerical field bounds, and fixed field count of each
physical record suffice for the clock of the native serializer. -/
theorem getRecordGuards_meter_of_fields (A B j R : ℕ) : ∃ K k : ℕ, ∀ (D : Directory) (p M E U n : ℕ),
    D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
    (∀ r ∈ D.records, (Packet.record r).length ≤ R) →
    getRecordGuards.meter D ≤ K*(M+E+1)^20*(n.size+1)^k := by
  let c₁ := 300*(8*A+4)*(B.size+j+1)
  let c₂ := (64*R+3)*(B.size+j+1)
  let c := max c₁ c₂
  obtain ⟨K,k,h⟩ := getRecordGuards_meter_physical c 1
  refine ⟨K,k,fun D p M E U n hs hstore hr hu hrows => h D M E (n.size+1) (by omega) ?_ ?_⟩
  · rw [pow_one]
    have ht := typed_directory_length_static D p hs hstore hr hu
    change (Typed.directory D).length ≤ c₁*(M+1)^2*(n.size+1) at ht
    exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left ..)
      (Nat.pow_le_pow_left (by omega) 2)))
  · rw [pow_one]
    intro r hx
    apply (rowInputs_of_fields D p hr hrows r hx).trans
    have hw := CellMacro.Generator.size_of_polynomial_field hu
    have hw' : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_succ B.size]
      omega
    calc
      _ ≤ (64*R+3)*((B.size+j+1)*(n.size+1)) := Nat.mul_le_mul_left _ hw'
      _ = c₂*(n.size+1) := (Nat.mul_assoc ..).symm
      _ ≤ c*(n.size+1) := Nat.mul_le_mul_right _ (le_max_right ..)

/-- The public pass also works with a binary width bound directly, allowing
record addresses to depend on both the base input and the stretching factor. -/
theorem getRecordGuards_meter_of_width (A B j R : ℕ) :
    ∃ K k : ℕ, 0 < K ∧ 0 < k ∧ ∀ (D : Directory) (p M E U L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      1 ≤ L → U.size+1 ≤ B*L^j → (∀ r ∈ D.records, (Packet.record r).length ≤ R) →
      getRecordGuards.meter D ≤ K*(M+E+1)^20*L^k := by
  let c₁ := 300*(8*A+4)*B
  let c₂ := (64*R+3)*B
  let c := max c₁ c₂
  obtain ⟨K,k,h⟩ := getRecordGuards_meter_physical c j
  refine ⟨K+1,k+1,by omega,by omega,?_⟩
  intro D p M E U L hs hm hr hL hw hrows
  apply (h D M E L hL ?_ ?_).trans
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_right hL (by omega))
  · apply (typed_directory_length D p hr).trans
    have hW := words_length_from_static D p hs hm
    calc _ ≤ 300*((8*A+4)*(M+1)^2)*(B*L^j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW) hw
         _ = c₁*(M+1)^2*L^j := by dsimp [c₁]; ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_left (by omega) _))
  · intro r hx
    apply (rowInputs_of_fields D p hr hrows r hx).trans
    calc _ ≤ (64*R+3)*(B*L^j) := Nat.mul_le_mul_left _ hw
         _ = c₂*L^j := (Nat.mul_assoc ..).symm
         _ ≤ c*L^j := Nat.mul_le_mul_right _ (le_max_right ..)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellBoxSpanStatic

/-! # Static bound for source and resolved box words

Resolving a reference may repeat a one-copy table. Its output length is charged
to the directory's resolved box mass. Together with the complete typed input
this controls the actual cost of reference resolution and the visit counter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Static size of the source and resolved one-copy block tables combined. -/
theorem blockSpan_static_le (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (hraw : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) :
    blockSpan D ≤ (300*(8*A+4)+8*A)*(B.size+j+1)*(M+1)^2*(n.size+1) := by
  have hs₁ := typed_directory_length_static D p hs hstore hraw hu
  have hs₂ := resolved_length_le D hraw
  have hb := CellMacro.Generator.size_of_polynomial_field hu
  have hwidth : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  have hm : M+1 ≤ (M+1)^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ M+1) (by decide : 1 ≤ 2)
  have hbox := hs.boxes.trans (Nat.mul_le_mul_left A hm)
  unfold blockSpan
  calc _ ≤ 300*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1)+8*D.boxMass*(U.size+1) :=
           Nat.add_le_add hs₁ hs₂
       _ ≤ 300*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1)+8*(A*(M+1)^2)*((B.size+j+1)*(n.size+1)) :=
           Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hbox) hwidth) _
       _ = _ := by ring

/-- A fixed clock of degree `d` on the actual combined table lengths incurs degree
`2*d` in the local load and degree `d` in the global binary width. -/
theorem meter_static_of_blockSpan {β : Type} {eb : β → List Bool} {f : Directory → β}
    {d : ℕ} {prog : Procedure Typed.directory eb f} (hp : Procedure.Measured blockSpan d prog id)
    (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      prog.meter D ≤ C*(M+1)^(2*d)*(n.size+1)^d := by
  obtain ⟨K,hK⟩ := hp
  let T := (300*(8*A+4)+8*A)*(B.size+j+1)
  refine ⟨(K+1)*(T+1)^d,by positivity,?_⟩
  intro D p M U n hs hstore hraw hu
  have hb := blockSpan_static_le D p hs hstore hraw hu
  let L := (M+1)^2*(n.size+1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hspan : blockSpan D+1 ≤ (T+1)*L := by
    change blockSpan D ≤ T*(M+1)^2*(n.size+1) at hb
    rw [Nat.mul_assoc] at hb
    change blockSpan D ≤ T*L at hb
    rw [Nat.add_mul,Nat.one_mul]
    omega
  calc prog.meter D ≤ K*(blockSpan D+1)^d := hK D
       _ ≤ (K+1)*((T+1)*L)^d := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hspan d)
       _ = (K+1)*(T+1)^d*(M+1)^(2*d)*(n.size+1)^d := by
          simp only [L,Nat.mul_pow,← pow_mul,Nat.mul_assoc]

/-- Clock for the physical visit-count subroutine, with one coefficient valid for all
directories, private-wire counts and local loads at these fixed scale parameters. -/
theorem getVisitCount_meter_static (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      getVisitCount.meter D ≤ C*(M+1)^60*(n.size+1)^30 :=
  meter_static_of_blockSpan measured_getVisitCount A B j

/-- The physical reference-resolution procedure has the same clock exponents. -/
theorem getBlocks_meter_static (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      getBlocks.meter D ≤ C*(M+1)^60*(n.size+1)^30 :=
  meter_static_of_blockSpan measured_getBlocks A B j

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalSweepMeter

/-! # Operational clock for traversing resolved private boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- One actual box traversal, including index preparation, global prefix computation,
the chosen fragment printer, storage of compact output prefixes and concatenation.
A degree-fourteen per-fragment charge is sufficient, even when used as the bound
on the emitted fragment's own bit length. -/
theorem sweepPrinter_meter (mode : Pass) :
    ∃ K : ℕ, ∀ (x : SweepInput) (P : ℕ),
      (∀ i : Fin x.2.blocks.length, (fragment mode).meter (visit x i x.2.blocks[i]) ≤
        P*(sweepSpan x+1)^14) →
      (sweepPrinter mode).meter x ≤ K*(P+1)^2*(sweepSpan x+1)^31 := by
  let dir := Procedure.second paramsCode Typed.directory
  let rows := getBlocks.comp dir
  let step := (fragment mode).comp visitPacket
  let emit := fun (x : SweepInput) (i : ℕ) (b : BoxBlock) =>
    b.fragment (((x.2.blocks.take i).map fun z => z.copies*z.factors.length).sum) (body mode x.1)
  obtain ⟨G,hG⟩ := measured_sweepBlocks
  obtain ⟨V,hV⟩ := measured_visitPacket
  obtain ⟨Q,hQ⟩ := meter_sequenceMapIdx sweepCode blockCode (⟨0,0,0,[]⟩ : BoxBlock)
  let J := 6*(V*3^30+1)
  refine ⟨Q*(G+J+4^9+64+1),?_⟩
  intro x P hP
  let t := sweepSpan x+1
  let n := x.2.blocks.length
  let a := (prodCode sweepCode (listCode blockCode) (x,x.2.blocks)).length
  let z := (P+1)^2*t^30
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hm (i j : ℕ) (h : i ≤ j) : t^i ≤ t^j := Nat.pow_le_pow_right ht h
  have hz : t^30 ≤ z := by
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hpt : P*t^14 ≤ z := Nat.mul_le_mul (by nlinarith only [Nat.zero_le (P*P)]) (hm 14 30 (by decide))
  have hn : n+1 ≤ t := by
    have h := list_length_le_code blockCode x.2.blocks
    dsimp only [n,t,sweepSpan,blockSpan]
    omega
  have ha : a+1 ≤ 4*t := by
    change (prodCode (prodCode paramsCode Typed.directory) (listCode blockCode) (x,x.2.blocks)).length+1 ≤ _
    rw [prodCode,pairBits_length,prodCode,pairBits_length]
    dsimp only [t,sweepSpan,blockSpan]
    omega
  have hstep (i : Fin x.2.blocks.length) : step.cost (x,i.val,(x.2.blocks[i.val]'i.isLt)) ≤ J*z := by
    let arg := (x,i.val,(x.2.blocks[i.val]'i.isLt))
    have h₁ := Procedure.meter_comp (fragment mode) visitPacket arg
    have hv := (hV arg).trans (Nat.mul_le_mul_left V (Nat.pow_le_pow_left (visitSpan_le x i) 30))
    rw [Nat.mul_pow,←Nat.mul_assoc] at hv
    change visitPacket.meter arg ≤ V*3^30*t^30 at hv
    have hv' := hv.trans (Nat.mul_le_mul_left (V*3^30) hz)
    have hf := (hP i).trans hpt
    change (fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt)) ≤ z at hf
    change step.meter arg ≤ 6*(visitPacket.meter arg+(fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt))) at h₁
    exact (Procedure.cost_le_meter step arg).trans (h₁.trans (by
      change _ ≤ 6*(V*3^30+1)*z
      rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add hv' hf)))
  have hword (i : Fin x.2.blocks.length) :
      (CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length ≤ P*t^14 := by
    have h := (fragment mode).words_le_meter (visit x i (x.2.blocks[i.val]'i.isLt))
    have hf := hP i
    change _+(CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length+1 ≤ _ at h
    exact (show (CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length ≤
      (fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt)) by omega).trans hf
  have hseq := hQ (f:=emit) rows step x hword hstep
  let span := Procedure.tabSpan (prodCode sweepCode (listCode blockCode)) n (x,x.2.blocks) (P*t^14)
  have ht₁ : t ≤ t^15 := by simpa only [pow_one] using hm 1 15 (by decide)
  have hspan : span ≤ 8*(P+1)*t^15 := by
    change a+n+(n+1)*(P*t^14+1)+1 ≤ _
    calc
      _ ≤ 4*t+t+t*(P*t^14+1)+1 := by
        have hp := Nat.mul_le_mul_right (P*t^14+1) hn
        omega
      _ = 6*t+P*t^15+1 := by ring
      _ ≤ 7*t^15+P*t^15 := by omega
      _ ≤ 8*(P+1)*t^15 := by nlinarith only [Nat.zero_le (P*t^15),Nat.zero_le (t^15)]
  have hspan₂ := Nat.pow_le_pow_left hspan 2
  rw [show (8*(P+1)*t^15)^2 = 64*z by dsimp [z]; ring] at hspan₂
  have ha₉ := Nat.pow_le_pow_left ha 9
  rw [Nat.mul_pow] at ha₉
  have ha' := ha₉.trans (Nat.mul_le_mul_left (4^9) ((hm 9 30 (by decide)).trans hz))
  have hone : 1 ≤ z := (Nat.one_le_pow _ _ ht).trans hz
  have hrow := (hG x).trans (Nat.mul_le_mul_left G hz)
  change rows.meter x ≤ G*z at hrow
  have hwork : J*z+(a+1)^9+span^2+1 ≤ (J+4^9+64+1)*z := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hscaled := Nat.mul_le_mul hn hwork
  have hbase := Nat.le_mul_of_pos_left z (show 0 < t from ht)
  have htotal : rows.meter x+(n+1)*(J*z+(a+1)^9+span^2+1) ≤
      (G+J+4^9+64+1)*(t*z) := by
    have hR := hrow.trans (Nat.mul_le_mul_left G hbase)
    rw [Nat.mul_left_comm t (J+4^9+64+1)] at hscaled
    rw [show G+J+4^9+64+1=G+(J+4^9+64+1) by omega,Nat.add_mul G]
    exact Nat.add_le_add hR hscaled
  unfold sweepPrinter
  rw [Procedure.meter_congrFun]
  apply hseq.trans
  change Q*(rows.meter x+(n+1)*(J*z+(a+1)^9+span^2+1)) ≤ Q*(G+J+4^9+64+1)*(P+1)^2*t^31
  rw [← show Q*((G+J+4^9+64+1)*(t*z)) = Q*(G+J+4^9+64+1)*(P+1)^2*t^31 by dsimp only [z]; ring]
  exact Nat.mul_le_mul_left Q htotal

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalBlockCost

/-! # Sharp native cost of printing one prepared private box

The box is traversed once in factor order. Only the one-copy bodies are printed under
the loop header. At each ordinal the call sends the prepared scalar header and that
factor's own table to the local printer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

private abbrev ctxCode := prodCode paramsCode fieldsCode
private abbrev tailCode := prodCode Nat.bits (listCode Typed.factor)

private noncomputable abbrev copiesP :=
  (Procedure.first Nat.bits (listCode Typed.factor)).comp (Procedure.second ctxCode tailCode)

private noncomputable abbrev factorsP :=
  (Procedure.second Nat.bits (listCode Typed.factor)).comp (Procedure.second ctxCode tailCode)

private theorem fields_read (x : BlockData) : copiesP.meter x ≤ 4000*((blockDataCode x).length+1) ∧
    factorsP.meter x ≤ 4000*((blockDataCode x).length+1) := by
  have h := Procedure.meter_second ctxCode tailCode x
  have c := Procedure.meter_first Nat.bits (listCode Typed.factor) x.2
  have f := Procedure.meter_second Nat.bits (listCode Typed.factor) x.2
  have hc := Procedure.meter_comp (Procedure.first Nat.bits (listCode Typed.factor)) (Procedure.second ctxCode tailCode) x
  have hf := Procedure.meter_comp (Procedure.second Nat.bits (listCode Typed.factor)) (Procedure.second ctxCode tailCode) x
  change copiesP.meter x ≤ 6*(_+(Procedure.first Nat.bits (listCode Typed.factor)).meter x.2) at hc
  change factorsP.meter x ≤ 6*(_+(Procedure.second Nat.bits (listCode Typed.factor)).meter x.2) at hf
  change _ ≤ 300*((blockDataCode x).length+1) at h
  have hw : (tailCode x.2).length ≤ (blockDataCode x).length := by
    simp only [blockDataCode,tailCode,prodCode,pairBits_length]; omega
  change _ ≤ 10*((tailCode x.2).length+1) at c
  change _ ≤ 300*((tailCode x.2).length+1) at f
  omega

set_option maxHeartbeats 2400000 in
/-- A prepared block costs one indexed traversal of its one-copy factor list.
The separate input-sensitive local printer bound is required only for the factors
actually present at their real ordinals. -/
theorem blockPrinter_meter (mode : Pass) : ∃ K : ℕ, ∀ (x : BlockData) (P : ℕ),
    (∀ i : Fin x.2.2.length, (printer mode).meter (x.1,i.val,(x.2.2[i.val]'i.isLt)) ≤ P) →
    (blockPrinter mode).meter x ≤ K*(x.2.2.length+1)*((blockDataCode x).length+1)^9*(P+1)^2 := by
  obtain ⟨I,item⟩ := itemPacket_measured
  obtain ⟨M,seqBound⟩ := meter_sequenceMapIdx blockDataCode Typed.factor (Factor.truth [] [])
  let row := (printer mode).comp itemPacket
  let tree := fun (b : BlockData) (j : ℕ) (f : Factor) => body mode b.1.1 f
    (index (b.1,j,f) 0) (offset (b.1,j,f) 0) (.index 0)
  let cmds := sequenceMapIdx (f:=tree) (.truth [] []) factorsP row
  let overhead := 48*I+4^9+4043
  let hdr := 10^19*(4001+layoutSize (.lit 0))
  refine ⟨10^20*(hdr+M*overhead+1),?_⟩
  intro x P hP
  let S := (blockDataCode x).length+1
  let N := x.2.2.length
  let D := S^9*(P+1)^2
  let Z := (N+1)*D
  let R := prodCode blockDataCode (listCode Typed.factor)
  have hs : 0 < S := Nat.zero_lt_succ _
  have hlist : (listCode Typed.factor x.2.2).length+1 ≤ S := by
    simp only [S,blockDataCode,prodCode,pairBits_length]; omega
  have hn : N+1 ≤ S := by have := list_length_le_code Typed.factor x.2.2; dsimp [N]; omega
  have hraw : (R (x,x.2.2)).length+1 ≤ 4*S := by
    change (pairBits (blockDataCode x) (listCode Typed.factor x.2.2)).length+1 ≤ _
    rw [pairBits_length]
    dsimp only [S] at hlist ⊢; omega
  have hw (i : Fin x.2.2.length) :
      (prodCode blockDataCode (prodCode Nat.bits Typed.factor) (x,i.val,(x.2.2[i.val]'i.isLt))).length+1 ≤ 8*S := by
    have hb : i.val.bits.length ≤ i.val := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have ht := code_le_of_mem Typed.factor (List.getElem_mem (l:=x.2.2) i.isLt)
    have hi := i.isLt
    change (pairBits (blockDataCode x) (pairBits i.val.bits (Typed.factor (x.2.2[i.val]'i.isLt)))).length+1 ≤ _
    rw [pairBits_length,pairBits_length]
    dsimp only [S] at hn hlist ⊢; omega
  let C := 6*(8*I*S+P)
  have rcost (i : Fin x.2.2.length) : row.cost (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ C := by
    have it := (item (x,i.val,(x.2.2[i.val]'i.isLt))).trans (by
      simpa only [pow_one] using Nat.mul_le_mul_left I (hw i))
    have hp := hP i
    have hm := Procedure.meter_comp (printer mode) itemPacket (x,i.val,(x.2.2[i.val]'i.isLt))
    change row.meter (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ 6*(itemPacket.meter (x,i.val,(x.2.2[i.val]'i.isLt))+
      (printer mode).meter (x.1,i.val,(x.2.2[i.val]'i.isLt))) at hm
    change itemPacket.meter (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ I*(8*S) at it
    apply (Procedure.cost_le_meter ..).trans hm |>.trans
    rw [show C=6*(I*(8*S)+P) by dsimp [C]; ring]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add it hp)
  have rout (i : Fin x.2.2.length) : (serialized 8 (tree x i (x.2.2[i.val]'i.isLt))).length ≤ P := by
    have h := Procedure.words_le_meter (printer mode) (x.1,i.val,(x.2.2[i.val]'i.isLt))
    change _+(serialized 8 (tree x i (x.2.2[i.val]'i.isLt))).length+1 ≤ _ at h
    have := hP i
    omega
  have seq := seqBound (f:=tree) factorsP row x rout rcost
  change cmds.meter x ≤ M*(factorsP.meter x+(N+1)*(C+((R (x,x.2.2)).length+1)^9+
    (Procedure.tabSpan R N (x,x.2.2) P)^2+1)) at seq
  have sD : S ≤ D := (show S ≤ S^9 from by simpa only [pow_one] using (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos P) _))
  have powD : S^9 ≤ D := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos P) _)
  have pD : P+1 ≤ D := (show P+1 ≤ (P+1)^2 from by simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.succ_pos P) (show 1 ≤ 2 by decide))).trans
    (Nat.le_mul_of_pos_left _ (pow_pos hs _))
  have hC : C ≤ (48*I+6)*D := by
    have hi := Nat.mul_le_mul_left I sD
    dsimp [C]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    omega
  have hR : ((R (x,x.2.2)).length+1)^9 ≤ 4^9*D := by
    have h := Nat.pow_le_pow_left hraw 9
    rw [Nat.mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ powD)
  have hS : Procedure.tabSpan R N (x,x.2.2) P ≤ 6*(S*(P+1)) := by
    have hmul := Nat.mul_le_mul_right (P+1) hn
    have hle : S ≤ S*(P+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos P)
    unfold Procedure.tabSpan; omega
  have hS2 : (Procedure.tabSpan R N (x,x.2.2) P)^2 ≤ 36*D := by
    calc _ ≤ (6*(S*(P+1)))^2 := Nat.pow_le_pow_left hS 2
         _ = 36*(S^2*(P+1)^2) := by ring
         _ ≤ 36*D := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs (by decide)))
  have dpos : 1 ≤ D := hs.trans_le sD
  have dZ : D ≤ Z := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hx := fields_read x
  have hv : C+((R (x,x.2.2)).length+1)^9+(Procedure.tabSpan R N (x,x.2.2) P)^2+1
      ≤ (48*I+4^9+43)*D := by
    simp only [Nat.add_mul] at hC ⊢
    norm_num at hR ⊢
    omega
  have hsum := Nat.mul_le_mul_left (N+1) hv
  rw [Nat.mul_left_comm (N+1) (48*I+4^9+43) D] at hsum
  change _ ≤ (48*I+4^9+43)*Z at hsum
  have hf : factorsP.meter x ≤ 4000*Z := hx.2.trans (Nat.mul_le_mul_left _ (sD.trans dZ))
  have hv' : factorsP.meter x+(N+1)*(C+((R (x,x.2.2)).length+1)^9+(Procedure.tabSpan R N (x,x.2.2) P)^2+1)
      ≤ overhead*Z := by dsimp [overhead]; simp only [Nat.add_mul] at hsum ⊢; omega
  have hc := seq.trans (Nat.mul_le_mul_left M hv')
  have hl := meter_litAddr copiesP x
  have cp := hx.1.trans (Nat.mul_le_mul_left 4000 (sD.trans dZ))
  have hhdr : addrMeter (litAddr copiesP) x ≤ hdr*Z := by
    have hsmall := Nat.le_mul_of_pos_right (layoutSize (.lit 0)) (dpos.trans dZ)
    dsimp [hdr]
    simp only [Nat.mul_assoc,Nat.add_mul]
    omega
  have hloop := meter_loopStmt (litAddr copiesP) cmds x
  change (blockPrinter mode).meter x ≤ 10^20*(addrMeter (litAddr copiesP) x+cmds.meter x+1) at hloop
  apply hloop.trans
  have hb : addrMeter (litAddr copiesP) x+cmds.meter x+1 ≤ (hdr+M*overhead+1)*Z := by
    rw [← Nat.mul_assoc] at hc
    simp only [Nat.add_mul,Nat.one_mul]; omega
  calc 10^20*(addrMeter (litAddr copiesP) x+cmds.meter x+1) ≤ 10^20*((hdr+M*overhead+1)*Z) := Nat.mul_le_mul_left _ hb
       _ = _ := by dsimp [Z,D,N,S]; ring

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSubtotalInputs

/-! # Inputs and compact output lengths of individual reported subtotal rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- The actual native child invoked by the subtotal pass at one indexed report. -/
noncomputable def reportRow :
    Statement (prodCode Typed.directory (prodCode Nat.bits Typed.naturals))
      (fun x => Gadget.row x.1 x.2.1 x.2.2) := by
  let env := Procedure.first Typed.directory (prodCode Nat.bits Typed.naturals)
  let entry := Procedure.second Typed.directory (prodCode Nat.bits Typed.naturals)
  exact gadgetRowStmt ((Procedure.identity Typed.directory).comp env)
    ((Procedure.first Nat.bits Typed.naturals).comp entry) ((Procedure.second Nat.bits Typed.naturals).comp entry)

private theorem piece_length {T : Type} (f : T → List Bool) (xs : List T) (x : T) (hx : x ∈ xs) :
    (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at hx
  | cons t ts ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Nat.le_add_right ..
    · exact (ih hm).trans (Nat.le_add_left ..)

/-- The serialization of each report row is a contiguous component of the full
private directory serialization. Consequently a size bound on the whole directory
also bounds every true output retained during indexed report compilation. -/
theorem reportRow_output_length (D : Directory) (p : ℕ) (i : Fin D.reportedCounts.length) :
    (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ (serialized 8 (D.program p)).length := by
  have hr : Gadget.row D i D.reportedCounts[i] ∈ D.reportedCounts.zipIdx.map (fun z => Gadget.row D z.2 z.1) :=
    List.mem_map.mpr ⟨(D.reportedCounts[i],i.val),List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt),rfl⟩
  have hs : (serialized 8 (Gadget.row D i D.reportedCounts[i])).length ≤ (serialized 8 D.subtotalGuards).length := by
    rw [Directory.subtotalGuards,serialized_sequence_list]
    exact piece_length _ _ _ hr
  apply hs.trans
  simp only [Directory.program,Directory.checkAssignment,Directory.countGuards,serialized,wire,records_append,List.length_append]
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellGadgetRowCost

/-! # The physical charge of one reported subtotal row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0249 (rectangle)

variable {A : Type} {ea : A → List Bool} {dir : A → Directory} {label : A → ℕ} {bits : A → List ℕ}

/-- Total size of the fixed generator templates used to allocate and consume one
local prefix-count rectangle. -/
def scopedGlue : ℕ := layoutSize (.lit 0) + (serialized 8 (.fixed .guess)).length +
  (serialized 8 (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))).length+1

private theorem scoped_nat {a b c d e f g h m n u w : ℕ}
    (ha : a ≤ 10^19*(m+w+1)) (hb : b ≤ 3*(u+w+1)) (hc : c ≤ 3*(u+w+1))
    (hd : d ≤ 10^20*(a+b+1)) (he : e ≤ 10^20*(a+c+1))
    (hf : f ≤ 10^12*(n+e)) (hg : g ≤ 10^12*(d+f)) (hh : h = g) :
    h ≤ 10^70*(m+n+u+w+1) := by omega

/-- Scoping local flags has affine overhead in the actual scalar and statement
calls. Both fixed loop bodies are printed once, regardless of flag count. -/
theorem meter_scopedFlags {n : A → ℕ} {s : A → Stmt} (hn : Procedure ea Nat.bits n)
    (hs : Statement ea s) (x : A) :
    (scopedFlags hn hs).meter x ≤ 10^70*(hn.meter x+hs.meter x+(ea x).length+scopedGlue+1) := by
  let bound := litAddr hn
  let begin := constStmt ea (.fixed .guess)
  let finish := constStmt ea (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))
  let firstLoop := loopStmt bound begin
  let finalLoop := loopStmt bound finish
  let rest := seqStmt hs finalLoop
  apply scoped_nat (a := addrMeter bound x) (b := begin.meter x) (c := finish.meter x)
    (d := firstLoop.meter x) (e := finalLoop.meter x) (f := rest.meter x) (g := (seqStmt firstLoop rest).meter x)
  · apply (meter_litAddr hn x).trans
    apply Nat.mul_le_mul_left
    unfold scopedGlue; omega
  · apply (meter_constStmt ea _ x).trans
    apply Nat.mul_le_mul_left
    unfold scopedGlue; omega
  · apply (meter_constStmt ea _ x).trans
    apply Nat.mul_le_mul_left
    unfold scopedGlue; omega
  · exact meter_loopStmt ..
  · exact meter_loopStmt ..
  · exact meter_seqStmt ..
  · exact meter_seqStmt ..
  · rfl

/-- All genuine child invocations of a reported row, measured on their actual
words. The count and rectangular-scratch routines are charged on one binary
number. The factor sweep and terminal printer each use their own localized input. -/
noncomputable def rowCharge (D : Directory) (i : ℕ) (bs : List ℕ) : ℕ :=
  let cap := D.visitCount
  let aux := (cap+1)*(cap+1)
  getVisitCount.meter D + gadgetRectangle.meter cap + gadgetInit.meter cap +
  (Local.sweepPrinter .gadget).meter ((cap,aux,i),D) + Finish.printer.meter (0,aux,cap,bs)

private theorem row_nat {G R I S F A B C N W Z V K P T Q U Y H : ℕ}
    (hA : A ≤ 6*(N+G)) (hB : B ≤ 6*(A+R)) (hC : C ≤ 3*(Z+1))
    (hP : P ≤ 2*10^9*(B+V)) (hT : T ≤ 2*10^9*(A+P))
    (hQ : Q ≤ 2*10^9*(T+N)) (hU : U ≤ 6*(Q+S))
    (hY : Y ≤ 10^32*(C+B+A+K+F)) (hH : H ≤ 6*(A+I)) :
    10^70*(B+10^12*(H+10^12*(U+Y))+Z+W+1) ≤
      10^140*(N+V+K+Z+W+(G+R+I+S+F)+1) := by omega

/-- The actual full row printer has affine overhead in its genuine local
subcalls, with no polynomial evaluated on the ambient directory by the
constant-size scalar or local finish printers. -/
theorem gadgetRow_meter_le (hd : Procedure ea Typed.directory dir) (hi : Procedure ea Nat.bits label)
    (hs : Procedure ea Typed.naturals bits) (x : A) :
    (gadgetRowStmt hd hi hs).meter x ≤ 10^140*(hd.meter x+hi.meter x+hs.meter x+
      (ea x).length+scopedGlue+rowCharge (dir x) (label x) (bits x)+1) := by
  let D := dir x
  let c := D.visitCount
  let a := (c+1)*(c+1)
  let i := label x
  let bs := bits x
  let cp := getVisitCount.comp hd
  let ax := rectangle cp
  let zero := constant ea Nat.bits 0
  let ai := ax.pair hi
  let ps := cp.pair ai
  let args := ps.pair hd
  let sweep := Local.sweepStmt .gadget hd ps
  let term := Finish.localStmt zero ax cp hs
  let init := gadgetInit.comp cp
  let tail := seqStmt sweep term
  let check := seqStmt init tail
  have h₁ : cp.meter x ≤ 6*(hd.meter x+getVisitCount.meter D) := meter_comp ..
  have h₂ : ax.meter x ≤ 6*(cp.meter x+gadgetRectangle.meter c) := meter_comp ..
  have hz : zero.meter x ≤ 3*((ea x).length+1) := by
    simpa only [show (0 : ℕ).bits = [] by rfl,List.length_nil,Nat.add_zero] using meter_constant ea Nat.bits 0 x
  have hf : term.meter x ≤ 10^32*(zero.meter x+ax.meter x+cp.meter x+hs.meter x+
    Finish.printer.meter (0,a,c,bs)) := Finish.local_meter ..
  have hi' : init.meter x ≤ 6*(cp.meter x+gadgetInit.meter c) := meter_comp ..
  have hs' : sweep.meter x ≤ 6*(args.meter x+(Local.sweepPrinter .gadget).meter ((c,a,i),D)) :=
    meter_comp ..
  have htail := meter_seqStmt sweep term x
  have hcheck := meter_seqStmt init tail x
  have hscope := meter_scopedFlags ax check x
  apply hscope.trans
  have htail' : tail.meter x ≤ _ := htail
  have hcheck' : check.meter x ≤ 10^12*(init.meter x+10^12*(sweep.meter x+term.meter x)) :=
    hcheck.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left htail' _))
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left hcheck' _) _) _) _)).trans
  exact row_nat h₁ h₂ hz (meter_pair ax hi x) (meter_pair cp ai x) (meter_pair ps hd x) hs' hf hi'

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
