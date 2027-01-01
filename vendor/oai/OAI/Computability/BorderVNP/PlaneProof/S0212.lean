module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0204
public import OAI.Computability.BorderVNP.PlaneProof.S0153
public import OAI.Computability.BorderVNP.PlaneProof.S0068
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0205
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0147
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0172
public import OAI.Computability.BorderVNP.PlaneProof.S0175

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPreparedDeckTransport

/-!
# Exact deck transport for prepared geometric bin counts

A whole-pack motion sends its old tile to the tile obtained by left
multiplication by its deck translation. Reading a bank at the new tile
therefore uses the inverse translation on the old address. The same
identity identifies the rational circuit mean with the actual geometric
sample law, including the speed permutation and all the Hecke words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Hecke Crossing Epoch PackMotions Packing SeedIntervals PackedDeckMean PackedDeckEnergy
open scoped Classical BorderVNP.Epoch.Cube

variable {D d n copies q m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

/-- Count covariance under the left posttranslation in the actual sample tag. -/
theorem translated_count (i : Fin copies) (c : MotionCandidate (lattice 1) elliptic (Cube D) n)
    (t g : Cube D → Deck d) (b : B.Bin) :
    count (input i).layout (B.tag input active kind lift i (c.1,c.2,t)) (g,b) =
    count (input i).layout (B.tag input active kind lift i (c.1,c.2,1)) (t⁻¹*g,b) := by
  simp only [count_eq_sum]
  apply Finset.sum_congr rfl
  intro edge _
  by_cases ha : active i edge = true
  · simp [tag,sampledBin,ha,sampleAddress,shiftedAddress,Prod.ext_iff,eq_inv_mul_iff_mul_eq]
  · simp [tag,sampledBin,ha]

variable (enum : Fin q ≃ Cube D) (index : Fin m ≃ MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- The finite array's actual candidate counts, before the deck pullback. -/
noncomputable def deckCounts (i : Fin copies) (j : Fin m) (b : B.Bin) (g : Fin q → Deck d) : ℕ :=
  count (input i).layout (B.tag input active kind lift i ((index j).1,(index j).2,1)) (g ∘ enum.symm,b)

/-- Turn the array's pullback into the corresponding forward physical posttranslation. -/
def deckSample (s : Fin m × (Fin q → Deck d)) : PackSample (lattice 1) elliptic (Cube D) d n :=
  ((index s.1).1,(index s.1).2,(s.2 ∘ enum.symm)⁻¹)

/-- Counts from the selected samples add up exactly to the updated circuit bank. -/
theorem joint_deck_count (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck d)
    (g : Fin q → Deck d) (b : B.Bin) :
    count (parallelPacks input).layout (jointBin input (B.tag input active kind lift)
      (fun i => deckSample enum index (choice i,deck i))) (g ∘ enum.symm,b) =
      ∑ i, B.deckCounts input active kind lift enum index i (choice i) b (deck i*g) := by
  rw [joint_count]
  apply Finset.sum_congr rfl
  intro i _
  have eq := B.translated_count input active kind lift i (index (choice i))
    ((deck i ∘ enum.symm)⁻¹) (g ∘ enum.symm) b
  rw [inv_inv] at eq
  exact eq

private theorem mean_reindex {J T G H : Type*} [Fintype J] [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃ H) (prob : J → ℚ) (C : J → T → H → ℕ) (b : T) (x : H) :
    mean prob C b x = mean prob (fun j t g => C j t (e g)) b 1 := by
  rw [mean_eq,mean_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [e.sum_comp (fun z => (C j b z : ℚ)),Fintype.card_congr e]

private theorem indexed_mean {I T : Type} [Fintype I] [inst : DecidableEq I]
    (label : Fin m ≃ MotionCandidate (lattice 1) elliptic I n)
    (C : Fin m → T → (I → Deck d) → ℕ) (b : T) (x : I → Deck d) :
    (∑ s : PackSample (lattice 1) elliptic I d n, packWeight (lattice 1) elliptic s *
      (C (label.symm (s.1,s.2.1)) b (s.2.2⁻¹*x) : ℚ)) =
      mean (fun j => motionProbability (lattice 1) elliptic (label j)) C b x := by
  have he : inst = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  subst inst
  exact indexed_pack_mean_eq (lattice 1) elliptic label C b x

/-- The actual geometric bin mean, after reindexing the coordinate and candidate
sets, is the average of the circuit's real motion means. -/
theorem deck_binMean (g : Fin q → Deck d) (b : B.Bin) :
    binMean input (B.tag (d := d) (n := n) input active kind lift) (sampleProb d n) (g ∘ enum.symm,b) =
      (∑ i, motionMean (motionWeight (fun _ => fun j => motionProbability (lattice 1) elliptic (index j)))
        (moved (B.deckCounts input active kind lift enum index)) i (g,b)) / copies := by
  let C (i : Fin copies) (j : Fin m) (b : B.Bin) (x : Cube D → Deck d) :=
    count (input i).layout (B.tag input active kind lift i ((index j).1,(index j).2,1)) (x,b)
  let prob (j : Fin m) := motionProbability (lattice 1) elliptic (index j)
  let key := enum.arrowCongr (Equiv.refl (Deck d))
  unfold binMean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have total : (∑ s : PackSample (lattice 1) elliptic (Cube D) d n,
      packWeight (lattice 1) elliptic s *
        (count (input i).layout (B.tag input active kind lift i s) (g ∘ enum.symm,b) : ℚ)) =
      mean prob (C i) b (g ∘ enum.symm) := by
    refine Eq.trans ?_ (indexed_mean index (C i) b (g ∘ enum.symm))
    apply Finset.sum_congr rfl
    rintro ⟨π,v,t⟩ _
    congr 2
    have hj := index.apply_symm_apply (π,v)
    simpa only [C,hj] using B.translated_count input active kind lift i (π,v) t (g ∘ enum.symm) b
  have changeKey := mean_reindex key prob (C i) b (g ∘ enum.symm)
  rw [changeKey] at total
  have realTotal := congrArg ((↑) : ℚ → ℝ) total
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast] at realTotal
  exact realTotal.trans (mean_cast (fun _ => prob) (B.deckCounts input active kind lift enum index) i (g,b))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryRuntime

/-! # Quantitative cost of the actual generator and interpreter on one cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro CellMacro.Generator

/-- Elementary private steps after loading the compact program, including the reversal
that puts the emitted bytecode into the order expected by the interpreter. -/
noncomputable def generatedWork (s : Stmt) :=
  scanCost (jobs (clocks 8) 8 s []) + (2*work s []+1) + budget (s.expand [])

private theorem field_scale (D : Directory) (p M E : ℕ)
    (h : D.CompactFields p (4*(M+E+1)^3)) :
    (D.program p).field ≤ (10000*6^3)*(M+E+1)^9 := by
  let x := M+E+1
  have h1 : 1 ≤ x^3 := Nat.one_le_pow _ _ (by dsimp [x]; omega)
  have hu : 4*x^3+2 ≤ 6*x^3 := by omega
  apply (D.program_field_le p h).trans
  calc 10000*(4*x^3+2)^3 ≤ 10000*(6*x^3)^3 := by gcongr
       _ = _ := by rw [mul_pow,← pow_mul]; exact (Nat.mul_assoc ..).symm

private theorem trip_product (a p x : ℕ) :
    (a*x^9)^3*(p*x^2) = a^3*p*x^29 := by ring

private theorem runtime_product (a b x l : ℕ) :
    1000*(a*(x^2*l))*(b*x^30) = (1000*a*b)*x^32*l := by ring

/-- A fixed power of the binary input width bounds all expression calls. The physical
local load and delivered bits enter with degree at most 32, including private loop scans
and signed interpretation. -/
theorem directory_runtime_polynomial (A : ℕ) :
    ∃ C k : ℕ, 0 < k ∧ ∀ n M E p : ℕ, M ≤ n → E ≤ n → ∀ D : Directory,
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      generatedWork (D.program p) ≤ C*(M+E+1)^32*(n.size+1)^k := by
  let f := 10000*6^3
  let g := f*2^9
  obtain ⟨T,k,_,hk,vis⟩ := visitClock_polynomial_fields 8 3 2 g 9 g 9
  obtain ⟨P,_,syntaxBound⟩ := uniform_program_input_size A
  let V := P+T+7*(g.size+9)+4
  let W := 30000*6^10
  let Z := (f+2)^3*P+W
  refine ⟨1000*V*Z+7*W+3,k,hk,fun n M E p hMn hEn D st hf hr hg => ?_⟩
  let s := D.program p
  let x := M+E+1
  let L := n.size+1
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hL : 1 ≤ L := by dsimp [L]; omega
  have powx (j : ℕ) : 1 ≤ x^j := Nat.one_le_pow j x hx
  have powL : 1 ≤ L^k := Nat.one_le_pow k L hL
  have Lk : L ≤ L^k := by simpa only [pow_one] using Nat.pow_le_pow_right hL hk
  have hfield : s.field ≤ f*x^9 := field_scale D p M E hf
  have hglobal : s.field ≤ g*(n+2)^9 := by
    apply hfield.trans
    have hx' : x ≤ 2*(n+2) := by dsimp [x]; omega
    calc f*x^9 ≤ f*(2*(n+2))^9 := by gcongr
         _ = _ := by rw [mul_pow]; exact (Nat.mul_assoc ..).symm
  have hsize : s.field.size ≤ (g.size+9)*L := by
    have hh := size_of_polynomial_field hglobal
    change s.field.size ≤ g.size+9*L at hh
    rw [Nat.add_mul]
    exact hh.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hL) _)
  have hvisit : (visitClock 8 3).eval (visitWidth s.field s.field s.lexical) ≤ T*L^k := by
    apply ((visitClock 8 3).monotone ?_).trans (vis n s.field s.field hglobal hglobal)
    have hh := D.program_lexical_le p
    change 1+s.field.size+s.field.size+s.lexical ≤ 1+s.field.size+s.field.size+2
    exact Nat.add_le_add_left hh _
  obtain ⟨hm,hs⟩ := syntaxBound n M E p D hMn hEn st hf
  have hxM : M+1 ≤ x := by dsimp [x]; omega
  have hmass : s.mass ≤ P*x^2 := hm.trans (by gcongr)
  let t := x^2*L^k
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (powx 2) powL
  have hLt : L^k ≤ t := by dsimp [t]; exact Nat.le_mul_of_pos_left _ (powx 2)
  have hser : (serialized 8 s).length ≤ P*t := hs.trans (by dsimp [t]; rw [← Nat.mul_assoc]; gcongr)
  have hvt := hvisit.trans (Nat.mul_le_mul_left T hLt)
  have hst := hsize.trans (Nat.mul_le_mul_left _ (Lk.trans hLt))
  have hunit : visitSize 8 3 s.field s.lexical (serialized 8 s).length ≤ V*t := by
    dsimp only [visitSize,V]
    simp only [Nat.add_mul,Nat.mul_assoc] at hst ⊢
    omega
  have hu : 4*x^3+2 ≤ 6*x^3 := by have := powx 3; omega
  have he : work s [] ≤ W*x^30 := by
    apply (D.program_work_polynomial p [] _ hf hr hg).trans
    calc 30000*(4*x^3+2)^10 ≤ 30000*(6*x^3)^10 := by gcongr
         _ = _ := by rw [mul_pow,← pow_mul]; exact (Nat.mul_assoc ..).symm
  have hf' : s.field+2 ≤ (f+2)*x^9 := by rw [Nat.add_mul]; have := powx 9; omega
  have htrip : (s.field+2)^3*s.mass ≤ (f+2)^3*P*x^30 := by
    calc _ ≤ ((f+2)*x^9)^3*(P*x^2) := Nat.mul_le_mul (Nat.pow_le_pow_left hf' 3) hmass
         _ = (f+2)^3*P*x^29 := trip_product (f+2) P x
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (show 29 ≤ 30 by decide))
  have hchildren : (s.field+2)^3*s.mass+work s [] ≤ Z*x^30 := by
    rw [show Z*x^30 = (f+2)^3*P*x^30 + W*x^30 from Nat.add_mul ..]
    exact Nat.add_le_add htrip he
  have hscan := scanCost_le s 8 3 (D.program_fitsDepth p) (D.program_literalLoops p)
  have hrun : scanCost (jobs (clocks 8) 8 s []) ≤ (1000*V*Z)*x^32*L^k := by
    apply hscan.trans
    calc 1000*visitSize 8 3 s.field s.lexical (serialized 8 s).length*
          ((s.field+2)^3*s.mass+work s []) ≤ 1000*(V*t)*(Z*x^30) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hunit) hchildren
         _ = _ := runtime_product V Z x (L^k)
  let u := x^32*L^k
  have huu : 1 ≤ u := one_le_mul_of_one_le_of_one_le (powx 32) powL
  have he' : work s [] ≤ W*u := he.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hx
    (show 30 ≤ 32 by decide)).trans (Nat.le_mul_of_pos_right _ powL)))
  have hb : budget (s.expand []) ≤ 5*work s []+2 := budget_le _
  change scanCost (jobs (clocks 8) 8 s []) + (2*work s []+1) + budget (s.expand []) ≤
    (1000*V*Z+7*W+3)*x^32*L^k
  rw [Nat.mul_assoc,show x^32*L^k = u from rfl,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 7]
  rw [Nat.mul_assoc _ (x^32) (L^k)] at hrun
  change _ ≤ 1000*V*Z*u at hrun
  omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketInputSize

/-! # Physical length of a typed sparse cell packet

All boxes in the directory contribute, even if no public row uses them. The encoded
words also contain raw IDs and histogram values. Their binary widths are measured
before either the presence checks or the equality tests have been compiled.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open CellMacro.Generator RationalHitting.StackLanguage

/-- Static one-copy factor table mass of all *stored* boxes, including one header
per box, whether or not a public row refers to it. -/
def storedMass (D : Directory) : ℕ :=
  D.boxes.length + (D.boxes.map fun fs => (fs.map Factor.staticMass).sum).sum

private theorem flatMap_le {α β : Type} (xs : List α) (f : α → List β) (w : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ C*w x) : (xs.flatMap f).length ≤ C*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem factor_length_le (f : Factor) : (factor f).length ≤ 5*f.staticMass := by
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs =>
    simp [factor,vector,Factor.staticMass]
    nlinarith [Nat.zero_le (ws.length*rs.length)]
  | unary w p => rfl

private theorem record_length_le (r : Record) : (record r).length ≤ r.guardMassBound := by
  cases r with
  | zero c l p | equal c l p q | box id b c stride => simp [record,port,Record.guardMassBound]
  | profile c p w hist rs =>
    have hr := flatMap_le rs route (fun _ => 1) 8 (fun _ _ => le_rfl)
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at hr
    simp only [record,Record.guardMassBound,port,vector,fieldList,List.length_cons,List.length_append,List.length_nil]
    nlinarith [Nat.zero_le (w*hist.length),Nat.zero_le (w*rs.length)]

private theorem boxes_words_le (bs : List (List Factor)) :
    (bs.flatMap (fieldList factor)).length ≤
      bs.length + 5*(bs.map fun fs => (fs.map Factor.staticMass).sum).sum := by
  induction bs with
  | nil => simp
  | cons fs bs ih =>
    have h := flatMap_le fs factor Factor.staticMass 5 (fun f _ => factor_length_le f)
    simp only [List.flatMap_cons,List.length_append,fieldList,List.length_cons,List.map_cons,List.sum_cons] at ⊢
    omega

private theorem reports_words (reports : List (List ℕ)) :
    (reports.flatMap vector).length = reports.length + (reports.map List.length).sum := by
  induction reports with
  | nil => rfl
  | cons bs r ih => simp [vector,ih]; omega

/-- Number of transported scalar fields; all emitted private factors and public rows
are charged directly to the input that contains them. -/
theorem words_length_le (D : Directory) (p : ℕ) : (words D p).length ≤
    5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 := by
  have hb := boxes_words_le D.boxes
  have hr := flatMap_le D.records record Record.guardMassBound 1 (fun r _ => by simpa using record_length_le r)
  simp only [Nat.one_mul] at hr
  simp only [words,fieldList,List.length_append,List.length_cons,List.length_nil,
    storedMass,Directory.recordMass,Directory.reportWidth,reports_words]
  omega

private theorem scalar_records_le (ws : List ℕ) {L : ℕ} (h : ∀ x ∈ ws, x.size ≤ L) :
    (records (ws.map Nat.bits)).length ≤ ws.length*(2*L+2) := by
  induction ws with
  | nil => simp [records]
  | cons x ws ih =>
    have ht := ih fun y hy => h y (.tail _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.map_cons,records,List.length_cons,List.length_append,codeWord_length,Nat.size_eq_bits_len]
    rw [Nat.succ_mul ws.length]
    omega

/-- The numerical width factor accounts for uncompiled values of all transported words. -/
theorem bits_length_le (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (bits D p).length ≤ (5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4) *
      (2*(max 3 U).size+2) :=
  (scalar_records_le _ (fun x hx => Nat.size_le_size (words_bounded D p h x hx))).trans (Nat.mul_le_mul_right _ (words_length_le D p))

/-- A certified scalar count for the raw directory suffices directly; no unused tables
or zero-valued metadata may be omitted from that count. -/
theorem input_length_of_word_count (D : Directory) (p : ℕ) (ext : List Bool) {W U B j n : ℕ}
    (hw : (words D p).length ≤ W) (hwords : ∀ x ∈ words D p, x ≤ U) (hu : U ≤ B*(n+2)^j) :
    (input D p ext).length ≤ 4*W*(B.size+j+1)*(n.size+1) + 1 + ext.length := by
  have hsize := size_of_polynomial_field hu
  have hb : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at hsize ⊢
    omega
  have hd : 2*U.size+2 ≤ 2*((B.size+j+1)*(n.size+1)) := by
    simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left 2 hb
  have hs : (bits D p).length ≤ W*(2*((B.size+j+1)*(n.size+1))) :=
    (scalar_records_le _ (fun x hx => Nat.size_le_size (hwords x hx))).trans (Nat.mul_le_mul hw hd)
  rw [input,List.length_append,codeWord_length]
  calc
    _ ≤ 2*(W*(2*((B.size+j+1)*(n.size+1)))) + 1 + ext.length := by omega
    _ = _ := by ring

/-- Bounding all stored one-copy factors and the public rows bounds the number
of transported scalars quadratically in the local load scale. -/
theorem words_length_from_static (D : Directory) (p : ℕ) {A M : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) :
    (words D p).length ≤ (8*A+4)*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have hr := hstatic.records
  have hd := hstatic.digits
  have hl := hstatic.reports.trans (Nat.mul_le_mul_left A hX2)
  have hw : 5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 ≤
      (8*A+4)*X^2 := by
    change storedMass D ≤ A*X^2 at hstore
    change D.recordMass ≤ A*X^2 at hr
    change D.reportWidth ≤ A*X^2 at hd
    nlinarith only [hstore,hr,hd,hl,hX2,hX]
  exact (words_length_le D p).trans hw

/-- The true framed private input includes one copy of every external value. If its
source word fields have polynomial magnitude, their transport costs a single factor
of the binary input width. -/
theorem input_length_le_of_words (D : Directory) (p : ℕ) (ext : List Bool) {A M U B j n : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2)
    (hwords : ∀ x ∈ words D p, x ≤ U) (hu : U ≤ B*(n+2)^j) :
    (input D p ext).length ≤ (4*(8*A+4)*(B.size+j+1))*(M+1)^2*(n.size+1) + 1 + ext.length := by
  have h := input_length_of_word_count D p ext (words_length_from_static D p hstatic hstore) hwords hu
  apply h.trans_eq
  ring

/-- A source-level proof of the data-field bounds suffices for the physical input estimate. -/
theorem input_length_le (D : Directory) (p : ℕ) (ext : List Bool) {A M U B j n : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2)
    (hraw : RawFields D p U) (hu : U ≤ B*(n+2)^j) :
    (input D p ext).length ≤ (4*(8*A+4)*((B+3).size+j+1))*(M+1)^2*(n.size+1) + 1 + ext.length := by
  have hn : 1 ≤ (n+2)^j := Nat.one_le_pow _ _ (by omega)
  apply input_length_le_of_words _ _ _ hstatic hstore (words_bounded _ _ hraw)
  rw [Nat.add_mul]; omega

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankSiteOperands

/-! # The profile packet operands at their sewn cable addresses

The physical words in a seed packet are the matched count, histogram, site
staging offset and canonical cable bases in its owning cell. The geometry's
endpoint choices give the source spoke at the origin, and the destination
spoke and source feeder at every terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse BankCircuit BankJoint
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)

/-- The fine site of one inserted template node in the sewn layout. -/
def seedSite (v : TemplateSite e) : (G e p bin perm positive first q).Site := .inr ⟨a,v⟩

private noncomputable abbrev J := blocks p.layout bin perm m a
variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
variable (aux : (G e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)

/-- The actual raw operand vector at this seed, using its assigned merged box IDs. -/
noncomputable def physicalRaw : Raw e → ℕ
  | .inl i => i.elim (J p bin perm (m := m) a) (q a).val
  | .inr ⟨v,none⟩ =>
    let G := G e p bin perm positive first q
    let u : G.Site := .inr ⟨a,v⟩
    CellAddresses.siteBase G cell (cell u) siteID aux ⟨u,rfl⟩
  | .inr ⟨v,some none⟩ => boxID v
  | .inr ⟨v,some (some b)⟩ => (reference e v b).elim 0 fun z =>
    let G := G e p bin perm positive first q
    cableBase G cell aux edgeID portID (.inr (.inr ⟨a,z.1⟩)) z.2

variable (W : CellBanks (G e p bin perm positive first q) cell aux)

private noncomputable abbrev raw := physicalRaw e p bin perm positive first q a cell aux siteID edgeID portID boxID

/-- The address of a strided block lane in a packed cable is its contiguous physical offset. -/
theorem lane_add (base : ℕ) {c w : ℕ} (i : Fin c) (k : Fin w) :
    (⟨base,w,1⟩ : Port).atBit i k = base + (finProdFinEquiv (i,k)).val := by
  simp [Port.atBit,Nat.mul_comm,Nat.add_comm]
  omega

/-- The origin spoke read from the returned raw packet is the true physical selector of its sewn assignment. -/
theorem origin_spoke (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inl ())
    let x := originWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID)
    selector (A := e.count) (j := J p bin perm (m := m) a) (W.read v) (BankPacket.physicalPort m x (.inl t)) =
      selectors e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext i k
  apply congrArg finTwoEquiv.symm
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inl t⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u true,Nat.clog 2 e.count,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u true (finProdFinEquiv (i,k))

/-- The selected destination end of a spoke carries the actual terminal's selector blocks. -/
theorem terminal_spoke (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inr (.inl t))
    let x := terminalWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID) t
    selector (A := e.count) (j := J p bin perm (m := m) a) (W.read v)
        (BankPacket.physicalPort m x (.inr (.inl ()))) =
      selectors e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext i k
  apply congrArg finTwoEquiv.symm
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inl t⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u false,Nat.clog 2 e.count,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u false (finProdFinEquiv (i,k))

/-- The physical feeder starts at the terminal and has the source template's
copy order even when its count vanishes. -/
theorem terminal_feeders (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inr (.inl t))
    let x := terminalWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID) t
    feeders (b := m) (q a).val (W.read v) (fun u => BankPacket.physicalPort m x (.inr (.inr (.inr u)))) =
      feederBlocks e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext f i k
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inr (.inl (f,t))⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u true,m,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u true (finProdFinEquiv (i,k))

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSegmentLabels

/-!
# Jointly realized geometric labels for the public segment reader

The labels used by the fitted-pack and mean-coverage proofs can be chosen
to agree with the Boolean row circuit simultaneously on all active edges.
The enabled bit is computed from the original charge bit and the presence of
a segment tag, which removes coincident and unused cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog Crossing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
variable (catalogued : ∀ i v, relative d (sites i v) ∈ S)

/-- The two canonically encoded site payloads of an actual edge in one of the packs. -/
noncomputable def cableBits (i : Fin copies) (e : (input i).layout.Edge) :=
  endpointBits (sites i ((input i).layout.src e)) (sites i ((input i).layout.dst e))
    (catalogued i _) (catalogued i _)

/-- Fitted placement may use the exact type chosen by the circuit on every cable
of every pack. The two endpoints have a common integral lift with unchanged length. -/
theorem labels_of_typeRow {f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types}
    (row : TypeRow B d f)
    (positive : ∀ w : Active input active, sites w.1 ((input w.1).layout.src w.2.val) ≠
      sites w.1 ((input w.1).layout.dst w.2.val))
    (short : ∀ w : Active input active, dist (sites w.1 ((input w.1).layout.src w.2.val))
      (sites w.1 ((input w.1).layout.dst w.2.val)) ≤ 2*h) :
    ∃ L : Labels B input active sites, ∀ w : Active input active,
      f.eval (cableBits input sites catalogued w.1 w.2.val) = fun u => decide (u=L.kind w) := by
  have edge (w : Active input active) := row.2 _ _ (catalogued w.1 _) (catalogued w.1 _) (positive w) (short w)
  choose kind represented read using edge
  choose lift src dst len using represented
  exact ⟨⟨kind,lift,src,dst,fun w => (len w).symm.trans (kind w).val.dist_ends⟩,read⟩

/-- The enabled wire tests the original charge and the existence of a type bit.
The circuit shares its type outputs with the following motion table. -/
private noncomputable def enabledExpr {T : Type*} [Fintype T] {X : Type*} :
    Expr ((Unit ⊕ X) ⊕ T) :=
  .and (.input (.inl (.inl ()))) (Expr.disjoin (Finset.univ.toList.map fun t : T => .input (.inr t)))

private theorem enabledExpr_size {T X : Type*} [Fintype T] :
    (enabledExpr (T := T) (X := X)).size ≤ 2*Fintype.card T+3 := by
  let xs := Finset.univ.toList.map fun t : T => (Expr.input (.inr t) : Expr ((Unit ⊕ X) ⊕ T))
  have h := Expr.size_disjoin_le xs 1 fun z hz => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    rfl
  change 1+(Expr.disjoin xs).size+1 ≤ _
  dsimp [xs]
  simp [xs] at h
  omega

/-- Forward the type mask and compute one public activity bit from its presence. -/
noncomputable def markRow {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T) :
    Frame (Unit ⊕ X) (Unit ⊕ T) :=
  let typed := (f.subst (Frame.initial Sum.inr)).withInput
  let mark := (Frame.initial id).step fun _ : Unit => enabledExpr (T := T) (X := X)
  (parallelFrame mark (Frame.initial Sum.inr)).subst typed

/-- Gate cost of the charge-and-presence computation. -/
theorem markRow_size {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T) :
    (markRow f).size ≤ f.size + 2*Fintype.card T+3 := by
  have h := Frame.step_size_le (Frame.initial id) (fun _ : Unit => enabledExpr (T := T) (X := X))
    _ (fun _ => enabledExpr_size)
  simpa [markRow, Nat.add_assoc] using Nat.add_le_add_left h f.size

/-- The forwarded type bits are exactly the outputs of the geometric reader. -/
theorem markRow_tag {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T)
    (b : Bool) (x : X → Bool) (t : T) :
    (markRow f).eval (Sum.elim (fun _ => b) x) (.inr t) = f.eval x t := by
  have get : (Frame.initial (Sum.inr : X → Unit ⊕ X)).eval (Sum.elim (fun _ => b) x) = x :=
    funext fun _ => by simp
  simp [markRow,Frame.subst_eval,get,Frame.withInput_eval_inr]

/-- The presence bit ignores zero-length or uncharged wires and accepts every
charged wire carrying a catalog tag. -/
theorem markRow_enabled {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T)
    (b : Bool) (x : X → Bool) :
    (markRow f).eval (Sum.elim (fun _ => b) x) (.inl ()) = true ↔ b = true ∧ ∃ t, f.eval x t = true := by
  have get : (Frame.initial (Sum.inr : X → Unit ⊕ X)).eval (Sum.elim (fun _ => b) x) = x :=
    funext fun _ => by simp
  simp [markRow,Frame.subst_eval,get,Frame.step_eval,enabledExpr,Expr.eval,
    Expr.eval_disjoin_true,Frame.withInput_eval_inl,Frame.withInput_eval_inr]

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicScheduleLevels

/-!
# Congruence levels for every executed public histogram

An epoch's input depth is the preceding epoch's terminal depth. Within that
epoch the prepared word lengths determine each intermediate level, including
the two-word descent used by the executable segment and seed lookup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Adaptive Cover Packing TeamScales Filter
open scoped Classical

variable {rounds : ℕ} (word : Fin rounds → ℕ) (last : ℕ)

/-- Depth of the rounded site table after the indicated epoch. -/
def terminalDepth (start epoch : ℕ) :=
  start - Levels.totalDrop word last * (epoch+1)

/-- Congruence level of the seed directory at one combining node. -/
def seedDepth (start epoch : ℕ) (j : Fin rounds) :=
  Levels.level word (terminalDepth word last start epoch) last (j.val+1)+1

/-- At the actual rounded initial depth, all seed levels fit the initial
quotient. Every executed node has a positive auxiliary depth, satisfies its
fixed decoding cutoff, and uses the high input prescribed by the stage path. -/
theorem eventually_schedule_levels (I : Type*) [Fintype I] [Nonempty I] (cut : ℕ)
    {τ α : ℝ} (hτ : 0 ≤ τ)
    (hg : τ*Real.logb 2 ((CoverScale.factor I : ℝ)^Levels.totalDrop word last) ≤ α/10)
    (hα : α/10 < 9/10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth I r n
      (∀ t j, seedDepth word last start t j ≤ start+1) ∧
      ∀ t < epochs τ n, ∀ j : Fin rounds,
        ∃ d : ℕ, 1 ≤ d ∧ d+2*word j = seedDepth word last start t j ∧
          cut ≤ d+2*word j+2*word j ∧
          d+2*word j+2*word j = Levels.level word (terminalDepth word last start t) last j.val+1 := by
  let loss := Levels.totalDrop word last
  let bound := max loss (cut+2*Finset.univ.sup word)
  filter_upwards [CoverScale.eventually_depths I loss bound hτ hg hα] with n depth
  intro r hr start
  obtain ⟨hfloor,hstart,_,_,_⟩ := depth r hr
  change bound+1 ≤ start-loss*epochs τ n at hfloor
  change (start-loss*epochs τ n)+loss*epochs τ n = start at hstart
  have hls : loss ≤ start := (le_max_left _ _ : loss ≤ bound).trans (by omega)
  constructor
  · intro t j
    have once : loss ≤ loss*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have boundHigh : terminalDepth word last start t+loss ≤ start := by
      change start-loss*(t+1)+loss ≤ start
      omega
    have atStart := Levels.le_start word (terminalDepth word last start t) last (j.val+1)
    rw [Levels.start] at atStart
    exact Nat.succ_le_succ (atStart.trans boundHigh)
  · intro t ht j
    have used := Nat.mul_le_mul_left loss (show t+1 ≤ epochs τ n by omega)
    have terminal : bound+1 ≤ terminalDepth word last start t := by
      change bound+1 ≤ start-loss*(t+1)
      omega
    have wordCap := Finset.le_sup (f := word) (Finset.mem_univ j)
    have floorCap : cut+2*word j ≤ bound :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 wordCap) cut).trans (le_max_right _ _)
    have low := Levels.terminal_le word (terminalDepth word last start t) last (j.val+1)
    have step := Levels.step word (terminalDepth word last start t) last j
    let s := seedDepth word last start t j
    change _ = s+2*word j at step
    have good : cut+2*word j+1 ≤ s := by
      change _ ≤ Levels.level word (terminalDepth word last start t) last (j.val+1)+1
      omega
    exact ⟨s-2*word j,by omega,by omega,by omega,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewGlobalRecords

/-! # Total number of live exterior cable descriptors

The half-open address ranges of all processors fit inside the initial site
blocks. Counting the records in each block counts every occupied interval
twice, once at each of its ordered ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {R r : ℕ} (literal stride link g : ℕ)

/-- The site block of each stored end exists inside the public array of sites. -/
theorem fieldBlock_lt (V : ℕ) (hg : 0 < g) (fit : literal + R*link ≤ stride) (room : r*stride ≤ V*g)
    (c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link) (a : Bool) :
    (fieldBlock literal stride link g c a).2 < V := by
  let j : Fin (pieceWidth _ _ c) := ⟨0,pieceWidth_pos _ _ c⟩
  rw [fieldBlock_bit literal stride link g c a j]
  apply (Nat.div_lt_iff_lt_mul hg).mpr
  have h₁ := Nat.mul_le_mul_right link (Nat.succ_le_of_lt (fieldRank c.1.1 a).isLt)
  have h₂ := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt c.1.2.isLt)
  have h₃ := (pieceOffset _ _ c j).isLt
  rw [Nat.succ_mul] at h₁ h₂
  omega

/-- The true number of occupied cable intervals is at most twice the total
number of initial sites across the teams. -/
theorem physical_pieces_le (V : ℕ) (hg : 0 < g) (small : g ≤ link) (fit : literal + R*link ≤ stride)
    (room : r*stride ≤ V*g) :
    Fintype.card (Pieces (fieldStart (R := R) (r := r) literal stride link) g link) ≤ 2*((R+1)*V) := by
  let C := Pieces (fieldStart (R := R) (r := r) literal stride link) g link
  let addr (x : Bool × C) := fieldBlock literal stride link g x.2 x.1
  let loc (x : Bool × C) : Fin (R+1) × Fin V :=
    ((addr x).1,⟨(addr x).2,fieldBlock_lt _ _ _ _ V hg fit room x.2 x.1⟩)
  have iff (x : Bool × C) (y : Fin (R+1) × Fin V) : loc x = y ↔ addr x = (y.1,y.2.val) := by
    constructor
    · rintro rfl; rfl
    · intro h
      have ht := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      exact Prod.ext ht (Fin.ext hs)
  have hs (y : Fin (R+1) × Fin V) : (univ.filter fun x => loc x = y).card ≤ 4 := by
    simp only [iff]
    exact physical_ends_per_block (r := r) literal stride link g (by omega) hg small y.1 y.2.val
  have h : (∑ y : Fin (R+1) × Fin V, (univ.filter fun x => loc x = y).card) = 2*Fintype.card C := by
    simpa using sum_card_fiberwise_eq_card_filter (univ : Finset (Bool × C)) univ loc
  have hz := sum_le_sum fun y (_ : y ∈ univ) => hs y
  rw [h] at hz
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hz
  change Fintype.card C ≤ _
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalStagedChart

/-! # The same residue pin and native reader at a selected signed branch

The word program, Frobenius power and distinguished index precede the later
layout and its private term expansion. The scalar entries of the weighted
reader are exactly the chosen common shortening and cube entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResiduePins ResidueBox ResidueEntryInput
open DiagonalResidueRAM ResidueRates
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}

/-- The scalar read at a fixed shortening or cube table position in the chart field. -/
noncomputable def AdvisedBranch.gadgets (chart : AdvisedBranch R) : G.Entry ⊕ ι → chart.E :=
  algebraMap R.E₀ chart.E ∘ R.entry

variable {Pin Wire : Type} [Fintype Wire]

/-- For this distinguished index, the paper's unit-plus-column rule fails on
some live input of every exact path expansion of the substituted network. -/
def ColumnFailure {E : Type} [Field E] {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    (B : Module.Basis (Fin d) (ZMod p) E) (H Q : ℕ) (hQ : 0 < Q)
    (teams r k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (pairedTableParameters (k+1) s) → MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E)
    (star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H) : Prop :=
  let h := pairedTableParameters (k+1) s
  ∀ (layout : Fin teams × Fin r → Fin (k+1) → InputSlot Pin Wire)
    (encode : Index (Fin d) (Fin h) H → Pin → Bool) (Path : Index (Fin d) (Fin h) H → Type)
    [∀ i, Fintype (Path i)] (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
    (∀ i, numberedSubstituted E k s ord layout (encode i) =
      ∑ j, monomial (μ i j) (a i j)) →
    ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
      (if j = star then 1 else 0) + ∑ i, ∑ l, entryWeight p B H Q hQ g (μ i l) i j (a i l)

/-- A small border circuit supplies the branch separately via `common_reader_inputs`.
Every such branch with the proved numerical ceilings supplies a charged physical
reader at the very pin and power that rule out the live column identity. -/
theorem staged_chart_data (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ (Pin Wire : Type) [Fintype Wire] {q k s : ℕ}
      {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}
      (chart : AdvisedBranch R) (teams r multBits tally word T : ℕ),
      ReaderInputs chart teams r multBits T → tally ≤ T → word ≤ T →
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI := Fintype.ofFinite chart.E
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      let h := pairedTableParameters (k+1) s
      let L := batchDegree teams h r k
      let H := radius L chart.degreeSum
      let d := Module.finrank (ZMod R.p) chart.E
      let B := Module.finBasis (ZMod R.p) chart.E
      let g := signedEquations chart.E k s ord chart.advice
      let size := adviceGateBudget (2*(k+1)) k s
      ∃ (e : ℕ) (_ : 0 < e),
        let Q := R.p^e
        let hQ := pow_pos R.prime.pos e
        let width := (Q-1)*chart.degreeSum
        (∀ a : chart.E, a^Q = a) ∧
        ∃ (Ω : Index (Fin d) (Fin h) H → ZMod R.p) (star : Index (Fin d) (Fin h) H), Ω star ≠ 0 ∧
          ColumnFailure (Pin := Pin) (Wire := Wire) B H Q hQ teams r k s ord g star ∧
          ∃ (hd : d ≤ 2^(T+6)) (hH : 2*H < 2^(T+6)) (N d' gates : ℕ),
            let x : ReaderSizes := ⟨h,size,Fintype.card (G.Entry ⊕ ι),multBits,T+6,tally,d,d',word,
              R.p,Q,H,width,N⟩
            x.stagedCharge gates ≤ A*(T+1)^C ∧ ∃ circuit,
              StagedEntries (Guess (Fin h) d' (Nat.clog 2 R.p+1) (Nat.clog 2 R.p))
                B Q H hQ hd hH g chart.gadgets multBits tally (k := gates) circuit := by
  obtain ⟨A,C,reader⟩ := uniform_staged_reader.{0,0}
  refine ⟨A,C,?_⟩
  intro Pin Wire _ q k s ord R chart teams r multBits tally word T cap ht hw
  let : Fact R.p.Prime := ⟨R.prime⟩
  let := Fintype.ofFinite chart.E
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  intro h L H d B g size
  let := Fintype.ofFinite (DegreeMonomial (Fin (2*(k+1))) (k+1))
  have hn : 0 < h := parameterCount_pos (by omega) k s
  obtain ⟨e,he,hpower,hfix,Ω,star,hstar,_,_,fail⟩ :=
    geometric_signed_reader_fixed.{0,0,0,0,0,0} (Pin := Pin) (Wire := Wire) R.p k s ord chart.advice chart.branch B L
      (processors_fit_degree teams h r k hn)
  have hp := pow_pos R.prime.pos e
  have fieldCap : Fintype.card chart.E ≤ 2^T := by
    simpa only [Nat.card_eq_fintype_card] using (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.fieldBits
  have hL : L ≤ 2^T := (Nat.le_succ L).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.monomials)
  have hS : chart.degreeSum ≤ 2^T := (Nat.le_succ _).trans
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.degrees)
  have gates (i : Fin h) : VPVNP.circuitSize (g i) ≤ size := chart.advice.equations_circuitSize ..
  obtain ⟨hd,hH,N,_,d',_,num,cost,circuit,entry⟩ := reader R.p B g chart.gadgets
    (R.p^e) L size multBits tally word T hp cap.parameters hL hS fieldCap cap.gates cap.labels
    cap.multiplicities ht hw hpower gates
  exact ⟨e,he,hfix,Ω,star,hstar,fail,hd,hH,N,d',num,cost,circuit,entry⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMLead

/-! # Team zero executes the residue reader exactly once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA RoutingISA.Evaluator

variable {w : ℕ}

/-- The word bank after reading team number and initializing the zero comparison operand. -/
def leadBank (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Bank w :=
  Function.update (Function.update (Function.update (Function.update s 62 (pub 0)) 63 0) 59
    (m (pub 0).val)) 58 0

/-- Fixed team-ID reads and checks before either native branch. -/
def leadPrefix (pub : Arg → Word w) (m : Memory w) : List (TeamRAM.Event w) :=
  [tick w,tick w,tick w,Evaluator.branchRead (pub 0).val m,tick w,tick w]

private theorem leadRead {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) :
    let t := Function.update (Function.update (Function.update s 62 (pub 0)) 63 0) 59 (m (pub 0).val)
    Runs pub mac (readFrame 59 62 63 0) s m
      [tick w,tick w,tick w,Evaluator.branchRead (pub 0).val m] t m := by
  intro t
  let b := Function.update s (62 : Reg) (pub 0)
  let c := Function.update b (63 : Reg) 0
  have hp : Runs pub mac (.publicWord 62 0) s m [tick w] b m := Runs.localStep _ rfl rfl
  have hc : Runs pub mac (.constant 63 0) b m [tick w] c m := Runs.localStep _ rfl rfl
  have hadd : Runs pub mac (.binary .add 62 62 63) c m [tick w] c m := by
    apply Runs.localStep _ rfl
    have restore : Function.update c (62 : Reg) (c 62) = c := Function.update_eq_self ..
    simp [Code.atom,BinaryOp.eval,c,b,Function.update] at restore ⊢
  have hget : Runs pub mac (.load 59 62) c m [Evaluator.branchRead (pub 0).val m] t m := by
    simpa [t,c,b,Function.update,Evaluator.branchRead] using Runs.load pub mac 59 62 c m
  exact hp.seq (hc.seq (hadd.seq hget))

/-- Every returning path through the linked lead fragment consists of six
deterministic read/compare ticks and precisely the selected branch. Both
directions preserve the final register bank and memory. -/
theorem lead_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) {es z mz} :
    Runs pub mac leadEntry s m es z mz ↔
      ∃ tail, es = leadPrefix pub m ++ tail ∧
        Runs pub mac (if m (pub 0).val = 0 then stagedReader else .nop) (leadBank pub s m) m tail z mz := by
  let t := Function.update (Function.update (Function.update s (62 : Reg) (pub 0)) 63 0) 59 (m (pub 0).val)
  let z' := leadBank pub s m
  have first := leadRead (pub := pub) (mac := mac) s m
  have second : Runs pub mac (.constant 58 0) t m [tick w] z' m := Runs.localStep _ rfl rfl
  have cmp : z' 59 = z' 58 ↔ m (pub 0).val = 0 := by simp [z',leadBank,Function.update]
  change Runs pub mac (.seq (readFrame 59 62 63 0) (.seq (.constant 58 0) (.ifEq 59 58 stagedReader .nop)))
    s m es z mz ↔ _
  constructor
  · intro run
    obtain ⟨_,_,a,b,rfl,ra,rb⟩ := Runs.seq_iff.mp run
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) ra
    obtain ⟨_,_,a,b,rfl,ra,rb⟩ := Runs.seq_iff.mp rb
    obtain ⟨rfl,rfl,rfl⟩ := second.unique_of_deterministic rfl ra
    obtain ⟨tail,rfl,rt⟩ := CellDispatch.eq_split rb
    exact ⟨tail,rfl,by simpa only [←cmp] using rt⟩
  · rintro ⟨tail,rfl,rt⟩
    have branch : Runs pub mac (.ifEq 59 58 stagedReader .nop) z' m (tick w::tail) z mz :=
      .ifEq (by simpa only [cmp] using rt)
    exact first.seq (second.seq branch)

/-- A nonzero team contributes one positive seven-tick path and performs
no writes at this stage. -/
theorem lead_other_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (team : m (pub 0).val ≠ 0) {es z mz} :
    Runs pub mac leadEntry s m es z mz ↔
      es = leadPrefix pub m ++ [tick w] ∧ z = leadBank pub s m ∧ mz = m := by
  rw [lead_iff s m,ite_eq_right team]
  have nop : Runs pub mac .nop (leadBank pub s m) m [tick w] (leadBank pub s m) m := Runs.localStep m rfl rfl
  constructor
  · rintro ⟨tail,rfl,r⟩
    obtain ⟨rfl,rfl,rfl⟩ := r.unique_of_deterministic rfl nop
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,rfl,nop⟩

/-- Event traces of a returning linked lead fragment. -/
def LeadReturns (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) // ∃ z mz, Runs pub mac leadEntry s m es z mz}

/-- Prefixing the six team-test instructions identifies all team-zero returns
with the actual native traces of the staged reader. -/
noncomputable def leadZeroEquiv {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (team : m (pub 0).val = 0) :
    StagedPaths pub mac (leadBank pub s m) m ≃ LeadReturns pub mac s m := by
  let f (p : StagedPaths pub mac (leadBank pub s m) m) : LeadReturns pub mac s m :=
    ⟨leadPrefix pub m++p.val,by
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp p.property
      exact ⟨z,mz,(lead_iff s m).mpr ⟨_,rfl,by simpa only [ite_eq_left team] using r⟩⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    exact Subtype.ext (List.append_cancel_left (congrArg Subtype.val h))
  · intro p
    obtain ⟨z,mz,r⟩ := p.property
    obtain ⟨tail,he,rt⟩ := (lead_iff s m).mp r
    rw [ite_eq_left team] at rt
    exact ⟨⟨tail,rt.execute⟩,Subtype.ext he.symm⟩

/-- The six fixed lead ticks contribute one and use no branch choices. -/
theorem leadPrefix_trace (pub : Arg → Word w) (m : Memory w) : TraceOK (leadPrefix pub m) [] 6 := by
  simp [TraceOK,leadPrefix,tick,Evaluator.branchRead]

/-- Every other team's unique return is the required unsigned unit. -/
theorem lead_other_card {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (team : m (pub 0).val ≠ 0) : Nat.card (LeadReturns pub mac s m) = 1 := by
  let val : LeadReturns pub mac s m := ⟨leadPrefix pub m++[tick w],_,_,(lead_other_iff s m team).mpr ⟨rfl,rfl,rfl⟩⟩
  let e : LeadReturns pub mac s m ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => val
    left_inv := fun p => by
      obtain ⟨_,_,r⟩ := p.property
      exact Subtype.ext ((lead_other_iff s m team).mp r).1.symm
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]; rfl

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySiteTail

/-! # Public ordinals bounding the merged record and report fields of a cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0205 (finRange_split)

variable {C : ℕ} {S Orig : Type}

/-- Local offset of the record count after the two header words and all public boxes. -/
def Directory.tailStart (D : Directory S Orig C) (c : Fin C) : ℕ :=
  (select c (D.headers++D.boxRows)).length

/-- Length of the final public chunk (merged sparse records and report vectors). -/
def Directory.tailSize (D : Directory S Orig C) (c : Fin C) : ℕ :=
  (fieldList record (D.cellRecords c) ++ fieldList vector (D.reports c)).length

/-- The first word of the final public chunk is the cell's row count, and the
last is the final word of its nonempty report section. These are global ordinals
in different sections, but all intervening words of other cells are skipped by
the stable geometry sort. -/
def Directory.tailSpan (D : Directory S Orig C) (c : Fin C) :
    Span D.words c (D.tailStart c) (D.tailSize c) := by
  let counts := fun a : Fin C => [(D.cellRecords a).length]
  let reports := fun a : Fin C => fieldList vector (D.reports a)
  let preCount := D.headers ++ D.boxRows ++ siteRows id counts ((List.finRange C).take c.val)
  let postCount := siteRows id counts ((List.finRange C).drop (c.val+1)) ++ D.recordRows ++ D.reportRows
  let preReport := D.headers ++ D.boxRows ++ D.counts ++ D.recordRows ++
    siteRows id reports ((List.finRange C).take c.val)
  let postReport := siteRows id reports ((List.finRange C).drop (c.val+1))
  have hc : D.words = preCount++tag c (counts c)++postCount := by
    simp only [Directory.words,Directory.counts,finRange_split counts c,preCount,postCount,counts,List.append_assoc]
  have hr : D.words = preReport++tag c (reports c)++postReport := by
    simp only [Directory.words,Directory.reportRows,finRange_split reports c,preReport,postReport,reports,List.append_assoc]
  have cspan := span c preCount (counts c) postCount hc (by simp [counts])
  have rspan := span c preReport (reports c) postReport hr (by simp [reports,fieldList])
  have before : (select c preCount).length = D.tailStart c := by
    simp [preCount,Directory.tailStart,cell_prefix_empty]
  have records : select c D.recordRows = (D.cellRecords c).flatMap record := by
    simp [Directory.recordRows,Directory.cellRecords,select_sites,List.flatMap_assoc]
  have last : (select c preReport).length+(reports c).length-1 = D.tailStart c+D.tailSize c-1 := by
    simp only [preReport,select_append,cell_prefix_empty,List.append_nil,Directory.counts,select_cells,
      records,reports,Directory.tailStart,Directory.tailSize,List.length_append,List.length_nil,fieldList,List.length_cons]
    omega
  exact ⟨before ▸ cspan.first,last ▸ rspan.last⟩

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end
