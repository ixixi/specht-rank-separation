module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0099
public import OAI.Computability.BorderVNP.PlaneProof.S0132
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0124
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0074
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0127

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryVerifier

/-! # The single advised matrix-entry circuit

At one scale, the shared binary verifier is selected before the substituted row, live
column, gadget multiplicities and parameter exponents. Summing its Boolean outputs over
all private guesses gives the actual prime-field matrix entry of §10.2. The gate budget
only charges binary lengths and the dimensions of the chart, field bases, and gadget list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring
open scoped BigOperators Classical

variable {σ ι J E K : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Field K] [Fintype K]
variable {p idx D d w m : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Count the accepted tapes of any field DAG giving the true summand at a fixed query. -/
theorem counted_scalar (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (hπ : ∀ j, (π j).comp φ.toLinearMap = BE.coord j)
    (hp : p < 2^w) (q H width : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) (a : E)
    {gates : ℕ} (C : Circuit K (GadgetInput σ idx J m) gates) (i j : Index (Fin D) σ H)
    (μ : Exponent σ) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id (Sum.elim
      (queryAssignment q H width idx x (ResidueIndex.encode idx H i.2.val μ j.2.val) 1 (φ (BE i.1)))
      (fun (l,b) => if (δ l).testBit b.val then 1 else 0)) =
        pathSummand φ q g a (BE i.1) i.2.val μ j.2.val x) :
    let b := Nat.clog 2 p
    let query := encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ
    let F := build BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
    (∑ guess : Guess σ d w b → Bool, if F.eval (number (Sum.elim query guess)) then
      (1 : ZMod p) else 0) = weights BE H q hq g (.id E) μ a i j := by
  intro b query F
  let R (x : Option σ → Kˣ) := π j.1 (pathSummand φ q g a (BE i.1) i.2.val μ j.2.val x)
  let S (z : Option σ → LimbWords d w) (y : Fin (2^b)) : ZMod p :=
    if y.val < (packedValue BK R z).val then 1 else 0
  let e := guessEquiv σ d w b
  have hb : b ≤ w := Nat.clog_le_of_le_pow hp.le
  have hbit (z : Option σ → LimbWords d w) (y : Fin (2^b)) :
      (if F.eval (number (Sum.elim query (e.symm (z,y)))) then (1 : ZMod p) else 0) = S z y := by
    let grid := fun s => (limbWords d w).symm (z s)
    let bits := ((bitsEquiv b).trans BitVec.equivFin.toEquiv).symm y
    have hv := build_eval_scalar hp hb BK φ.toRingHom BE π C q H width g a i.2.val μ j.2.val
      i.1 j.1 δ hc grid bits
    have hval : value bits = y.val := congrArg Fin.val
      (((bitsEquiv b).trans BitVec.equivFin.toEquiv).apply_symm_apply y)
    have he : F.eval (number (Sum.elim query (e.symm (z,y)))) = true ↔
        y.val < (packedValue BK R z).val := by
      rw [show e.symm (z,y) = encodeGuess grid bits from rfl]
      dsimp only [F, query, R]
      simp only [hval, grid, Equiv.apply_symm_apply] at hv
      exact hv
    exact if_congr he rfl rfl
  calc
    _ = ∑ zy : (Option σ → LimbWords d w) × Fin (2^b), S zy.1 zy.2 := by
      rw [← e.symm.sum_comp (fun guess =>
        if F.eval (number (Sum.elim query guess)) then (1 : ZMod p) else 0)]
      exact Finset.sum_congr rfl fun zy _ => hbit zy.1 zy.2
    _ = ∑ z, ∑ y, S z y := Fintype.sum_prod_type _
    _ = _ := (packed_entry_count BK hp.le φ (BE.coord j.1) (π j.1) (hπ j.1) q hq g
      a (BE i.1) i.2.val μ j.2.val hwidth).symm

/-- A single shared binary network for all pins, exponents and gadget products. Its accepting
path count, reduced in the prime field, is the specified entry of the matrix in (10.1). -/
theorem exists_reader_network (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size
      idx (Fintype.card J) m
    ∃ N : BooleanNetwork (Fintype.card (Input σ idx D J m d w b)) 1,
      N.net.count ≤ jointBudget h idx D d w (Fintype.card J) m dag ∧
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if N.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) 0 then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  choose π hπ using fun j => exists_coordinate_extension p φ (BE.coord j)
  obtain ⟨k, hk, C, hC⟩ := exists_gadgetEntryCircuit φ.toRingHom q H width idx s m hq hidx g hdeg hg gadgets
  let N := verifier BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
  refine ⟨N, (joint_count (b := b) q H width BK hp C (φ ∘ BE) π).trans
    (jointBudget_mono_dag h idx D d w (Fintype.card J) m hk), ?_⟩
  intro i j μ hm δ hδ
  have hs := counted_scalar BE BK φ π hπ hp q H width hq g (hdeg ▸ hfield) (∏ l, gadgets l ^ δ l) C i j μ δ
    (fun x => hC (BE i.1) i.2.val μ j.2.val (fits_of_inBox i.2.property) hm
      (fits_of_inBox j.2.property) x δ hδ)
  simpa only [build, Transcript.circuit_eval] using hs

/-- A single binary circuit for all pins, exponents and gadget products. Its accepting
path count, reduced in the prime field, is the specified entry of the matrix in (10.1). -/
theorem exists_reader (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size
      idx (Fintype.card J) m
    ∃ gates ≤ jointBudget h idx D d w (Fintype.card J) m dag,
      ∃ c : BooleanTranscript.Circuit (Fin (Fintype.card (Input σ idx D J m d w b))) gates,
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if c.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  obtain ⟨N, hN, hcount⟩ := exists_reader_network (idx := idx) (m := m) BE BK φ hp q H width s hq hidx
    g hdeg hfield hg gadgets
  refine ⟨N.net.count, hN, Transcript.circuit N 0, ?_⟩
  intro i j μ hm δ hδ
  simpa only [Transcript.circuit_eval] using hcount i j μ hm δ hδ

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzSubdivision

/-!
# Fixed geodesic subdivision of the allowed site moves

For each allowed integral displacement choose one oriented unit-speed geodesic.
One integer number of hops works for all catalog entries. Translation changes
only the input tile address: the endpoint and midpoint carries are fixed table
entries of the move and hop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- An oriented unit-speed realization of one integral site move. -/
structure MoveLine (s : I → gamma 1) where
  /-- Unit-speed geodesic starting at the product site. -/
  atTime : ℝ → HyperbolicHost I
  /-- Distance along the line is elapsed time. -/
  isometry : Isometry atTime
  /-- The first endpoint is the distinguished site. -/
  start : atTime 0 = productOrigin I
  /-- The final endpoint is the site reached by the given move. -/
  stop : atTime (moveLength s) = translatePoint s (productOrigin I)

/-- A fixed, level-independent geodesic for each positive allowed displacement. -/
noncomputable def moveLine {L : ℝ} (s : allowedMoves I L) : MoveLine s.val := by
  apply Classical.choice
  have hp := moveLength_pos.mpr (mem_allowedMoves.mp s.2).1
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line (productOrigin I)
    (translatePoint s.val (productOrigin I)) (dist_pos.mp hp)
  refine ⟨⟨fun t => shiftTo c (productLine v (t - moveLength s.val/2)),?_,?_,?_⟩⟩
  · apply Isometry.of_dist_eq
    intro t u
    rw [(shiftTo_isometry c).dist_eq,dist_productLine,hv,mul_one,Real.dist_eq]
    congr 1
    ring
  · simpa only [zero_sub,moveLength] using ha
  · rw [show moveLength s.val - moveLength s.val/2 = moveLength s.val/2 by ring]
    exact hb

/-- One fixed subdivision count suffices for the entire allowed-move catalog. -/
noncomputable def hopCount (L h : ℝ) : ℕ := ⌈L/h⌉₊ + 1

/-- A table index for one geometric segment in an allowed move. -/
abbrev Hop (I : Type*) [Fintype I] (L h : ℝ) := (allowedMoves I L) × Fin (hopCount L h)

/-- The common length of the pieces of a given integral move. -/
noncomputable def hopLength {L : ℝ} (h : ℝ) (s : allowedMoves I L) : ℝ :=
  moveLength s.val / hopCount L h

/-- Each catalogued subdivision piece has strictly positive length bounded by the cut scale. -/
theorem hopLength_bounds {L h : ℝ} (hh : 0 < h) (s : allowedMoves I L) : 0 < hopLength h s ∧ hopLength h s ≤ h := by
  have hn : 0 < (hopCount L h : ℝ) := by simp [hopCount]; positivity
  have hl := mem_allowedMoves.mp s.2
  refine ⟨div_pos (moveLength_pos.mpr hl.1) hn, (div_le_iff₀ hn).mpr ?_⟩
  have hb : L/h ≤ (hopCount L h : ℝ) := (Nat.le_ceil _).trans (by simp [hopCount])
  exact hl.2.trans ((div_le_iff₀ hh).mp hb |>.trans_eq (mul_comm _ _))

/-- Position at fraction `f` of a particular catalog hop: `f=0,1/2,1` select its start, midpoint,
and end. -/
noncomputable def hopPosition {L h : ℝ} (t : Hop I L h) (f : ℝ) : HyperbolicHost I :=
  (moveLine t.1).atTime (((t.2.val : ℝ)+f)*hopLength h t.1)

/-- Actual distance between the endpoints of each fixed subdivision pattern. -/
theorem dist_hopPosition {L h : ℝ} (hh : 0 < h) (t : Hop I L h) :
    dist (hopPosition t 0) (hopPosition t 1) = hopLength h t.1 := by
  rw [hopPosition,hopPosition,(moveLine t.1).isometry.dist_eq,Real.dist_eq]
  rw [show ((t.2.val:ℝ)+0)*hopLength h t.1 - ((t.2.val:ℝ)+1)*hopLength h t.1 = -hopLength h t.1 by ring,
    abs_neg,abs_of_nonneg (hopLength_bounds hh t.1).1.le]

/-- Adjacent hops in the catalog have exactly the same joining endpoint. -/
theorem hopPosition_next {L h : ℝ} (s : allowedMoves I L) (i j : Fin (hopCount L h))
    (hj : i.val+1 = j.val) : hopPosition (s,i) 1 = hopPosition (s,j) 0 := by
  simp only [hopPosition,add_zero]
  exact congrArg (fun n : ℝ => (moveLine s).atTime (n*hopLength h s)) (by exact_mod_cast hj)

/-- The first hop starts at the distinguished site. -/
theorem hopPosition_first {L h : ℝ} (s : allowedMoves I L) (i : Fin (hopCount L h))
    (hi : i.val = 0) : hopPosition (s,i) 0 = productOrigin I := by
  simp only [hopPosition,hi,Nat.cast_zero,zero_add,zero_mul,(moveLine s).start]

/-- The last hop ends at the site of the prescribed move. -/
theorem hopPosition_last {L h : ℝ} (s : allowedMoves I L) (i : Fin (hopCount L h))
    (hi : i.val+1 = hopCount L h) : hopPosition (s,i) 1 = translatePoint s.val (productOrigin I) := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  have he : (i.val:ℝ)+1 = hopCount L h := by exact_mod_cast hi
  simp only [hopPosition,he,hopLength,mul_div_cancel₀ _ hn,(moveLine s).stop]

omit [Fintype I] in
/-- Translating an endpoint from a template changes the tile name by multiplication with the
fixed carry. This formula works also for seam points. -/
theorem productAddress_translate (d : ℕ) (a : I → gamma 1) (z : HyperbolicHost I) :
    productAddress d (productProjection (d+1) (translatePoint a z)) =
      reduceMove d a * productAddress d (productProjection (d+1) z) := by
  funext i
  change (↑(Frame.toBaseTile (gammaSL 1 (a i) • z i))⁻¹ : Deck (d+1)) =
    (↑(a i) : Deck (d+1)) * (↑(Frame.toBaseTile (z i))⁻¹ : Deck (d+1))
  rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv,QuotientGroup.mk_mul]

/-- A level-independent integral carry from the start address to a slot of a catalogued hop. -/
noncomputable def hopCarry {L h : ℝ} (t : Hop I L h) (f : ℝ) : I → gamma 1 :=
  fun i => (Frame.toBaseTile ((hopPosition t f) i))⁻¹

/-- The finite subdivision table computes the actual quotient tile of each segment endpoint or
midpoint by a single right multiplication. -/
theorem hopAddress {L h : ℝ} (t : Hop I L h) (f : ℝ) (d : ℕ) (a : I → gamma 1) :
    productAddress d (productProjection (d+1) (translatePoint a (hopPosition t f))) =
      reduceMove d a * reduceMove d (hopCarry t f) := productAddress_translate _ _ _

/-- The sum of the projected hop lengths is at most the initial site-wire length upstairs. -/
theorem sum_projected_hops_le {L h : ℝ} (hh : 0 < h) (s : allowedMoves I L) (d : ℕ) (a : I → gamma 1) :
    ∑ j : Fin (hopCount L h), dist (productProjection d (translatePoint a (hopPosition (s,j) 0)))
      (productProjection d (translatePoint a (hopPosition (s,j) 1))) ≤ moveLength s.val := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  calc
    _ ≤ ∑ _j : Fin (hopCount L h), hopLength h s := by
      apply Finset.sum_le_sum
      intro j _
      exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry a).dist_eq _ _).trans
        (dist_hopPosition hh (s,j)))
    _ = _ := by simp [hopLength]; field_simp

/-- Subdivision gives the initial total charged-length estimate `W ≤ L B` for arbitrary wire
widths and input sites. -/
theorem initial_length_le {L h : ℝ} (hh : 0 < h) {E : Type*} [Fintype E] (d : ℕ)
    (a : E → I → gamma 1) (s : E → allowedMoves I L) (width : E → ℕ) :
    ∑ e, (width e : ℝ) * ∑ j : Fin (hopCount L h),
      dist (productProjection d (translatePoint (a e) (hopPosition (s e,j) 0)))
        (productProjection d (translatePoint (a e) (hopPosition (s e,j) 1))) ≤ L * ∑ e, width e := by
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [mul_comm L]
  exact mul_le_mul_of_nonneg_left ((sum_projected_hops_le hh (s e) d (a e)).trans
    (mem_allowedMoves.mp (s e).2).2) (Nat.cast_nonneg _)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellRecordScan

/-! # Reading sparse generator records once, in order

The reader extracts only the current command into private scratch. Its extent is recorded in
the bit framing. A nested body can be replayed by retaining its framed description locally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

/-- Record stream with an iteration marker in front of each self-delimiting command. -/
def records : List (List Bool) → List Bool
  | [] => []
  | row :: rest => true :: (codeWord row ++ records rest)

private def rowPorts : IO → IO ⊕ Unit
  | .row => .inr ()
  | .env => .inl .env
  | .out => .inl .out

private theorem rowPorts_inj : Function.Injective rowPorts := by
  intro a b h; cases a <;> cases b <;> simp_all [rowPorts]

private def iteration (handler : Fragment IO) : Fragment (IO ⊕ Unit) :=
  (Fragment.split (.inl .row) (.inr ())).seq (handler.mount rowPorts)

/-- A finite driver for every sparse command list handled by the given fixed dispatcher. -/
def scan (handler : Fragment IO) : Fragment IO :=
  (Fragment.each (.inl .row) (iteration handler)).hide

private def work (rest env out row : List Bool) : Stacks (IO ⊕ Unit) :=
  Sum.elim (io rest env out) fun _ => row

private theorem setDir (a e o r v : List Bool) :
    Function.update (work a e o r) (.inl .row) v = work v e o r := by
  funext i; cases i with
  | inl k => cases k <;> simp [work,io]
  | inr u => simp [work]

private theorem setRow (a e o r v : List Bool) :
    Function.update (work a e o r) (.inr ()) v = work a e o v := by
  funext i
  cases i with
  | inl k => simp [work]
  | inr u => cases u; simp [work]

private theorem iteration_run (handler : Fragment IO) (row rest env out emitted : List Bool)
    {t : ℕ} (h : handler.Runs t (io row env out) (io [] env (emitted.reverse ++ out))) :
    ∃ u ≤ 2*(7*row.length+10)+t, (iteration handler).Runs u
      (work (codeWord row ++ rest) env out []) (work rest env (emitted.reverse ++ out) []) := by
  obtain ⟨u, hu, split⟩ := Fragment.split_run (src := (Sum.inl IO.row : IO ⊕ Unit))
    (dst := Sum.inr ()) (by simp) (work (codeWord row ++ rest) env out []) row rest rfl rfl
  rw [setDir, setRow] at split
  refine ⟨u+t, by omega, Fragment.runs_seq _ _ split ?_⟩
  apply handler.runs_mount rowPorts_inj h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro k hk
    rcases k with (k|u)
    · cases k with
      | row => rfl
      | env => exact (hk .env rfl).elim
      | out => exact (hk .out rfl).elim
    · cases u; exact (hk .row rfl).elim

private theorem scan_steps {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (Fragment.each (.inl .row) (iteration handler)).Runs d
        (work (records (rows.map payload)) env out [])
        (work [] env ((rows.flatMap emitted).reverse ++ out) []) := by
  induction rows generalizing out with
  | nil =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | cons a rows ih =>
    obtain ⟨t, ht, hr⟩ := h a List.mem_cons_self out
    obtain ⟨u, hu, run⟩ := iteration_run handler (payload a) (records (rows.map payload))
      env out (emitted a) hr
    obtain ⟨d, hd, next⟩ := ih ((emitted a).reverse ++ out) (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨1+u+d, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, records, List.flatMap_cons, List.reverse_append, List.append_assoc]
      apply Fragment.each_cons (u := work (records (rows.map payload)) env ((emitted a).reverse ++ out) [])
        (s := work (true :: (codeWord (payload a) ++ records (rows.map payload))) env out []) rfl _ next
      rwa [setDir]

/-- All sparse commands are passed to the dispatcher exactly once. The stream-processing
overhead is linear in the total encoded length, including for empty command lists. -/
theorem scan_run {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (scan handler).Runs d (io (records (rows.map payload)) env out)
        (io [] env ((rows.flatMap emitted).reverse ++ out)) := by
  obtain ⟨d, hd, run⟩ := scan_steps handler payload emitted cost env rows out h
  exact ⟨d,hd,Fragment.runs_hide run⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochSewnLocality

/-!
# Midpoint locality for the quotient profile

No common lift of the pack is required. The seed's inserted sites share
one local chart, and each old endpoint has its own close lift. The quotient
projection contracts distances. These facts place each new midpoint in the
bounded deck neighborhood of the seed's donor tile, independently of the
profile and of the number of slots in the old cable interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Cover Crossing Finset
open scoped Classical

variable {I B : Type} [Fintype I] [Fintype B] {D : ℕ} {d : ℕ}

/-- Any internal profile cable, including selector and feeder cables,
has its quotient midpoint within twice the radius of the projected center. -/
theorem SeedChart.internal_midpoint_distance (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (π : HyperbolicHost I → SurfaceHost I (d+1)) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (v w : EuclideanSpace ℝ (Fin D)) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {mid : SurfaceHost I (d+1)} (hm : dist mid (π (c.atSite v)) ≤
      dist (π (c.atSite v)) (π (c.atSite w)) / 2) :
    dist mid (π c.center) ≤ 2*c.radius := by
  have h1 := (hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr v hv)
  have h2 := (hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr w hw)
  simpa using midpoint_near_center (err := 0) h1 (by simpa using h2) hm

/-- A hook joins an inserted site to the projection of a separately lifted
old endpoint. Its midpoint is in the same bounded deck neighborhood. -/
theorem SeedChart.hook_midpoint_distance (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (π : HyperbolicHost I → SurfaceHost I (d+1)) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (v : EuclideanSpace ℝ (Fin D)) (hv : ‖v‖ ≤ 1) (terminal : Fin D × Bool)
    (lift : HyperbolicHost I) {err : ℝ} (hclose : dist lift (c.atTerminal terminal) ≤ err)
    {mid : SurfaceHost I (d+1)} (hm : dist mid (π (c.atSite v)) ≤
      dist (π (c.atSite v)) (π lift) / 2) :
    dist mid (π c.center) ≤ 2*c.radius + err/2 := by
  apply midpoint_near_center ((hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr v hv)) _ hm
  apply (hπ _ _).trans
  have h := dist_triangle lift (c.atTerminal terminal) c.center
  rw [Epoch.SeedChart.dist_atTerminal_center c hr] at h
  linarith

set_option maxHeartbeats 1000000 in
/-- For a fixed locality radius, both the degree of the tile-address relation
and its reverse degree have uniform bounds at all quotient levels. Any chosen
pair of points in this radius automatically meets the membership requirement
of the sewn-profile concentration theorem. -/
theorem quotient_seed_neighbors (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1)) × B),
      (∀ o, (near o).card ≤ M * Fintype.card B) ∧
      (∀ a, (univ.filter fun o => a ∈ near o).card ≤ M) ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ → ∀ b : B,
        (productTileName d x,b) ∈ near (productTileName d y) := by
  obtain ⟨M,hM⟩ := exists_local_deck_moves (I := I) ρ
  refine ⟨M,?_⟩
  intro d
  obtain ⟨moves,hcard,h⟩ := hM d
  refine ⟨donorNeighbors moves,fun o => (donorNeighbors_card moves o).trans
    (Nat.mul_le_mul_right _ hcard),?_,?_⟩
  · intro a
    convert! (donorNeighbors_fanOut moves a).trans hcard using 2
    ext o
    simp
  · intro x y hxy b
    obtain ⟨m,hm,he⟩ := h x y hxy
    exact mem_donorNeighbors moves hm he

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverSiteRoundingLoads

/-!
# Concentration and retained records after rounding

Each input record has a center and a nonnegative mass. Its copies (the two
endpoints for a charged wire, or a single retained record) lie at bounded
distance from that center. Actual geometric tile neighborhoods bound both
the maximum final tile load and the normalized squared-load concentration.
Dropping the wires that round locally only decreases the endpoint counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame

/-- Sum of the masses of records with a given address. -/
noncomputable def tileMass {E T : Type*} [Fintype E] [DecidableEq T]
    (loc : E → T) (mass : E → ℝ) (t : T) : ℝ :=
  ∑ e, if loc e = t then mass e else 0

/-- Concentration norm in the paper, scaled by the square root of the number of tiles. -/
noncomputable def tileConcentration {T : Type*} [Fintype T] (mass : T → ℝ) : ℝ :=
  Real.sqrt (Fintype.card T) * Real.sqrt (Epoch.binEnergy mass)

private theorem tileMass_nonneg {E T : Type*} [Fintype E] [DecidableEq T]
    (loc : E → T) {m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (t : T) : 0 ≤ tileMass loc m t := by
  apply sum_nonneg
  intro e _
  split_ifs <;> simp [hm]

private theorem tileMass_local {E S T : Type*} [Fintype E] [DecidableEq S] [DecidableEq T]
    (src : E → S) (dest : E → T) (m n : E → ℝ) (hm : ∀ e, 0 ≤ m e)
    (hn : ∀ e, n e ≤ m e) (near : T → Finset S) (h : ∀ e, src e ∈ near (dest e)) (t : T) :
    tileMass dest n t ≤ ∑ s ∈ near t, tileMass src m s := by
  simp only [tileMass]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  by_cases he : dest e = t
  · have hs := he ▸ h e
    simpa [he,hs] using hn e
  · simp [he]
    split_ifs <;> simp [hm]

private theorem duplicateMass {W J T : Type*} [Fintype W] [Fintype J] [DecidableEq T]
    (src : W → T) (width : W → ℝ) (s : T) :
    tileMass (fun p : W × J => src p.1) (fun p => width p.1) s =
      (Fintype.card J : ℝ) * tileMass src width s := by
  simp [tileMass, Fintype.sum_prod_type, mul_sum]

/-- Uniform estimates for moving a bounded number of copies of each record. The choice
`J = Bool` gives both ends of every wire. The choice `J = Unit` gives the per-tile
descriptor and expanded-weight bounds for all retained data. -/
theorem rounding_load_bounds (ρ : ℝ) (a q : ℕ) : ∃ N : ℕ,
    ∀ d (g : Fin q → SL) (hg : ∀ k, Clears (g k) a)
      {W J : Type*} [Fintype W] [Fintype J] (width : W → ℝ) (charge : W × J → ℝ),
      (∀ w, 0 ≤ width w) → (∀ p, 0 ≤ charge p ∧ charge p ≤ width p.1) →
      ∀ (center : W → Fin q → Surface (d+2+2*a))
        (point : W × J → Fin q → Surface (d+2+2*a)),
        (∀ p k, dist (center p.1 k) (point p k) ≤ ρ) →
        let src (w : W) (k : Fin q) := addressAt (d+2+2*a) (by omega) (center w k)
        let dest (p : W × J) (k : Fin q) := surfaceAddress (d+1) (surfaceMotion (hg k) (d+2) (point p k))
        (∀ M ≥ (0:ℝ), (∀ s, tileMass src width s ≤ M) →
          ∀ t, tileMass dest charge t ≤ (N:ℝ)*Fintype.card J*M) ∧
        tileConcentration (tileMass dest charge) ≤
          (N:ℝ)*Fintype.card J * tileConcentration (tileMass src width) := by
  classical
  obtain ⟨N,hN⟩ := product_motion_neighbors ρ a q
  refine ⟨N,?_⟩
  intro d g hg W J _ _ width charge hw hp center point hdist src dest
  obtain ⟨near,hin,hout,hrel⟩ := hN d g hg
  let old := tileMass src width
  let new := tileMass dest charge
  let c : ℝ := Fintype.card J
  have hl (t) : new t ≤ ∑ s ∈ near t, c * old s := by
    have h := tileMass_local (fun p : W × J => src p.1) dest (fun p => width p.1) charge
      (fun p => hw p.1) (fun p => (hp p).2) near
      (fun p => hrel (center p.1) (point p) (hdist p)) t
    simpa only [duplicateMass,old,c] using h
  have hc : 0 ≤ c := by positivity
  constructor
  · intro M hM hcap t
    calc
      _ ≤ ∑ s ∈ near t, c*old s := hl t
      _ ≤ ∑ _s ∈ near t, c*M := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hcap s) hc
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hin t) (mul_nonneg hc hM)
  · have e := Epoch.sum_sq_locality near (fun s => c*old s) new N N
      (tileMass_nonneg dest (fun p => (hp p).1)) hl hin hout
    have he : Epoch.binEnergy new ≤ ((N:ℝ)*c)^2 * Epoch.binEnergy old := by
      simp only [mul_pow, ← mul_sum] at e
      simpa [Epoch.binEnergy, pow_two, mul_assoc, mul_left_comm, mul_comm] using e
    have hs := Real.sqrt_le_sqrt he
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hc)] at hs
    have hcard : Fintype.card (Fin q → Deck (d+2)) ≤ Fintype.card (Fin q → Deck (d+2+2*a)) :=
      Fintype.card_le_of_surjective _ (productReduction_surjective q (by omega))
    have hroot := Real.sqrt_le_sqrt (show (Fintype.card (Fin q → Deck (d+2)) : ℝ) ≤
      Fintype.card (Fin q → Deck (d+2+2*a)) by exact_mod_cast hcard)
    change Real.sqrt _ * Real.sqrt (Epoch.binEnergy new) ≤ (N:ℝ)*c * (Real.sqrt _ * Real.sqrt (Epoch.binEnergy old))
    calc
      _ ≤ Real.sqrt (Fintype.card (Fin q → Deck (d+2+2*a))) * ((N:ℝ)*c * Real.sqrt (Epoch.binEnergy old)) :=
        mul_le_mul hroot hs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverSiteFiniteMotions

/-!
# Finite rational motions for the last rounding of an epoch

For each finite collection of positive lengths, use one rational table of
quaternion motions. Uniform frame mixing controls the open boundary test at
each length. Testing the **actual moved endpoints** against that event bounds
the chance that their rounded sites differ. The coefficient of the length
bound depends only on the base tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Cover.Frame Hecke MeasureTheory Finset Filter Set UpperHalfPlane
open scoped Topology ENNReal BoundedContinuousFunction

/-- Indicator for a wire remaining nonlocal after rounding. -/
noncomputable def roundingFailure (d : ℕ) (x y : Surface (d+1)) : ℝ := by
  classical
  exact if roundedSite d x = roundedSite d y then 0 else 1

private noncomputable def chartPosition (q : Cosets (lattice 1)) : ℍ :=
  (frameCoordinates (quotientRepresentative q)).1

private theorem chartPosition_preserving :
    MeasurePreserving chartPosition baseHaar (positionLaw 0) :=
  (measurePreserving_fst (μ := positionLaw 0) (ν := Epoch.angularHaar)).comp quotient_coordinates_preserving

private theorem chartPosition_continuous : ∀ᵐ q ∂baseHaar, ContinuousAt chartPosition q := by
  filter_upwards [quotientRepresentative_ae_continuous] with q hq
  exact (frameCoordinates.continuous.continuousAt.comp hq).fst

private theorem chartPosition_site (d : ℕ) (g : SL) (x : ℍ) :
    chartPosition (coset (lattice 1) (g*x.toSL2R)) =
      relativePosition d (projectPoint (d+1) (g • x)) := by
  change (gammaSL 1 (toBaseTile ((g*x.toSL2R) • I)) * (g*x.toSL2R)) • I =
    gammaSL 1 (toBaseTile (g • x)) • (g • x)
  simp [mul_smul]

private theorem positive_tolerance {J : Type*} [Fintype J] (r : J → ℝ) (h : ∀ j, 0 < r j) :
    ∃ δ > (0:ℝ), ∀ j, δ ≤ r j := by
  classical
  let s : Finset ℝ := insert (1 : ℝ) (Finset.univ.image r)
  have hn : s.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨s.min' hn,?_,fun j => min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ j)))⟩
  obtain h₁ | h₂ := Finset.mem_insert.mp (s.min'_mem hn)
  · rw [h₁]; norm_num
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
    exact hj ▸ h j

/-- One finite rational motion table for a list of segment lengths. In every deeper
cover and for every pair of endpoints at the listed distance or less, the weight of
motions yielding distinct sites is at most the same host constant times the length. -/
theorem finite_rounding_motions : ∃ C ≥ (0:ℝ), ∀ {J : Type} [Fintype J] (r : J → ℝ),
    (∀ j, 0 < r j) → (∀ j, 4*r j ≤ 1) →
    ∃ (a m : ℕ) (w : Fin m → ℚ) (u : Fin m → SL) (hclear : ∀ i, Clears (u i) a),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j d (x y : Surface (d+1+2*a)), dist x y ≤ r j →
        ∑ i, (w i : ℝ) * roundingFailure d (surfaceMotion (hclear i) (d+1) x)
          (surfaceMotion (hclear i) (d+1) y) ≤ C*r j := by
  classical
  obtain ⟨K,hK,hT⟩ := surface_rounding_test
  let A := ((volume : Measure ℍ) (planeTile 0))⁻¹
  have hA : A ≠ ∞ := ENNReal.inv_ne_top.mpr (planeTile_volume_ne_zero 0)
  let C := A.toReal*K
  have hC : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg hK
  refine ⟨C+1,by positivity,?_⟩
  intro J _ r hr hsmall
  choose S hopen hnull hmass hcover using fun j => hT (r j) (hr j) (hsmall j)
  let B (j : J) := chartPosition ⁻¹' S j
  have hb (j : J) : MeasurableSet (B j) := chartPosition_preserving.measurable (hopen j).measurableSet
  have hfront (j : J) : baseHaar (frontier (B j)) = 0 := by
    apply CoverFrameMixing.chart_frontier_null chartPosition_preserving chartPosition_continuous
    apply le_zero_iff.mp
    exact (positionLaw_le 0 _).trans (by simp [hnull])
  have hm (j : J) : baseHaar.real (B j) ≤ C*r j := by
    have hx := chartPosition_preserving.measure_preimage (hopen j).measurableSet.nullMeasurableSet
    have hm' : baseHaar (B j) ≤ ENNReal.ofReal (C*r j) := by
      calc
        _ = positionLaw 0 (S j) := hx
        _ ≤ A * volume (S j) := positionLaw_le 0 _
        _ ≤ A * ENNReal.ofReal (K*r j) := by gcongr; exact hmass j
        _ = _ := by rw [show C*r j = A.toReal*(K*r j) by dsimp [C]; ring,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hA]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm').trans (by rw [ENNReal.toReal_ofReal (mul_nonneg hC (hr j).le)])
  obtain ⟨δ,hδ,hle⟩ := positive_tolerance r hr
  let I := Cosets (intersection (lattice 1) elliptic)
  have : Nonempty I := ⟨coset _ 1⟩
  have : Finite I := finite_elliptic_indices.1
  have : Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) := finite_elliptic_indices.2
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := Fintype.ofFinite _
  have hstat (f : Cosets (lattice 1) →ᵇ ℝ) :
      ∫ x, operator (lattice 1) elliptic f x ∂baseHaar = ∫ x, f x ∂baseHaar := by
    have hi : Integrable f baseHaar := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact Hecke.integral_average (lattice 1) _ elliptic (exact_position_frame_tile 0).1 (exact_position_frame_tile 0).2
      (positionFrameTile_mass 0) _ f.continuous.measurable hi
  have hden : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa [Set.union_comm, Set.singleton_union] using dense_generated
  obtain ⟨n,hn⟩ := (finite_frame_bins (lattice 1) elliptic baseHaar hstat hden B hb hfront hδ).exists
  let e := Fintype.equivFin (Samples I n)
  let v (s : Samples I n) := motion (step (lattice 1) elliptic) s.1.val s.2
  have hv (s : Samples I n) : Clears (v s) n := (clears_motion _ _).mono (Nat.le_of_lt_succ s.1.isLt)
  refine ⟨n,_,weight I n ∘ e.symm,v ∘ e.symm,fun i => hv _,fun i => weight_pos _ _,?_,?_⟩
  · exact (e.symm.sum_comp (weight I n)).trans (sum_weight _)
  · intro j d x y hxy
    rcases x with ⟨x⟩
    have hs (s : Samples I n) : roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x))
        (surfaceMotion (hv s) (d+1) y) ≤ (B j).indicator (fun _ => (1:ℝ)) (coset _ (v s*x.toSL2R)) := by
      by_cases he : roundedSite d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) =
          roundedSite d (surfaceMotion (hv s) (d+1) y)
      · simp [roundingFailure,he,Set.indicator]; split <;> norm_num
      · have hb' : coset (lattice 1) (v s*x.toSL2R) ∈ B j := by
          change chartPosition (coset (lattice 1) (v s*x.toSL2R)) ∈ S j
          rw [chartPosition_site d]
          apply hcover j d _ (surfaceMotion (hv s) (d+1) y)
          · exact (surfaceMotion_dist_le (hv s) (d+1) (projectPoint _ x) y).trans hxy
          · exact he
        simp [roundingFailure,he,Set.indicator_of_mem hb']
    have hmean := (abs_lt.mp (hn j x.toSL2R)).2
    have hsum : (∑ s : Samples I n, (weight I n s : ℝ) *
        roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) (surfaceMotion (hv s) (d+1) y))
        ≤ wordMean (lattice 1) elliptic n x.toSL2R ((B j).indicator (fun _ => (1:ℝ))) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (by exact_mod_cast (weight_pos n s).le)
    have reindex := e.symm.sum_comp (fun s => (weight I n s : ℝ) *
      roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) (surfaceMotion (hv s) (d+1) y))
    apply reindex.trans_le
    linarith [hle j,hm j]

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverPackBins

/-!
# Actual pack-motion means in the product host

The averaging length can be selected once for a finite catalog of ordered
segment speeds and relative bin tests, before the cover level or any pack
widths are given. Independent uniform deck post-translations divide each
relative bin probability by the exact number of product tiles. Thus the
total error over tile addresses does not grow with the depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Hecke Epoch Set Finset Filter
open scoped Classical Topology ENNReal BoundedContinuousFunction

/-- The finite Hecke alphabet used in an actual motion word. -/
abbrev Letters := Cosets (intersection (lattice 1) elliptic)

/-- Enumerate the finite branch alphabet of the actual quaternion correspondence. -/
noncomputable instance letterFintype : Fintype Letters := @Fintype.ofFinite _ finite_elliptic_indices.1

private theorem baseHaar_stationary (f : Cosets (lattice 1) →ᵇ ℝ) :
    ∫ x, operator (lattice 1) elliptic f x ∂baseHaar = ∫ x, f x ∂baseHaar := by
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := @Fintype.ofFinite _ finite_elliptic_indices.2
  have hi : Integrable f baseHaar := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact Hecke.integral_average (lattice 1) _ elliptic (exact_position_frame_tile 0).1
    (exact_position_frame_tile 0).2 (positionFrameTile_mass 0) _ f.continuous.measurable hi

variable {I : Type*} [Fintype I]

/-- The probability of one relative bin and one tile under the actual finite motion choices. -/
noncomputable def actualBinMass {d n : ℕ} (speed : I → ℝ) (B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)))
    (x : Equiv.Perm I → I → SL) (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d)
    (h : I → Deck d) : ℝ :=
  ∑ s : PackSample (lattice 1) elliptic I d n, (packWeight (lattice 1) elliptic s : ℝ) *
    if shiftedAddress s.2.2 (carry s.1 s.2.1) = h then
      ((segmentChart speed s.1) ⁻¹' B).indicator 1 (productPoint (lattice 1) elliptic n (x s.1) s.2.1)
    else 0

private theorem real_jointLaw (speed : I → ℝ) (B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))) :
    ((productPositions I).prod (idealDirectionLaw speed)).real B =
      (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ p, (classLaw speed p).real B := by
  have hfin (p : Equiv.Perm I) : IsFiniteMeasure (classLaw speed p) := by
    dsimp [classLaw]; infer_instance
  simp only [Measure.real_def,jointLaw_eq_mixture,Measure.smul_apply,smul_eq_mul,
    Measure.finsetSum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun p _ => measure_ne_top (classLaw speed p) B)]

/-- Uniform per-address estimate for all source segment types and all levels. An arbitrary
dependence of the carry on the source address, relative frame, and motion words is allowed. -/
theorem pack_address_error {T J : Type*} [Finite T] [Finite J] (speed : T → I → ℝ)
    (B : T → J → Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))) (hB : ∀ t j, MeasurableSet (B t j))
    (hn : ∀ t j, ((productPositions I).prod (idealDirectionLaw (speed t))) (frontier (B t j)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t j d (x : Equiv.Perm I → I → SL)
      (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d) (h : I → Deck d),
      |actualBinMass (speed t) (B t j) x carry h -
        ((productPositions I).prod (idealDirectionLaw (speed t))).real (B t j) / Fintype.card (I → Deck d)| <
        ε / Fintype.card (I → Deck d) := by
  have hd : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa only [Set.union_singleton] using dense_generated
  have he := product_chart_bin_estimate (lattice 1) elliptic baseHaar baseHaar_stationary hd
    (T := T × Equiv.Perm I) (fun a => segmentChart (speed a.1) a.2) (fun a => classLaw (speed a.1) a.2)
    (fun a => segmentChart_preserving _ _) (fun a => segmentChart_ae_continuous _ _)
    (fun a j => B a.1 j) (fun a j => hB a.1 j) (fun a j => class_frontier_null _ _ (hn a.1 j)) hε
  filter_upwards [he] with n hnear t j d x carry h
  let P (p : Equiv.Perm I) := (productLaw (lattice 1) elliptic n (x p)).toMeasure.real
    (segmentChart (speed t) p ⁻¹' B t j)
  let Q (p : Equiv.Perm I) := (classLaw (speed t) p).real (B t j)
  let k : ℝ := Fintype.card (Equiv.Perm I)
  let v : ℝ := Fintype.card (I → Deck d)
  have hk : 0 < k := by dsimp [k]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hsum : |∑ p, (P p-Q p)| < k*ε := by
    apply (abs_sum_le_sum_abs _ _).trans_lt
    have hall : ∀ p : Equiv.Perm I, |P p-Q p| < ε := fun p => hnear (t,p) j (x p)
    simpa [k, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hall p)
  have hmass : actualBinMass (speed t) (B t j) x carry h = (k*v)⁻¹ * ∑ p, P p :=
    pack_single_address_mean (lattice 1) elliptic x carry h _ (fun p => (hB t j).preimage
      (segmentChart_preserving (speed t) p).measurable)
  rw [hmass,real_jointLaw]
  change |(k*v)⁻¹ * ∑ p, P p - k⁻¹ * (∑ p, Q p) / v| < ε/v
  rw [show (k*v)⁻¹ * ∑ p, P p - k⁻¹ * (∑ p, Q p) / v =
    (∑ p, (P p-Q p))/(k*v) from by rw [Finset.sum_sub_distrib]; field_simp,
    abs_div, abs_of_pos (mul_pos hk hv), div_lt_div_iff₀ (mul_pos hk hv) hv]
  nlinarith only [mul_lt_mul_of_pos_right hsum hv]

/-- Summing the per-address errors over the entire growing cover gives a variation
bound that depends only on the fixed number of crossing directions. -/
theorem pack_bin_variation {T B : Type*} [Finite T] [Fintype B] (D : ℕ) (hD : 0 < D)
    (speed : T → I → ℝ) (code : T → (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)) → B)
    (hB : ∀ t b, MeasurableSet (code t ⁻¹' {b}))
    (hn : ∀ t b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (frontier (code t ⁻¹' {b})) = 0) :
    ∀ᶠ n in atTop, ∀ t d (x : Equiv.Perm I → I → SL)
      (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d),
      (∑ a : (I → Deck d) × B, |actualBinMass (speed t) (code t ⁻¹' {a.2}) x carry a.1 -
        ((productPositions I).prod (idealDirectionLaw (speed t))).real (code t ⁻¹' {a.2}) /
          Fintype.card (I → Deck d)|) ≤ 1 / (2*(D:ℝ)) := by
  let b : ℝ := Fintype.card B
  let δ := 1 / ((2*(D:ℝ))*(b+1))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have err := pack_address_error speed (fun t b => code t ⁻¹' {b}) hB hn hδ
  filter_upwards [err] with n he t d x carry
  let v : ℝ := Fintype.card (I → Deck d)
  have hv : 0 < v := by dsimp [v]; positivity
  calc
    _ ≤ ∑ _a : (I → Deck d) × B, δ/v := Finset.sum_le_sum fun a _ => (he t a.2 d x carry a.1).le
    _ = b * δ := by simp [v,b,Fintype.card_prod, nsmul_eq_mul]; field_simp
    _ ≤ _ := by dsimp [δ]; field_simp; linarith

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBandCircuit

/-! # Emitting the boundaries of every direction band

For each bin the common width of its inverse seed determines the right end of a prefix.
The two adjacent residual cuts and the final tail are computed without iterating over any
cable bits. All output rows share the DAG supplying the bin directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open Word Shortening.SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

private def endpointExpr (D : ℕ) (b : Band D) (right : Bool) : WidthExpr (LocalWord D) :=
  let pool := Sum.inl 1
  match b, right with
  | none, false => scaleExpr pool D
  | none, true => .field (.inl 0)
  | some (i,true), false => scaleExpr pool i.val
  | some (i,false), true => scaleExpr pool (i.val+1)
  | some (i,_), _ => .binary .add (scaleExpr pool i.val) (.field (.inr i))

/-- Choose the left or right endpoint of the allocator's actual cut interval. -/
def bandEnd {D : ℕ} (c pool : ℕ) (take : Fin D → ℕ) (b : Band D) (right : Bool) : ℕ :=
  if right then (bandCuts c pool take b).2 else (bandCuts c pool take b).1

private theorem endpoint_eval {D : ℕ} (x : LocalWord D → ℕ) (b : Band D) (r : Bool) :
    (endpointExpr D b r).eval x = bandEnd (x (.inl 0)) (x (.inl 1)) (fun i => x (.inr i)) b r := by
  rcases b with _ | ⟨i,t⟩
  · cases r <;> simp [endpointExpr,bandEnd,bandCuts,WidthExpr.eval,scale_eval]
  · cases t <;> cases r <;> simp [endpointExpr,bandEnd,bandCuts,WidthExpr.eval,Op.apply,scale_eval]

private theorem endpoint_fits {D w : ℕ} (x : LocalWord D → ℕ)
    (h : ∀ j, x j < 2^w) (hd : D * x (.inl 1) ≤ x (.inl 0))
    (ht : ∀ i, x (.inr i) ≤ x (.inl 1)) (b : Band D) (r : Bool) :
    (endpointExpr D b r).Fits w x := by
  let pool := x (.inl 1)
  have hscale (k : ℕ) (hk : k ≤ D) : (scaleExpr (.inl 1) k).Fits w x :=
    scale_fits w _ _ _ (h _) ((Nat.mul_le_mul_right pool hk).trans_lt (hd.trans_lt (h _)))
  rcases b with _ | ⟨i,t⟩
  · cases r
    · exact hscale D le_rfl
    · exact h _
  · have hadd : (.binary .add (scaleExpr (.inl 1) i.val) (.field (.inr i)) :
        WidthExpr (LocalWord D)).Fits w x := by
      refine ⟨hscale i.val i.isLt.le,h _,?_⟩
      simp only [Op.apply,WidthExpr.eval,scale_eval]
      calc
        i.val * pool + x (.inr i) ≤ i.val * pool + pool := Nat.add_le_add_left (ht i) _
        _ = (i.val+1) * pool := (Nat.succ_mul _ _).symm
        _ ≤ D * pool := Nat.mul_le_mul_right _ i.isLt
        _ < _ := hd.trans_lt (h _)
    cases t <;> cases r
    · exact hadd
    · exact hscale _ i.isLt
    · exact hscale _ i.isLt.le
    · exact hadd

/-- Total number of arithmetic operations across the fixed one-bin cuts. -/
def endpointNodes (D : ℕ) : ℕ :=
  ∑ i : Band D × Bool, (endpointExpr D i.1 i.2).nodes

/-- Emit both endpoints for every band of every bin. The gate cost scales linearly with
the number of bins; the geometric dimension occurs only in the fixed multiplier. -/
theorem endpoints_frame {A σ : Type*} [Fintype A] [Fintype σ] (D w : ℕ)
    (directory : Frame σ (A × LocalWord D × Fin w)) :
    ∃ f : Frame σ (A × Band D × Bool × Fin w),
      f.size ≤ directory.size + 1 + Fintype.card A * (endpointNodes D * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (a : A),
        let fields := fun i => value (fun j => directory.eval x (a,i,j))
        D * fields (.inl 1) ≤ fields (.inl 0) →
        (∀ d, fields (.inr d) ≤ fields (.inl 1)) →
        ∀ b r, value (fun j => f.eval x (a,b,r,j)) =
          bandEnd (fields (.inl 0)) (fields (.inl 1)) (fun i => fields (.inr i)) b r := by
  let row (i : A × (Band D × Bool)) :=
    ((endpointExpr D i.2.1 i.2.2).frame w).subst (Frame.initial (fun p => (i.1,p)))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames row
  let names (z : A × Band D × Bool × Fin w) : Σ _ : A × (Band D × Bool), Fin w :=
    ⟨(z.1,z.2.1,z.2.2.1),z.2.2.2⟩
  refine ⟨(joint.select names).subst directory, ?_, ?_⟩
  · have hsum : (∑ i, (row i).size) ≤ Fintype.card A * (endpointNodes D * (100*(w+1)^2)) := by
      simp only [row, Frame.subst_size, Frame.initial_size,zero_add]
      calc
        _ ≤ ∑ i : A × (Band D × Bool), (endpointExpr D i.2.1 i.2.2).nodes * (100*(w+1)^2) :=
          Finset.sum_le_sum (fun i _ => (endpointExpr D i.2.1 i.2.2).frame_size w)
        _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,endpointNodes,mul_assoc,Nat.cast_id]
    rw [Frame.subst_size,Frame.select_size]
    omega
  · intro x a fields hd ht b r
    let z := fun i : LocalWord D × Fin w => directory.eval x (a,i)
    have hz : (fun j => (joint.select names).eval (directory.eval x) (a,b,r,j)) =
        ((endpointExpr D b r).frame w).eval z := by
      funext j
      simp only [Frame.select_eval, names,he,row,Frame.subst_eval]
      congr 1
      funext i
      simp [z]
    have hv : (fun j => ((joint.select names).subst directory).eval x (a,b,r,j)) =
        ((endpointExpr D b r).frame w).eval z := by
      simpa only [Frame.subst_eval] using hz
    rw [hv, (endpointExpr D b r).frame_value w z (endpoint_fits fields (fun i => value_lt _) hd ht b r),
      endpoint_eval]

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStaticRowEmit

/-!
# Full old-cable row circuit after bin-directory lookup

The directory provides the seed number, old endpoint names, split width and
padding-site name. Both terminal-site addresses are computed by fixed-template
arithmetic before the row enable and orientation mux. The source gates are
charged only once across the entire table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort

/-- Directory words needed after the sorted split widths and inverse seed IDs are available. -/
inductive DirectoryWord | oldSrc | oldDst | span | seed | pad deriving DecidableEq
instance : Fintype DirectoryWord := ⟨{.oldSrc,.oldDst,.span,.seed,.pad}, by intro f; cases f <;> simp⟩

/-- Input block before computing the terminal-site identifiers. -/
abbrev DirectoryInput (w : ℕ) := Flag ⊕ (DirectoryWord × Fin w)

/-- All candidate rows in the three old-band rectangles, independent of the histogram. -/
abbrev Row (oldEdges D : ℕ) := Fin oldEdges × Band D × Fin 3

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The six row words after computing the two signed terminal names from the inverse seed ID. -/
noncomputable def expandWords (oldSites : ℕ) (axis : Fin D) (raw : DirectoryWord → ℕ) : Word → ℕ
  | .oldSrc => raw .oldSrc | .oldDst => raw .oldDst | .span => raw .span | .pad => raw .pad
  | .terminalPos => address e oldSites axis true (raw .seed)
  | .terminalNeg => address e oldSites axis false (raw .seed)

private def expandPin {R : Type*} {w : ℕ} :
    R × Input w → (R × DirectoryInput w) ⊕ (R × Bool × Fin w)
  | (r,.inl f) => .inl (r,.inl f)
  | (r,.inr (.oldSrc,j)) => .inl (r,.inr (.oldSrc,j))
  | (r,.inr (.oldDst,j)) => .inl (r,.inr (.oldDst,j))
  | (r,.inr (.span,j)) => .inl (r,.inr (.span,j))
  | (r,.inr (.pad,j)) => .inl (r,.inr (.pad,j))
  | (r,.inr (.terminalPos,j)) => .inr (r,true,j)
  | (r,.inr (.terminalNeg,j)) => .inr (r,false,j)

/-- Boolean circuit for every reserved hook and retained cable row. The cost is linear in the
number of old descriptors at fixed dimension and paid identity, and quadratic in word bits. -/
theorem exists_oldBandFrame {σ : Type*} [Fintype σ] (oldSites oldEdges w : ℕ)
    (source : Frame σ (Row oldEdges D × DirectoryInput w)) :
    ∃ f : Frame σ (Row oldEdges D × Output w),
      f.size ≤ source.size + 1 + oldEdges * (2*D+1) * 3 *
        (2 * nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) ∧
      ∀ (x : σ → Bool) (r : Row oldEdges D),
        let flags := fun t => source.eval x (r,.inl t)
        let raw := fun t => value (fun j => source.eval x (r,.inr (t,j)))
        (enabled r.2.2 (isPrefix r.2.1) flags = true → r.2.2.val < 2 →
          ∀ side, address e oldSites (direction r.2.1) side (raw .seed) < 2^w) →
        f.eval x (r,.inl ()) = enabled r.2.2 (isPrefix r.2.1) flags ∧
        ∀ c, value (fun j => f.eval x (r,.inr (c,j))) =
          columnValue r.2.2 (isPrefix r.2.1) flags (expandWords e oldSites (direction r.2.1) raw) c := by
  let R := Row oldEdges D
  let seeds : Frame (R × DirectoryInput w) (R × Fin w) := Frame.initial fun z => (z.1,.inr (.seed,z.2))
  obtain ⟨term,hterm,termValue⟩ := exists_terminalFrame e oldSites (fun r : R => direction r.2.1) w seeds
  let complete := term.withInput.select expandPin
  let kind := fun r : R => r.2.2
  let matched := fun r : R => isPrefix r.2.1
  let localRows := frame kind matched complete
  refine ⟨localRows.subst source,?_,?_⟩
  · have hc : Fintype.card R = oldEdges*(2*D+1)*3 := by
      simp [R,Row,Band,Nat.mul_assoc,Nat.mul_comm]
    have hcpl : complete.size = term.size := by simp [complete]
    have hs := frame_size kind matched complete
    have hseed : seeds.size = 0 := Frame.initial_size _
    rw [hseed,zero_add] at hterm
    rw [hcpl] at hs
    rw [Frame.subst_size]
    change source.size + (frame kind matched complete).size ≤ _
    rw [hc] at hs hterm
    calc
      _ ≤ source.size + ((1 + oldEdges*(2*D+1)*3*(2*nodeBudget e*(100*(w+1)^2))) +
        oldEdges*(2*D+1)*3*(64*(1+3*w))) := Nat.add_le_add_left (hs.trans (Nat.add_le_add_right hterm _)) _
      _ = _ := by ring
  · intro x r flags raw hfit
    let y := source.eval x
    let z := fun i => complete.eval y (r,i)
    have hf : (z ∘ Sum.inl) = flags := by
      funext t
      simp [z,complete,expandPin,Frame.select_eval,Frame.withInput_eval_inl,flags,y]
    let actual := fun t : Word => value (fun j => z (.inr (t,j)))
    let ideal := expandWords e oldSites (direction r.2.1) raw
    have hcopy (t : Word) (hpos : t ≠ .terminalPos) (hneg : t ≠ .terminalNeg) : actual t = ideal t := by
      cases t <;> first | contradiction | (simp only [actual,ideal,z,complete,expandPin,expandWords,
        Frame.select_eval,Frame.withInput_eval_inl]; rfl)
    have he := frame_eval kind matched complete y r
    change localRows.eval y (r,.inl ()) = enabled (kind r) (matched r) (z ∘ Sum.inl) ∧
      ∀ c, value (fun j => localRows.eval y (r,.inr (c,j))) =
        columnValue (kind r) (matched r) (z ∘ Sum.inl) actual c at he
    rw [hf] at he
    simp only [Frame.subst_eval]
    refine ⟨he.1,fun c => (he.2 c).trans ?_⟩
    change columnValue r.2.2 (isPrefix r.2.1) flags actual c = columnValue r.2.2 (isPrefix r.2.1) flags ideal c
    cases hp : enabled r.2.2 (isPrefix r.2.1) flags
    · cases c <;> simp [columnValue,hp,hcopy .pad (by decide) (by decide)]
    · by_cases hk : r.2.2.val = 2
      · cases c <;> simp [columnValue,hp,activeWord,hk,hcopy .span (by decide) (by decide),
          hcopy .oldSrc (by decide) (by decide),hcopy .oldDst (by decide) (by decide)]
      · have haddr (side : Bool) : value (fun j => term.eval y (r,side,j)) =
            address e oldSites (direction r.2.1) side (raw .seed) := by
          have hs : value (fun j => seeds.eval y (r,j)) = raw .seed := by simp [seeds,raw,y]
          exact (termValue y r side (by rw [hs]; exact hfit hp (by omega) side)).trans
            (congrArg (address e oldSites (direction r.2.1) side) hs)
        have hall : actual = ideal := by
          funext t
          cases t <;> first | exact hcopy _ (by decide) (by decide) |
            (simp only [actual,ideal,z,complete,expandPin,expandWords,Frame.select_eval,Frame.withInput_eval_inr];
             exact haddr _)
        rw [hall]

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end
