module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0211
public import OAI.Computability.BorderVNP.PlaneProof.S0068
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0144
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0179

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryDenseStep

/-! # A physical combining step on the stable public cable order

Before choosing blocks the public machine orders the disjoint input cables
by their sparse row IDs. Its actual placed crossing therefore acts on this
reindexed input. A different order can choose different cable ends for a
given histogram. Tensor preservation uses the exact crossing identity on the
reindexed input itself.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening CombiningStep
open scoped Classical

variable {D k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Type} [Fintype B] {m : ℕ}

/-- All disjoint child cable names before stable sorting. -/
noncomputable abbrev raw (child : Fin k → PlacedPack D P bits K I d) :=
  parallelPacks fun i => (child i).pack

/-- Physical source for a shortening node after the input names are sorted.
The endpoint lifts belong to the slots actually selected in this order. -/
structure Stage (m : ℕ) (B : Type) [Fintype B] (d' : ℕ) (child : Fin k → PlacedPack D P bits K I d) where
  /-- Number of public input cable rows, including padding. -/
  rowCount : ℕ
  /-- Stable occupied row of each disjoint input cable. -/
  slot : (raw child).layout.Edge ↪ Fin rowCount
  /-- Measured bin name of an original cable after the chosen motions. -/
  bin : (raw child).layout.Edge → Option ((I → Deck (d'+1)) × B)
  /-- Direction permutation of the seed bins. -/
  perm : Fin D → Equiv.Perm ((I → Deck (d'+1)) × B)
  /-- Sign orientation of every old cable. -/
  positive : (raw child).layout.Edge → Bool
  /-- The canonical placement and lifts on the actual sorted interval decomposition. -/
  placed : Placement (m := m) (DirectoryCircuit.densePack (raw child) slot)
    (CutCircuit.denseBin (raw child).layout slot bin) perm I (SurfaceHost I (d'+1))

namespace Stage

variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child) (e : PaidIdentity K D m)

/-- Input actually presented to the interval allocator. -/
noncomputable abbrev input := DirectoryCircuit.densePack (raw child) s.slot

/-- The measured label read by each real cable in stable order. -/
noncomputable abbrev label := CutCircuit.denseBin (raw child).layout s.slot s.bin

/-- Source orientation at the sorted row. -/
noncomputable abbrev orient := s.positive ∘ (Names.denseSlot (raw child).layout s.slot).symm

/-- The count of full blocks at each seed in the true, sorted input layout. -/
noncomputable abbrev matched := SeedIntervals.blocks s.input.layout s.label s.perm m

omit [Field K] in
/-- Count words do not change under the stable reordering of the input cables. -/
theorem matched_eq (a : (I → Deck (d'+1)) × B) :
    s.matched a = SeedIntervals.blocks (raw child).layout s.bin s.perm m a := by
  unfold matched SeedIntervals.blocks
  simp only [input,label,DirectoryCircuit.densePack,CutCircuit.dense_count]

/-- Actual attained histograms on the sorted physical network. -/
abbrev Index := Counts e s.input s.label s.perm

/-- This successor uses the real old-band, hook, bank and residual rows
produced by the public serializer. -/
noncomputable def result (q : s.Index e) : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' where
  pack := CombiningStep.output e s.input s.label s.perm s.orient (0,false) q
  site := s.placed.postSites s.input s.label s.perm e s.orient q
  charged := postMask s.input s.label s.perm e s.orient q
  midpoint := s.placed.outputMidpoint s.input s.label s.perm e s.orient q

set_option maxHeartbeats 1200000 in
/-- All histogram successors together equal the original disjoint input tensor.
The first equality is a permutation of input wires and the second is the
sewn crossing identity for the publicly ordered allocator. -/
theorem tensor_sum (x : Ports (fun z : Fin k × P => bits z.2)) :
    (raw child).tensor x = ∑ q : s.Index e, (s.result e q).pack.tensor x := by
  apply (Names.value_denseLayout (raw child).layout s.slot (raw child).table x).symm.trans
  apply (exact_sum e s.input s.label s.perm s.orient (0,false) x).trans
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Finset.univ (s.Index e)) (Subsingleton.elim _ _)

/-- The per-profile charged length is measured on this very output. -/
theorem result_length (q : s.Index e) :
    (s.result e q).length = s.placed.result e s.input s.label s.perm s.orient q := rfl

/-- The per-profile midpoint population is measured on this very output. -/
theorem result_concentration (q : s.Index e) :
    (s.result e q).concentration = s.placed.outputConcentration s.input s.label s.perm e s.orient q := rfl

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckPackConcentration

/-!
# The normalized concentration bound for the compiled pack choices

The input provides all candidate physical counts. The Boolean output chooses
one motion and one deck key per pack and contains the final histogram and
mean numerator. Under the per-candidate second-moment bound, the choices
on these very wires achieve the normalized bound in equation (6.2).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate PackedDeckEnergy

private theorem sum_updates {K : ℕ} (A : ℕ → ℕ) (f : Fin K → ℕ) (hz : A 0 = 0)
    (hs : ∀ i : Fin K, A (i.val+1) = A i.val + f i) : A K = ∑ i, f i := by
  let term t := if ht : t < K then f ⟨t,ht⟩ else 0
  have go (t : ℕ) (ht : t ≤ K) : A t = ∑ r ∈ Finset.range t, term r := by
    induction t with
    | zero => simp [hz]
    | succ t ih =>
      have h := hs ⟨t,ht⟩
      simpa [Finset.sum_range_succ,← ih (by omega),term,show t < K from ht] using h
  rw [go K le_rfl,← Fin.sum_univ_eq_sum_range term]
  exact Finset.sum_congr rfl fun i _ => by simp [term,i.isLt]

/-- Eq. (6.2) for the selected motions on the output wires of the actual
near-linear pack sequence. The circuit has fixed gate constants and a
fixed probability denominator across levels and count widths. -/
theorem packConcentration_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ K l w : ℕ, 0 < K → 1 ≤ l → P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B q l m w K) (PackTracePins B q l m w K),
        f.size ≤ 1 + K*(Fintype.card (Fin q → Deck l)*D*(l+w+1)^p) ∧
        ∀ (z : PackTables B q l m w K → Bool) (H : ℕ),
          (∀ i j b g, tableCount z i j b g ≤ H) →
          packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w →
          ∃ (choice : Fin K → Fin m) (deck : Fin K → Fin q → Deck l),
            (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
            (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q l (deck i) b) ∧
            (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
              ∑ i, tableCount z i (choice i) b (deck i*g)) ∧
            (∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z K b =
              ParseBatchSort.value (fun s => f.eval z (.inl (.inr (b,s))))) ∧
            ∀ radius : ℝ, 0 ≤ radius →
              (∀ i j, (Fintype.card (Fin q → Deck l) : ℝ) *
                Epoch.binEnergy (fun a : (Fin q → Deck l) × B => (tableCount z i j a.2 a.1 : ℝ)) ≤ radius^2) →
              Real.sqrt (Fintype.card (Fin q → Deck l)) * Real.sqrt (Epoch.binEnergy
                (fun a : (Fin q → Deck l) × B =>
                  (∑ i, moved (tableCount z) i (choice i,deck i) a)/K -
                  (∑ i, Epoch.motionMean (motionWeight (fun _ => prob)) (moved (tableCount z)) i a)/K)) ≤
                radius / Real.sqrt K := by
  obtain ⟨P,D,p,hP,make⟩ := packSequence_frames B q m prob hn hs
  refine ⟨P,D,p,hP,?_⟩
  intro K l w hK hl hw
  obtain ⟨step,f,hsize,verified,trace⟩ := make K l w hl hw
  refine ⟨f,hsize,?_⟩
  intro z H hc hcap
  choose choice deck state using allStates prob hn hs step verified z hc hcap
  have updates (i : Fin K) (b : B) (g : Fin q → Deck l) : bankAt step z (i.val+1) b g =
      bankAt step z i.val b g + tableCount z i (choice i) b (deck i*g) :=
    ((nextBank_eq step z i).1 b g).trans ((state i).accumulated b g)
  have hstart (b : B) (g : Fin q → Deck l) : (bankAt step z 0 b g : ℚ) = baseAt prob z 0 b := by
    simp [baseAt]
  have picked (i : Fin K) : CoverDeck.increment
      (fun b g => (bankAt step z i.val b g : ℚ) - baseAt prob z i.val b)
      (fun b g => (tableCount z i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean prob (tableCount z i) b 1)
      (deck i) ≤ ∑ j, prob j * uniformScore (bankAt step z i.val) (tableCount z i j) (baseAt prob z i.val)
        (fun b => PackedDeckMean.mean prob (tableCount z i) b 1) := (state i).selected.increment_le
  have hT := (runBankBounds prob hn hs step verified z hc hcap K le_rfl).2
  refine ⟨choice,deck,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [trace z]
    exact (state i).selected.flags j
  · intro i b
    rw [trace z]
    exact (state i).selected.key b
  · intro b g
    rw [trace z]
    exact sum_updates (fun t => bankAt step z t b g) _ (bankAt_zero step z b g) (fun i => updates i b g)
  · intro b
    rw [trace z]
    exact hT b
  · intro radius hr hbound
    have h := run_concentrated hK hr (fun _ => prob) (fun _ => hn) (fun _ => hs) (tableCount z)
      (bankAt step z) (baseAt prob z) choice deck hstart updates (baseAt_succ prob z) picked
      (fun i j => by simpa only [energy_cast_counts] using hbound i j)
    rw [normalized_array (fun _ => prob) (tableCount z) (bankAt step z) (baseAt prob z) choice deck
      hstart updates (baseAt_succ prob z)] at h
    exact h

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckPackWidth

/-!
# A logarithmic count width for the physical pack selector

The entire sequence of comparisons fits in a word whose length is logarithmic
in the tile volume, candidate denominator, pack count, and raw cell bound.
The same width satisfies the upper-width condition of the sparse physical
histogram circuits after a polynomial increase in their size parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate

/-- A public working width depending only on numerical layout bounds. -/
def packWidth (n P k H : ℕ) := Nat.clog 2 ((n+P+k+H+2)^12)

private theorem maxCharge_lt (n P k H : ℕ) :
    let N := k*H+H
    let D := P*n
    let L := D*(k*H)+P*(n*N)
    N + L + 3*D*n^2*N^2 + 2*n^2*L*N < (n+P+k+H+2)^12 := by
  let s := n+P+k+H+2
  let N := k*H+H
  let D := P*n
  let L := D*(k*H)+P*(n*N)
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hn : n ≤ s := by dsimp [s]; omega
  have hp : P ≤ s := by dsimp [s]; omega
  have hk : k+1 ≤ s := by dsimp [s]; omega
  have hh : H ≤ s := by dsimp [s]; omega
  have hN : N ≤ s^2 := by
    simpa [N,Nat.add_mul,pow_two] using Nat.mul_le_mul hk hh
  have hD : D ≤ s^2 := by simpa [D,pow_two] using Nat.mul_le_mul hp hn
  have hL : L ≤ 2*s^4 := by
    have h₁ := Nat.mul_le_mul hD ((Nat.le_add_right (k*H) H).trans hN)
    have h₂ := Nat.mul_le_mul hD hN
    calc
      L = D*(k*H)+D*N := by simp [L,D,Nat.mul_assoc]
      _ ≤ s^2*s^2+s^2*s^2 := Nat.add_le_add h₁ h₂
      _ = 2*s^4 := by rw [← pow_add,two_mul]
  have h₁ : 3*D*n^2*N^2 ≤ 3*s^8 := calc
    _ ≤ 3*s^2*s^2*(s^2)^2 := by gcongr
    _ = _ := by simp only [mul_assoc,← pow_mul,← pow_add]
  have h₂ : 2*n^2*L*N ≤ 4*s^8 := calc
    _ ≤ 2*s^2*(2*s^4)*s^2 := by gcongr
    _ = 4*(s^2*s^4*s^2) := by change _ = (2*2)*(s^2*s^4*s^2); ac_rfl
    _ = 4*s^8 := by rw [← pow_add,← pow_add]
  have h28 := Nat.pow_le_pow_right (show 0 < s by omega) (show 2 ≤ 8 by decide)
  have h48 := Nat.pow_le_pow_right (show 0 < s by omega) (show 4 ≤ 8 by decide)
  have hbase : 10 < s^4 := lt_of_lt_of_le (by decide : 10 < 2^4) (Nat.pow_le_pow_left hs 4)
  calc
    N+L+3*D*n^2*N^2+2*n^2*L*N ≤ 10*s^8 := by
      have hl := Nat.mul_le_mul_left 2 h48
      omega
    _ < s^4*s^8 := Nat.mul_lt_mul_of_pos_right hbase (pow_pos (by omega) _)
    _ = s^12 := (pow_add s 4 8).symm

/-- The denominator, raw counts, and every scalar in the compiled sequence
fit without truncation at the public width. -/
theorem packWidth_fits (n P k H : ℕ) :
    P < 2^packWidth n P k H ∧ H < 2^packWidth n P k H ∧ packRunWidth n P k H ≤ packWidth n P k H := by
  let s := n+P+k+H+2
  let w := packWidth n P k H
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hp : s^12 ≤ 2^w := Nat.le_pow_clog (by decide) _
  have hbase : s ≤ s^12 := (pow_one s).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 12))
  have hp' : P < 2^w := ((show P < s by dsimp [s]; omega).trans_le hbase).trans_le hp
  have hh : H < 2^w := ((show H < s by dsimp [s]; omega).trans_le hbase).trans_le hp
  refine ⟨hp',hh,?_⟩
  let N := k*H+H
  let D := P*n
  let L := D*(k*H)+P*(n*N)
  let M := N+L+3*D*n^2*N^2+2*n^2*L*N
  have hM : M < 2^w := (maxCharge_lt n P k H).trans_le hp
  change M.log2+1 ≤ w
  by_cases hz : M = 0
  · have hw : 0 < w := by
      by_contra! he
      have : w = 0 := by omega
      rw [this,pow_zero] at hp
      omega
    simpa [hz] using (show 1 ≤ w from hw)
  · exact (Nat.log2_lt hz).mpr hM

/-- The public word length is at most twelve times the logarithm of its
ordinary layout parameters. -/
theorem packWidth_le (n P k H : ℕ) : packWidth n P k H ≤ 12*Nat.clog 2 (n+P+k+H+2) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 12

/-- A common polynomial size parameter covers both physical rows and the
upper-width requirement of sparse histogram generation. -/
def packPadding (T n P k H : ℕ) := T+(n+P+k+H+2)^12

theorem packPadding_fits (T n P k H : ℕ) :
    T ≤ packPadding T n P k H ∧ packWidth n P k H ≤ Nat.clog 2 (packPadding T n P k H+1) := by
  refine ⟨Nat.le_add_right _ _,Nat.clog_mono_right _ ?_⟩
  dsimp [packPadding]
  omega

/-- The logarithm charged by the padded physical histogram stays logarithmic
in the original row count and layout parameters. -/
theorem packPadding_log (T n P k H : ℕ) :
    Nat.clog 2 (packPadding T n P k H+n+2) ≤ 13*Nat.clog 2 (T+n+P+k+H+3) := by
  let s := T+n+P+k+H+3
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hbase : T+n+2 ≤ s := by dsimp [s]; omega
  have hp := Nat.pow_le_pow_left (show n+P+k+H+2 ≤ s by dsimp [s]; omega) 12
  have hlarge : s ≤ s^12 := (pow_one s).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 12))
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  calc
    packPadding T n P k H+n+2 ≤ 2*s^12 := by dsimp [packPadding]; omega
    _ ≤ s*s^12 := Nat.mul_le_mul_right _ hs
    _ = s^13 := (pow_succ' s 12).symm
    _ ≤ 2^(13*Nat.clog 2 s) := by
      rw [mul_comm,pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 13

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryPhysical

/-! # Physical input and tape allowances for a sparse cell contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales CellMacro CellMacro.Generator RoutingISA

private theorem width_le_input {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≤ 1) :
    width n a ≤ n := by
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) ha)
  simpa only [width,Real.rpow_one,Nat.floor_natCast] using h

/-- Space and time at the actual word interface for a cell with the given local load.
Any additional private translation uses its own measured clock in this statement. -/
theorem eventually_compiled_load_log (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ D : Directory, D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      ∀ (payload : List Bool) (extra : ℕ),
      payload.length ≤ B*((M+1)^2+E+1)*(logWidth r n+1)^j →
      extra ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w) + generatedWork (D.program p)+extra) ≤ n^25 := by
  obtain ⟨C,k,_,runtime⟩ := directory_runtime_polynomial A
  obtain ⟨ω,hω,room⟩ := eventually_private_budget (max k j)
  refine ⟨ω,hω,?_⟩
  filter_upwards [room (B+C),eventually_ge_atTop 1] with n budget hn
  intro r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra hlen he
  have hmn := hM.trans (width_le_input hn (by norm_num))
  have hen := hE.trans (width_le_input hn (by norm_num))
  have run := runtime n M E p hmn hen D st hf hc hg
  let L := (logWidth r n+1)^(max k j)
  have hp (d : ℕ) (hd : d ≤ max k j) : (n.size+1)^d ≤ L :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ (size_le_logWidth n r hr)) d).trans
      (Nat.pow_le_pow_right (by omega) hd)
  have hsmall : (logWidth r n+1)^j ≤ L := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  have hbig := hp k (le_max_left ..)
  have hpre := hlen.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right B C)) hsmall)
  let T := (M+E+1)^96*L
  have hclock : generatedWork (D.program p) ≤ C*T := by
    rw [show C*T = C*(M+E+1)^96*L from (Nat.mul_assoc ..).symm]
    exact run.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (by decide))) hbig)
  have hmore : extra ≤ B*T := by
    rw [show B*T = B*(M+E+1)^96*L from (Nat.mul_assoc ..).symm]
    exact he.trans (Nat.mul_le_mul_left _ hsmall)
  have hwork : generatedWork (D.program p)+extra ≤ (B+C)*(M+E+1)^96*L := by
    rw [Nat.mul_assoc,Nat.add_mul]
    change _ ≤ B*T+C*T; omega
  obtain ⟨hq,ht⟩ := budget r M E w hr hrω hM hE hw hwn payload _ hpre hwork
  exact ⟨hq,by simpa only [Nat.add_assoc] using ht⟩

/-- Specialize the input and translation costs to a polynomial in the binary input length. -/
theorem eventually_compiled_load (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ D : Directory, D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      ∀ (payload : List Bool) (extra : ℕ),
      payload.length ≤ B*((M+1)^2+E+1)*(n.size+1)^j →
      extra ≤ B*(M+E+1)^96*(n.size+1)^j →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w) + generatedWork (D.program p)+extra) ≤ n^25 := by
  obtain ⟨ω,hω,hp⟩ := eventually_compiled_load_log A B j
  refine ⟨ω,hω,?_⟩
  filter_upwards [hp] with n hn
  intro r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra hlen he
  have h := Nat.pow_le_pow_left (Nat.succ_le_succ (size_le_logWidth n r hr)) j
  exact hn r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra
    (hlen.trans (Nat.mul_le_mul_left _ h)) (he.trans (Nat.mul_le_mul_left _ h))

end CellSparse

namespace RoutingISA.CompactMachine

open Filter TeamScales CellSparse CellMacro CellMacro.Generator

/-- The concrete serialized call with its initial boundary literals meets both machine limits. -/
theorem eventually_serialized_clock (A : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E → c.directory.StaticBounds A M →
      c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      (CompactFrame.pack w (serialized 8 c.stmt)).length ≤ width n (1/2) ∧ 2*c.allowance w 8 ≤ n^25 := by
  obtain ⟨P,_,syntaxBound⟩ := uniform_program_input_size A
  obtain ⟨ω,hω,hp⟩ := eventually_compiled_load A (P+111) 1
  refine ⟨ω,hω,?_⟩
  filter_upwards [hp,eventually_ge_atTop 1] with n hn hn1
  intro r M E w hr hrω hM hE hw hwn c he st hf hc hg
  let s := c.directory.program c.privateWires
  have hmn := hM.trans (width_le_input hn1 (by norm_num))
  have hen := hE.trans (width_le_input hn1 (by norm_num))
  have hs := (syntaxBound n M E c.privateWires c.directory hmn hen st hf).2
  let Y := (M+1)^2+E+1
  let L := n.size+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hY : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have hEY : E ≤ Y := by dsimp [Y]; omega
  have hEL : c.external.length ≤ Y*L := (he.trans hEY).trans (Nat.le_mul_of_pos_right _ hL)
  have hsize : (serialized 8 c.stmt).length ≤ (P+111)*Y*L^1 := by
    rw [CellInput.stmt,serialized_withExternal,List.length_append,length_externalRecords,pow_one,Nat.mul_assoc,Nat.add_mul]
    have hb := hs.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left P hY))
    rw [Nat.mul_assoc] at hb
    omega
  have hX : 1 ≤ M+E+1 := by omega
  have hX' : M+E+1 ≤ (M+E+1)^96 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hX (show 1 ≤ 96 by decide)
  have he' : c.external.length ≤ (M+E+1)^96*L := (he.trans (show E ≤ M+E+1 by omega)).trans
    (hX'.trans (Nat.le_mul_of_pos_right _ hL))
  have hm : 111*c.external.length ≤ (P+111)*(M+E+1)^96*L^1 := by
    rw [pow_one,Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.le_add_left ..) he'
  obtain ⟨hq,ht⟩ := hn r M E w c.privateWires hr hrω hM hE hw hwn c.directory st hf hc hg _ _ hsize hm
  refine ⟨hq,?_⟩
  have hgen := scanCost_withExternal c.external s (clocks 8) 8 []
  obtain ⟨hslen,hbudget⟩ := byteCosts_withExternal c.external s []
  change scanCost (jobs (clocks 8) 8 c.stmt []) = 104*c.external.length + scanCost _ at hgen
  change (stream (c.stmt.expand [])).length = 2*c.external.length + work s [] at hslen
  change budget (c.stmt.expand []) = 3*c.external.length + budget (s.expand []) at hbudget
  unfold CellInput.allowance
  rw [hgen,hslen,hbudget]
  change 2*(3*((CompactFrame.pack w (serialized 8 c.stmt)).length*w)+generatedWork s+111*c.external.length) ≤ n^25 at ht
  unfold generatedWork at ht
  omega

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketBitWidth

/-! # Transport cost at the genuine bit width of the global packet fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open RationalHitting.StackLanguage
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0212 (scalar_records_le)

/-- Each raw numeric field costs at most four bits per binary digit plus four framing
bits. The packet is delimited once before the external Boolean assignment. -/
theorem input_length_of_width (D : Directory) (p : ℕ) (ext : List Bool) {W L : ℕ}
    (hw : (words D p).length ≤ W) (width : ∀ x ∈ words D p, x.size ≤ L) :
    (input D p ext).length ≤ W*(4*L+4) + 1 + ext.length := by
  have hb : (bits D p).length ≤ W*(2*L+2) :=
    (scalar_records_le _ width).trans (Nat.mul_le_mul_right _ hw)
  rw [input, List.length_append, codeWord_length]
  calc
    _ ≤ 2*(W*(2*L+2)) + 1 + ext.length := by omega
    _ = _ := by ring

/-- The one-copy syntax weights determine the word count independently of the numerical
values of global gadget IDs and raw pointers. Only their actual binary width is charged. -/
theorem input_length_from_static (D : Directory) (p : ℕ) (ext : List Bool) {A M L : ℕ}
    (hs : D.StaticBounds A M) (hb : storedMass D ≤ A*(M+1)^2)
    (width : ∀ x ∈ words D p, x.size ≤ L) :
    (input D p ext).length ≤ (8*A+4)*(M+1)^2*(4*L+4) + 1 + ext.length :=
  input_length_of_width D p ext (words_length_from_static D p hs hb) width

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryMerge

/-! # Quantitative assembly of the site descriptions in a cell packet

The sorted site order fixes the order of the box tables. Public box references are
cell-local ordinals in this merged order. Reported count words are supplied once for
the whole cell. Static factor costs use the table selected by each actual reference.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

variable {ι : Type*}

/-- Combine the ordered site table fragments and wiring fragments into the input of one
cell. The public rows contain the final ordinals of their private box tables. -/
def Directory.mergeSites (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) : Directory :=
  ⟨sites.flatMap tables,sites.flatMap rows,reports⟩

namespace Directory

/-- Nodes in the public wiring fragments before adding the final terminator. -/
def recordNodes (rs : List Record) := rs.length + (rs.map Record.guardMassBound).sum

/-- Nodes in the one-copy factor sweeps before adding their final terminator. -/
def blockNodes (bs : List BoxBlock) :=
  (bs.map fun b => 4+b.factors.length+(b.factors.map fun f => 10000*f.staticMass).sum).sum

/-- Private table mass includes every stored box, even a table with no references. -/
def tableNodes (bs : List (List Factor)) :=
  bs.length + (bs.map fun fs => (fs.map Factor.staticMass).sum).sum

/-- Resolve the site rows against the actual final table ordering. -/
def resolvedRows (tables : List (List Factor)) (rs : List Record) : List BoxBlock :=
  (⟨tables,rs,[]⟩ : Directory).blocks

/-- Exact public row order of all references to the merged box table. -/
theorem mergeSites_blocks (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).blocks =
      sites.flatMap (fun i => resolvedRows (sites.flatMap tables) (rows i)) := List.filterMap_flatMap

private theorem sum_flat {α β : Type*} (is : List α) (a : α → List β) (f : β → ℕ) :
    ((is.flatMap a).map f).sum = (is.map fun i => ((a i).map f).sum).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [ih]

private theorem nodes_flat {α β : Type*} (is : List α) (a : α → List β) (f : β → ℕ) :
    (is.flatMap a).length+((is.flatMap a).map f).sum =
      (is.map fun i => (a i).length+((a i).map f).sum).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

/-- Public syntax sums the actual row charges of the retained and new sites. -/
theorem mergeSites_recordMass (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).recordMass =
      (sites.map fun i => recordNodes (rows i)).sum+1 := by
  unfold mergeSites recordMass recordNodes
  rw [nodes_flat]

/-- Static sweep charge for the cell, with each referenced one-copy table resolved in place. -/
theorem mergeSites_boxMass (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).boxMass =
      (sites.map fun i => blockNodes (resolvedRows (sites.flatMap tables) (rows i))).sum+1 := by
  rw [boxMass,sweepMass,mergeSites_blocks,sum_flat]
  rfl

/-- Total expanded number of visited factors in all actually referenced boxes. -/
theorem mergeSites_visitCount (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).visitCount =
      (sites.map fun i => ((resolvedRows (sites.flatMap tables) (rows i)).map
        fun b => b.copies*b.factors.length).sum).sum := by
  rw [visitCount,mergeSites_blocks,sum_flat]

/-- Original private input storage is additive across the site fragments. -/
theorem mergeSites_storedMass (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    Packet.storedMass (mergeSites sites tables rows reports) =
      (sites.map fun i => tableNodes (tables i)).sum := nodes_flat sites tables _

/-- Sufficient per-site sums for the static description bound. Gadget reports remain one
cell-wide list and introduce no multiplicity depending on the number of sites. -/
theorem mergeSites_static (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) {A M : ℕ}
    (hr : (sites.map fun i => recordNodes (rows i)).sum+1 ≤ A*(M+1)^2)
    (hb : (sites.map fun i => blockNodes (resolvedRows (sites.flatMap tables) (rows i))).sum+1 ≤ A*(M+1))
    (hd : (reports.map List.length).sum ≤ A*(M+1)^2) (hc : reports.length ≤ A*(M+1)) :
    (mergeSites sites tables rows reports).StaticBounds A M := by
  refine ⟨?_,?_,hd,hc⟩
  · rw [mergeSites_recordMass]; exact hr
  · rw [mergeSites_boxMass]; exact hb

/-- Every original scalar field belongs to one of the specified site slices or to a
single cell-wide report word. This includes the length prefixes of the three lists. -/
theorem mergeSites_raw (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) {U p : ℕ} (hp : p ≤ U)
    (ht : (sites.map fun i => (tables i).length).sum ≤ U)
    (hr : (sites.map fun i => (rows i).length).sum ≤ U) (hc : reports.length ≤ U)
    (hboxes : ∀ i ∈ sites, ∀ fs ∈ tables i, fs.length ≤ U ∧ ∀ f ∈ fs, Packet.FactorFields f U)
    (hrows : ∀ i ∈ sites, ∀ r ∈ rows i, Packet.RecordFields r U)
    (hreports : ∀ bs ∈ reports, bs.length ≤ U ∧ ∀ a ∈ bs, a ≤ U) :
    Packet.RawFields (mergeSites sites tables rows reports) p U := by
  refine ⟨hp,⟨?_,?_,hc⟩,?_,?_,hreports⟩
  · exact (List.length_flatMap ..).le.trans ht
  · exact (List.length_flatMap ..).le.trans hr
  · intro fs hfs
    obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hfs
    exact hboxes _ hi _ hb
  · intro r hrr
    obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hrr
    exact hrows _ hi _ hb

/-- Generator fields can use the smaller local numeric limit even when the original
packet contains global identifiers with larger magnitude. Only the chosen box table
and its local addressing fields enter each generated block. -/
theorem mergeSites_compact (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) {U p : ℕ} (hp : p ≤ U)
    (hv : (sites.map fun i => ((resolvedRows (sites.flatMap tables) (rows i)).map
      fun b => b.copies*b.factors.length).sum).sum ≤ U)
    (hw : ∀ i ∈ sites, ∀ r ∈ rows i, r.GuardBound U)
    (hb : ∀ i ∈ sites, ∀ b ∈ resolvedRows (sites.flatMap tables) (rows i),
      b.HeaderBound U ∧ ∀ f ∈ b.factors, f.FieldBound U)
    (hr : ∀ bs ∈ reports, bs.length ≤ U ∧ ∀ v ∈ bs, v ≤ U) :
    (mergeSites sites tables rows reports).CompactFields p U := by
  refine ⟨hp,(mergeSites_visitCount ..).le.trans hv,?_,?_,hr⟩
  · intro r hrs
    obtain ⟨i,hi,hri⟩ := List.mem_flatMap.mp hrs
    exact hw _ hi _ hri
  · intro b hbs
    rw [mergeSites_blocks] at hbs
    obtain ⟨i,hi,hbi⟩ := List.mem_flatMap.mp hbs
    exact hb _ hi _ hbi

end Directory

/-- A local field bound suffices for the generator even when its factors use
much larger global gadget IDs. -/
theorem Directory.compact_of_local {D : Directory} {p V : ℕ} (hp : p ≤ V) (hv : D.visitCount ≤ V)
    (hrows : ∀ r ∈ D.records, Packet.RecordFields r V)
    (hboxes : ∀ fs ∈ D.boxes, fs.length ≤ V ∧ ∀ f ∈ fs, f.FieldBound V)
    (hrep : ∀ bs ∈ D.reportedCounts, bs.length ≤ V ∧ ∀ x ∈ bs, x ≤ V) :
    D.CompactFields p V := by
  refine ⟨hp,hv,fun r hr => (hrows r hr).1,?_,hrep⟩
  intro b hb
  obtain ⟨r,hr,e⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => cases e
  | box id base copies stride =>
    change some ⟨base,copies,stride,D.boxes.getD id []⟩ = some b at e
    cases e
    obtain ⟨_,_,hbase,hc,hs⟩ := hrows (.box id base copies stride) hr
    by_cases hi : id < D.boxes.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hb := hboxes _ (List.getElem_mem hi)
      exact ⟨⟨hbase,hs,hc,hb.1⟩,hb.2⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
      exact ⟨⟨hbase,hs,hc,Nat.zero_le _⟩,by simp⟩

/-- Reading a directory whose source fields are bounded also bounds every generated
header. Missing box identifiers resolve to the empty list by the original directory
semantics. The expanded visit count is charged separately. -/
theorem Packet.RawFields.compact {D : Directory} {p U : ℕ} (h : Packet.RawFields D p U)
    (visits : D.visitCount ≤ U) : D.CompactFields p U :=
  D.compact_of_local h.privateWires visits h.records
    (fun fs hfs => ⟨(h.boxes fs hfs).1, fun f hf => ((h.boxes fs hfs).2 f hf).1⟩) h.reports

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPacketFields

/-! # Raw field and stored factor bounds for the seed-site packets

The full private row-ID table is charged even for a term of multiplicity zero.
All words of the public packet, including length prefixes and arithmetic
intermediates, have a uniform bound obtained from the fixed arithmetic tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket Word Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Full static mass of the stored one-copy gadget matrix. -/
theorem paid_staticMass (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).staticMass =
      (PaidBox.arity e a v + 1)*(2^(PaidBox.arity e a v) + 1) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Factor.staticMass,PaidBox.arity]

/-- The stored private directory mass at a paid site includes its one-copy
matrix once, for all multiplicities. -/
theorem paid_storedMass (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ) :
    Packet.storedMass (PaidBox.siteDirectory e position a v copies) =
      1 + (PaidBox.arity e a v + 1)*(2^(PaidBox.arity e a v) + 1) := by
  simp [PaidBox.siteDirectory,Packet.storedMass,paid_staticMass]

/-- Bounds all relative wire numbers, dimension prefixes, and actual gadget IDs
in the private one-copy table for this site. -/
theorem paid_factorFields (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (U : ℕ) (hw : PaidBox.arity e a v ≤ U) (hr : 2^(PaidBox.arity e a v) ≤ U)
    (hid : ∀ t, position t ≤ U) : Packet.FactorFields (PaidBox.tableFactor e position a v) U := by
  simp only [Packet.FactorFields,Factor.FieldBound,Factor.TableBound,PaidBox.tableFactor,
    CellBox.factor,CellBox.rows,List.length_ofFn,List.forall_mem_ofFn_iff]
  exact ⟨⟨⟨hw,hr⟩,fun i => i.isLt.le.trans hw⟩,fun _ => hid _⟩

/-- Bounds on all serialized natural words imply the raw field conditions of a
sparse record, including histogram entries and all four box operands. -/
theorem recordFields_of_words (r : Record) (U : ℕ)
    (h : ∀ x ∈ Packet.record r, x ≤ U) : Packet.RecordFields r U := by
  cases r <;>
    simp [Packet.RecordFields,Record.GuardBound,CellSparse.Profile.PortBound,Packet.record,
      Packet.port,Packet.fieldList,Packet.vector,Packet.route] at h ⊢ <;> try tauto
  obtain ⟨_,hc,hb,hs,hl,hw,hh,h⟩ := h
  refine ⟨⟨hc,hw,hh,h _ (Or.inr (Or.inl rfl)),⟨hb,hs,hl⟩,fun r hr => ?_⟩,
    fun k hk => h _ (Or.inl hk)⟩
  repeat' apply And.intro
  all_goals apply h; exact Or.inr (Or.inr ⟨r,hr,by tauto⟩)

/-- Static upper coefficient for any nonnegative value computed by a word expression. -/
def coefficient {I : Type*} : WidthExpr I → ℕ
  | .field _ => 1
  | .const k => k
  | .binary _ a b => coefficient a + coefficient b

private theorem op_le (op : Op) (a b : ℕ) : op.apply a b ≤ a+b := by
  cases op <;> simp only [Op.apply] <;> omega

/-- Every intermediate arithmetic value is at most the sum of the scaled leaf bounds. -/
theorem eval_le {I : Type*} (f : WidthExpr I) (x : I → ℕ) {M : ℕ} (hx : ∀ i, x i ≤ M) :
    f.eval x ≤ coefficient f * (M+1) := by
  induction f with
  | field i => exact (hx i).trans (by simp [coefficient])
  | const k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | binary op a b ha hb =>
    rw [coefficient,Nat.add_mul]
    exact (op_le _ _ _).trans (Nat.add_le_add ha hb)

/-- The same static coefficient guarantees that every subexpression fits its installed word. -/
theorem fits_of_coefficient {I : Type*} (f : WidthExpr I) (x : I → ℕ) (w M : ℕ)
    (hx : ∀ i, x i ≤ M) (h : coefficient f * (M+1) < 2^w) : f.Fits w x := by
  induction f with
  | field i => exact ((eval_le (.field i) x hx).trans_lt h)
  | const k => exact ((eval_le (.const k) x hx).trans_lt h)
  | binary op a b ha hb =>
    have hsize := h
    rw [coefficient,Nat.add_mul] at hsize
    exact ⟨ha (by omega),hb (by omega),(eval_le (.binary op a b) x hx).trans_lt h⟩

private theorem entry_le_sum {α : Type*} (f : α → ℕ) (l : List α) (a : α) (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · exact (ih ha).trans (Nat.le_add_left _ _)

/-- Uniform coefficient for all arithmetic subexpressions of a frozen physical site tape. -/
noncomputable def wordCoefficient (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  ((tape (format e first v).2).map coefficient).sum

/-- Every serialized public record at the site satisfies the concrete raw-field bound,
including values affected by offsets, merged IDs and the physical bundle addresses. -/
theorem emitted_recordFields (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) (M : ℕ) (hx : ∀ i, x i ≤ M) (r : Record)
    (hr : r ∈ (format e first v).2.map (RecordCode.read x)) :
    Packet.RecordFields r (wordCoefficient e first v * (M+1)) := by
  apply recordFields_of_words
  intro k hk
  let rows := (format e first v).2
  have hm : k ∈ Packet.fieldList Packet.record (rows.map (RecordCode.read x)) :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hk⟩)
  rw [← tape_eval] at hm
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
  exact (eval_le f x hx).trans (Nat.mul_le_mul_right _ (entry_le_sum coefficient (tape rows) f hf))

/-- The frozen frame can be used at this word width simultaneously on every output. -/
theorem emitted_fits (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) (w M : ℕ) (hx : ∀ i, x i ≤ M)
    (h : wordCoefficient e first v * (M+1) < 2^w) :
    ∀ f ∈ tape (format e first v).2, f.Fits w x := by
  intro f hf
  apply fits_of_coefficient f x w M hx
  exact (Nat.mul_le_mul_right _ (entry_le_sum coefficient _ f hf)).trans_lt h

/-- The contribution of a seed site to the full private metadata matrix mass. -/
noncomputable def stored : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨a,v⟩) => 1 + (PaidBox.arity e a v+1)*(2^(PaidBox.arity e a v)+1)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Sum of private matrix masses in any tile of the actual sewn output, charged
once per physical site and uniformly over all multiplicities. -/
theorem stored_tile_le (prior payload : (output e p bin perm positive first q).layout.Site → ℕ)
    (test : (output e p bin perm positive first q).layout.Site → Prop) :
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0)
      (fun z : Σ _ : A, TemplateSite e => stored e z.2)) test ≤
      (∑ v, stored e v) * localRecords (output e p bin perm positive first q).layout
        false prior payload test :=
  static_tile_le e p bin perm positive first q (stored e) false prior payload test

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end
