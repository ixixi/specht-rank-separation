module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0106
public import OAI.Computability.BorderVNP.PlaneProof.S0112
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0110
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0092
public import OAI.Computability.BorderVNP.PlaneProof.S0114
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0108

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryLoop

/-! # Running the compact directory loop on the shared team memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- The memory words emitted by a positive candidate; empty candidates emit none. -/
def output (w : ℕ) (r : Row) : List (Word w) :=
  if r.width = 0 then [] else r.words.map (word w)

/-- Each populated record occupies seven words; a skipped record occupies zero. -/
theorem output_length (w : ℕ) (r : Row) : (output w r).length = if r.width = 0 then 0 else 7 := by
  by_cases h : r.width = 0 <;> simp [output,h,Row.words]

private theorem prepared_congr {d : Layout} {p l : ℕ} {s t : Reg → ℕ} (h : Prepared d p l s)
    (ht : ∀ i : Reg, i.val ≤ 18 → t i = s i) : Prepared d p l t := by
  rcases h with ⟨hc,hs,hb,hd⟩
  constructor <;> simp (config := { decide := true }) [ht,hc,hs,hb,hd]

private theorem result_words (s : Bank w) :
    [32,33,34,35,36,37,38].map s = (result (readings s)).words.map (word w) := by
  simp [result,Row.words,readings,word]

/-- Execute a single candidate, skipping it if its width vanishes. The candidate counter
advances in both cases, but the output address advances only on a populated row. -/
theorem rowStep_runs {d : Layout} {p l : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : ℕ) (prepared : Prepared d p l (readings s))
    (ptr : (s 20).val = a) (room : a+7 < 2^w) (next : (s 19).val+1 < 2^w)
    (safe : candidate.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let row := d.row (placement (readings m) p) (placement (readings m) l) (s 19).val
    ∃ es t, Runs pub macros rowStep s m es t (putWords m a (output w row)) ∧
      traceCost es ≤ candidate.slots+18 ∧ Prepared d p l (readings t) ∧
      (t 19).val = (s 19).val+1 ∧ (t 20).val = a+(output w row).length ∧ t 21 = s 21 := by
  let row := d.row (placement (readings m) p) (placement (readings m) l) (s 19).val
  obtain ⟨es,u,hcalc,hcost,hu⟩ := candidate.runReadOnly pub macros m s safe
  have hlow (i : Reg) (hi : i.val < 22) : u i = s i := by
    apply Fin.ext
    exact (congrFun hu i).trans (candidate.evalNat_protected _ _ _ (by decide : candidate.protects 22 = true) i hi)
  have hres : result (readings u) = row :=
    (congrArg result hu).trans (candidate_eval _ _ _ prepared)
  have hzero : (u 0).val = 0 := (congrArg Fin.val (hlow 0 (by decide))).trans prepared.constants.1
  have hone : u 1 = 1 := by
    have h : (u 1).val = 1 := (congrArg Fin.val (hlow 1 (by decide))).trans prepared.constants.2.1
    apply Fin.ext
    simpa only [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w)] using h
  have hptr : u 20 = word w a := Fin.ext (by rw [hlow _ (by decide),ptr,word_val w a (by omega)])
  have hw : (u 38).val = row.width := congrArg Row.width hres
  let branch : Code := .ifLt 0 38 (pushWords [32,33,34,35,36,37,38]) .nop
  have emit : ∃ fs v, Runs pub macros branch u m fs v (putWords m a (output w row)) ∧
      traceCost fs ≤ 16 ∧ (∀ i : Reg, i ≠ 20 → v i = u i) ∧
      (v 20).val = a+(output w row).length := by
    by_cases hz : row.width = 0
    · have guard : ¬ u 0 < u 38 := by change ¬ (u 0).val < (u 38).val; omega
      have r := Runs.ifLt (pub := pub) (macros := macros) (s := u) (m := m) (x := 0) (y := 38) (a := pushWords [32,33,34,35,36,37,38]) (b := .nop)
        (by simpa only [guard,ite_false] using (Runs.localStep (pub := pub) (macros := macros)
          (c := .nop) (s := u) m rfl rfl))
      refine ⟨[tick w,tick w],u,?_,by change 2 ≤ 16; decide, fun _ _ => rfl,?_⟩
      · simpa [branch,output,hz,putWords] using r
      · simpa [output,hz] using (congrArg Fin.val (hlow 20 (by decide))).trans ptr
    · have guard : u 0 < u 38 := by change (u 0).val < (u 38).val; omega
      obtain ⟨fs,run,ct⟩ := pushWords_runs pub macros [32,33,34,35,36,37,38] u m a hptr hone room (by decide)
      have words : [32,33,34,35,36,37,38].map u = output w row := by
        rw [result_words,hres,output,ite_eq_right hz]
      rw [words] at run
      refine ⟨_,_,Runs.ifLt (by simpa only [guard,ite_true] using run),?_,
        fun i hi => Function.update_of_ne hi ..,?_⟩
      · change 1+traceCost fs ≤ 16
        simp only [List.length_cons,List.length_nil] at ct
        omega
      · rw [Function.update_self,output_length,ite_eq_right hz]
        exact word_val w (a+7) room
  obtain ⟨fs,v,r,hc,hkeep,hv⟩ := emit
  let m' := putWords m a (output w row)
  let t := Function.update v 19 (v 19 + v 1)
  have advance : Runs pub macros (.binary .add 19 19 1) v m' [tick w] t m' := Runs.localStep _ rfl rfl
  have keep (i : Reg) (hi : i.val ≤ 18) : t i = s i := by
    have h19 : i ≠ 19 := by intro e; subst i; omega
    have h20 : i ≠ 20 := by intro e; subst i; omega
    exact (Function.update_of_ne h19 ..).trans ((hkeep i h20).trans (hlow i (by omega)))
  refine ⟨_,t,.seq hcalc (.seq r advance),?_,prepared_congr prepared (fun i hi => congrArg Fin.val (keep i hi)),?_,?_,?_⟩
  · rw [show traceCost (es ++ (fs ++ [tick w])) = traceCost es + (traceCost fs + 1) by
      simp only [traceCost,VPVNP.RAMBuckets.cost_append]; rfl]
    omega
  · rw [show t 19 = v 19+v 1 from Function.update_self .., hkeep 19 (by decide), hkeep 1 (by decide),
      hlow 19 (by decide), hone, Fin.val_add]
    simp only [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2^w),Nat.mod_eq_of_lt next]
  · simpa [t] using hv
  · change Function.update v 19 (v 19+v 1) 21 = s 21
    rw [Function.update_of_ne (by decide : (21:Reg) ≠ 19),hkeep 21 (by decide),hlow 21 (by decide)]

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryFit

/-! # Public word-fit tests for the compact delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- For one candidate it suffices to fit its half-open field and block endpoints.
The explicit index bound also covers a zero-width block during setup. -/
structure EndpointsFit (w start len block step : ℕ) : Prop where
  /-- Positive width is the Euclidean divisor. -/
  positive : 0 < block
  /-- Absolute block number. -/
  index : start/block+step < 2^w
  /-- End of the source field. -/
  fieldEnd : start+len < 2^w
  /-- End of the addressed uniform block. -/
  blockEnd : (start/block+step)*block+block < 2^w

private theorem intersection_safe_iff {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    intersection.safeReadOnly w pub mem s ↔ EndpointsFit w (s 22) (s 23) (s 24) (s 25) := by
  have iff : ∀ a b c e, EndpointsFit w a b c e ↔ 0 < c ∧ a/c+e < 2^w ∧
      a+b < 2^w ∧ (a/c+e)*c+c < 2^w := fun a b c e =>
    ⟨fun h => ⟨h.positive,h.index,h.fieldEnd,h.blockEnd⟩,fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩
  by_cases left : s 22 < (s 22/s 24+s 25)*s 24 <;>
    by_cases right : (s 22/s 24+s 25)*s 24+s 24 < s 22+s 23 <;>
    simp (config := { decide := true }) [intersection, Code.block, Code.evalNat, Code.safeReadOnly,
      addressOpFits,addressOp,left,right,iff] <;> omega

/-- The private case uses the end of the actual two-word descriptor and both output
offsets. These numerical inequalities only refer to the original public layout. -/
def LayoutFitsPrivate (d : Layout) (w base : ℕ) (dest : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  let j := i/2
  let start := j*d.description
  let block := d.literal/2
  let step := i%2
  let beginAt := max start ((start/block+step)*block)
  EndpointsFit w start d.description block step ∧
    base+j*2+1 < 2^w ∧ d.literal + beginAt < 2^w ∧ (dest j).2+beginAt < 2^w

/-- The live case uses its team/site entry in the two-word public placement array.
The stored offset and both intersection endpoints are checked before writing a row. -/
def LayoutFitsLive (d : Layout) (w base : ℕ) (dest : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  let j := i - 2*d.entries
  let k := d.literal/d.block+2
  let u := j/k
  let a := u/d.fields
  let team := a/d.processors
  let start := a%d.processors*d.stride + u%d.fields*(d.literal+(d.teams-1)*d.link)
  let site := start/d.block+j%k
  let entry := team*d.sites+site
  let beginAt := max start (site*d.block)
  EndpointsFit w start d.literal d.block (j%k) ∧
    base+entry*2+1 < 2^w ∧ (dest entry).2+(beginAt-site*d.block) < 2^w

private theorem componentFits {x y base cap : ℕ} (h : base+(x+y)*2+1 < cap) : x < cap := by omega

/-- A finite list of ordinary coordinate inequalities certifies each candidate's
actual fixed-word computation, including all subtractions and Euclidean divisors. -/
theorem candidate_safe {w : ℕ} {d : Layout} {p l : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) (h : Prepared d p l s) (hp : 0 < d.processors) (hf : 0 < d.fields)
    (hrow : if s 19 < 2*d.entries then LayoutFitsPrivate d w p (placement mem p) (s 19)
      else LayoutFitsLive d w l (placement mem l) (s 19)) :
    candidate.safeReadOnly w pub mem s := by
  rcases h with ⟨⟨h0,h1,h2⟩,⟨h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨h11,h12⟩,⟨h13,h14,h15,h16,h17,h18⟩⟩
  by_cases priv : s 19 < 2*d.entries
  · simp only [priv,ite_true,LayoutFitsPrivate,placement] at hrow
    obtain ⟨he,ha,ho,hd⟩ := hrow
    have room := he
    rcases he with ⟨hb,hi,hs,hl⟩
    simp (config := { decide := true }) [candidate,privateCandidate,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOpFits,addressOp,priv,h13,h15,h4,h5,h9,h1,h2,h11,hp,intersect_eval,getPlacement,
      intersection_safe_iff,room]
    omega
  · simp only [priv,ite_false,LayoutFitsLive,placement] at hrow
    obtain ⟨he,ha,hd⟩ := hrow
    have hx := componentFits ha
    have room := he
    rcases he with ⟨hb,hi,hs,hl⟩
    simp (config := { decide := true }) [candidate,liveCandidate,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOpFits,addressOp,priv,h13,h14,h8,h10,h4,h16,h17,h5,h7,h1,h2,h12,hp,hf,intersect_eval,
      getPlacement,intersection_safe_iff,room]
    repeat' apply And.intro
    all_goals omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryFrame

/-! # Frame setup and output-count publication for the public delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val)

private theorem readFrame_fit {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,addressOpFits]
  omega

/-- It suffices to fit the frame, the total candidate count and the full processor
stride. This ensures all intermediate loop-counter products fit as well. -/
theorem setup_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let d := frameLayout pub mem
    0 < d.teams → 0 < d.processors → 0 < d.block →
    pub 0 + 70 < 2^w → d.candidates < 2^w → d.stride < 2^w →
    setup.safeReadOnly w pub mem s := by
  intro d ht hr hg hframe hc hs
  have hf : 0 < d.fields := Nat.zero_lt_succ _
  let count := d.teams*d.processors*d.fields
  let pieces := d.literal/d.block+2
  have hcount : 0 < count := by dsimp [count]; positivity
  have hpieces : 0 < pieces := Nat.zero_lt_succ _
  have one := Nat.le_mul_of_pos_right count hpieces
  have two := Nat.le_mul_of_pos_left pieces hcount
  have three := Nat.le_mul_of_pos_right (d.teams*d.processors) hf
  have four := Nat.le_mul_of_pos_left d.fields (Nat.mul_pos ht hr)
  have five := Nat.le_mul_of_pos_left d.literal hf
  dsimp only [count,pieces,d,frameLayout,Layout.candidates,Layout.stride] at *
  simp (config := { decide := true }) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrameFixed,
    readFrame_fit,addressOpFits,addressOp]
  repeat' apply And.intro
  all_goals first | omega | (intro hw; subst w; simp at hframe)

/-- Publish the final count into the real frame word 9. The preceding loop advanced its
cursor by exactly seven words for each populated row. -/
theorem finish_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base rows : ℕ) (hstart : (s 21).val = base)
    (hend : (s 20).val = base+7*rows) (hframe : (pub 0).val+9 < 2^w) :
    ∃ es t, Runs pub macros finish s m es t
      (Function.update m ((pub 0).val+9) (word w rows)) ∧ traceCost es ≤ 7 := by
  have safe : finishCalc.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [finishCalc,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOp,addressOpFits,readings,hstart,hend]
    omega
  obtain ⟨es,t,run,ct,values⟩ := finishCalc.runReadOnly pub macros m s safe
  have addr : (t 62).val = (pub 0).val+9 := by
    simpa (config := { decide := true }) [finishCalc,Code.block,Code.evalNat,readings,addressOp] using congrFun values 62
  have value : (t 40).val = rows := by
    simpa (config := { decide := true }) [finishCalc,Code.block,Code.evalNat,readings,addressOp,
      hstart,hend] using congrFun values 40
  have wordValue : t 40 = word w rows := Fin.ext (value.trans (word_val w rows (value ▸ (t 40).isLt)).symm)
  have store := Runs.store pub macros 62 40 t m
  rw [addr,wordValue] at store
  refine ⟨_,_,run.seq store,?_⟩
  rw [show traceCost (es++_) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
  change traceCost es ≤ 6 at ct
  omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNestedCost

/-! # Uniform cost of the actual nested epoch DAG, including both boundary frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

variable {k b T : ℕ} {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1)))

/-- The same outer tree consumes genuine subdivisions, all inner count fields,
and the returned rounded site bank at each successive epoch. -/
noncomputable def nestedSteps : Steps (k^b) T O (fun t => Slot k (G t) b) :=
  fun t ht => wrappedEpoch (pre t ht) (inner t ht) (post t ht)

/-- The fixed inner depth and fixed fan-in multiply the per-node cap by this
constant; the surrounding subdivision and rounding are each charged once. -/
def epochFactor (k b : ℕ) : ℕ := 2 + (k^b)*(1+b) + 2*(k^b)+4

theorem nestedSteps_size (hk : 0<k) (M : ℕ) (hM : 1≤M) (t : ℕ) (ht : t<T)
    (start : (pre t ht).size ≤ M) (finish : (post t ht).size ≤ M)
    (nodes : ∀ j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) :
    (nestedSteps inner pre post t ht).size + (2*(k^b)+4) ≤ epochFactor k b*M := by
  have htree := (flatEpoch_size (inner t ht) M nodes).trans (historyTreeCost_le hk 1 M b)
  have hinner : (flatEpoch (inner t ht)).size ≤ (k^b)*((1+b)*M) :=
    htree.trans (Nat.mul_le_mul_left _ (by rw [Nat.add_mul,one_mul]; omega))
  have overhead : 2*(k^b)+4 ≤ (2*(k^b)+4)*M := Nat.le_mul_of_pos_right _ hM
  change (wrappedEpoch (pre t ht) (inner t ht) (post t ht)).size + _ ≤ _
  rw [wrappedEpoch_size]
  calc
    _ ≤ M + (k^b)*((1+b)*M) + M + (2*(k^b)+4)*M :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add start hinner) finish) overhead
    _ = _ := by unfold epochFactor; ring

/-- The outer node's true guess type is the disjoint union of its inner guesses,
with no rank, motion ordinal, padding or duplicate witnesses added by nesting. -/
theorem nestedSlots_size (k b M : ℕ) (hk : 0<k) (G : ℕ → Type) [∀ j, Fintype (G j)]
    («fields» : ∀ j<b, Fintype.card (G j) ≤ M) : Fintype.card (Slot k G b) ≤ epochFactor k b*M := by
  have h := (slot_card_le k G b M «fields»).trans (historyTreeCost_le hk 0 M b)
  refine h.trans ?_
  unfold epochFactor
  ring_nf
  omega

private theorem repeated_size {σ U : Type} [Fintype σ] [Fintype U] (k : ℕ) (f : Frame σ U) (n : ℕ) :
    everyLeaf (fun g : Frame σ U => g.size ≤ f.size) n (repeatLeaf k f n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact fun _ => ih

set_option maxHeartbeats 1200000 in
/-- Both kinds of public work on the actual epoch circuit fit the strict 0.92
exponent. The bound is uniform over the physical circuits for every absolute
level and over the number of processors in the specified range. -/
theorem eventually_nested_history_92 {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ < α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1≤growth) (hgrowth : τ*Real.logb 2 growth ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r*(n:ℝ)^(9/10:ℝ)) * (growth^T*width n α) * (logWidth r n:ℝ)^D
      ∀ (M : ℕ), (M:ℝ)≤cap →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        f.size+1 ≤ M → (∀ t (ht : t<T), (pre t ht).size ≤ M ∧ (post t ht).size ≤ M) →
        (∀ t (ht : t<T) j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) →
        (∀ t<T, ∀ j<b, Fintype.card (G t j) ≤ M) →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  have hteam : τ*Real.logb 2 ((k^b)^1 : ℕ) ≤ α := by simpa using hteams
  have hβ : 2*α+9/10+1/100+τ/2000 < (183:ℝ)/200 := by linarith
  obtain ⟨ω,hω,hwork⟩ := eventually_historyTreeCost_below 1 D hα hτ hτ' (pow_pos hk b) hteam hg hgrowth _ hβ
  refine ⟨ω,hω,fun A hA => ?_⟩
  let factor := epochFactor k b
  filter_upwards [hwork (factor*A) (by positivity),
    eventually_rpow_gap (show (183:ℝ)/200 < 92/100 by norm_num) (Q+1)] with n hb gap
  intro r hr hr' T cap M hM σ _ O W G _ _ _ f inner pre post hf hio hn hw
  have bound := hb r hr hr'
  dsimp only at bound
  simp only [Nat.one_mul] at bound
  have hcap : ((factor*M:ℕ):ℝ) ≤ (factor*A)*(r*(n:ℝ)^(9/10:ℝ))*(growth^T*width n α)*(logWidth r n:ℝ)^D := by
    push_cast
    calc
      _ ≤ factor*cap := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
      _ = _ := by dsimp [cap]; ring
  have hfac : 0<factor := by dsimp [factor,epochFactor]; omega
  have hleaf : ((f.size+1:ℕ):ℝ) ≤ (factor*M:ℕ) := by exact_mod_cast hf.trans (Nat.le_mul_of_pos_left M hfac)
  let steps := nestedSteps inner pre post
  let fs := repeatLeaf (k^b) f T
  have hg := compile_size steps T le_rfl fs f.size (factor*M) (repeated_size _ _ _)
    (fun t ht => nestedSteps_size inner pre post hk M (by omega) t ht (hio t ht).1 (hio t ht).2 (hn t ht))
  have hs := slot_card_le (k^b) (fun t => Slot k (G t) b) T (factor*M)
    (fun t ht => nestedSlots_size k b M hk (G t) (hw t ht))
  have gate : ((compile steps T le_rfl fs).size : ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hg : ((compile steps T le_rfl fs).size : ℝ) ≤ historyTreeCost (k^b) (f.size+1) (factor*M) T).trans_lt
      (bound (f.size+1) (factor*M) (hleaf.trans hcap) hcap)
  have slots : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hs : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) ≤
        historyTreeCost (k^b) 0 (factor*M) T).trans_lt
      (bound 0 (factor*M) (by simpa using (Nat.cast_nonneg (factor*M)).trans hcap) hcap)
  push_cast
  calc
    _ < (Q:ℝ)*(r*(n:ℝ)^(183/200:ℝ)) + r*(n:ℝ)^(183/200:ℝ) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left gate.le (Nat.cast_nonneg _)) slots
    _ = r*((Q+1)*(n:ℝ)^(183/200:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg _)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteCellDirectory

/-! # Physical sparse entries for a finite-field bit network

Both ends of each internal lane read one and the same bank address. The local
row number follows the little-endian convention of the private cell checker.
Every scalar, including zero, is stored as an ordinary finite-field position.
A degree-three site with unit lanes therefore needs at most eight positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- A bit of an original internal cable or one external port. -/
abbrev Wire := (Σ e : N.Edge, Fin (N.width e)) ⊕ (Σ p : P, Fin (bits p))

/-- Number the private cable bits first, followed by the externally supplied
terminal bits. The field table reader and the sparse macro use this same order. -/
noncomputable def wireNumber : Wire N ≃ Fin (Fintype.card (Wire N)) :=
  ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv).trans
    (finCongr (Fintype.card_sum ..).symm)

/-- Private bit positions form the initial interval of the assignment bank. -/
theorem number_internal (e : Σ k : N.Edge, Fin (N.width k)) :
    (wireNumber N (.inl e)).val = (Fintype.equivFin _ e).val := rfl

/-- Supplied port values immediately follow all private cable bits. -/
theorem number_external (p : Σ k : P, Fin (bits k)) :
    (wireNumber N (.inr p)).val = Fintype.card (Σ k : N.Edge, Fin (N.width k)) +
      (Fintype.equivFin _ p).val := rfl

/-- Original lanes incident to a site, in the domain of its local table. -/
abbrev Lane (s : N.Site) :=
  (Σ e : {e : N.Edge // N.src e = s ∨ N.dst e = s}, Fin (N.width e.val)) ⊕
  (Σ p : {p : P // N.attach p = s}, Fin (bits p.val))

/-- The endpoint and external port restrictions name a bit without copying it. -/
def wire (s : N.Site) : Lane N s → Wire N
  | .inl ⟨e,j⟩ => .inl ⟨e.val,j⟩
  | .inr ⟨p,j⟩ => .inr ⟨p.val,j⟩

/-- Fixed scalar-independent addresses of the one-copy lane names. -/
noncomputable def addresses (s : N.Site) : List ℕ :=
  List.ofFn fun i : Fin (Fintype.card (Lane N s)) => (wireNumber N (wire N s ((Fintype.equivFin (Lane N s)).symm i))).val

/-- One row of the literal site table, with all incidence and port bits decoded. -/
noncomputable def row {F : Type*} (table : N.Tables F) (s : N.Site) (k : ℕ) : F :=
  table s (fun e j => k.testBit (Fintype.equivFin (Lane N s) (.inl ⟨e,j⟩)).val)
    (fun p j => k.testBit (Fintype.equivFin (Lane N s) (.inr ⟨p,j⟩)).val)

variable {F : Type*} [Fintype F]

/-- Literal field-code positions, ordered by the private checker's row numbering. -/
noncomputable def rowIds (table : N.Tables F) (s : N.Site) : List ℕ :=
  List.ofFn fun i : Fin (2^Fintype.card (Lane N s)) => (Fintype.equivFin F (row N table s i.val)).val

/-- One stored sparse factor for an actual input site. -/
noncomputable def factor (table : N.Tables F) (s : N.Site) : Factor := .gadget (addresses N s) (rowIds N table s)

/-- The private store bound for a site having at most three incident bits. -/
theorem literal_size (table : N.Tables F) (s : N.Site) (h : Fintype.card (Lane N s) ≤ 3) :
    (addresses N s).length ≤ 3 ∧ (rowIds N table s).length ≤ 8 :=
  ⟨by simpa [addresses] using h, by simpa [rowIds] using Nat.pow_le_pow_right (by decide : 0 < 2) h⟩

/-- One physical bank carries all selected cable bits and supplied external port bits.
Unused addresses can be used by the verifier for independent auxiliary fields. -/
noncomputable def bank (a : N.Assignment) (x : Ports bits) (tail : ℕ → Bool) (j : ℕ) : Bool :=
  if h : j < Fintype.card (Wire N) then
    match (wireNumber N).symm ⟨j,h⟩ with
    | .inl ⟨e,i⟩ => a e i
    | .inr ⟨p,i⟩ => x p i
  else tail j

omit [Fintype F] in
/-- The two ends of a cable and the attached external ports all read their
original values at the address selected by the row encoding. -/
theorem row_read (a : N.Assignment) (x : Ports bits) (tail : ℕ → Bool) (table : N.Tables F) (s : N.Site) :
    row N table s (word (bank N a x tail) (addresses N s)) = N.read table a x s := by
  have digit (u : Lane N s) :
      (word (bank N a x tail) (addresses N s)).testBit (Fintype.equivFin (Lane N s) u).val =
      bank N a x tail (wireNumber N (wire N s u)).val := by
    have hu := (Fintype.equivFin (Lane N s) u).isLt
    rw [word_digit _ _ _ (by simpa only [addresses,List.length_ofFn] using hu)]
    simp [addresses]
  have atWire (u : Wire N) : bank N a x tail (wireNumber N u).val =
      u.elim (fun e => a e.1 e.2) (fun p => x p.1 p.2) := by
    rw [bank,dite_eq_left (wireNumber N u).isLt,Fin.eta,Equiv.symm_apply_apply]
    cases u <;> rfl
  unfold row Network.read
  simp only [digit,atWire,wire,Sum.elim_inl,Sum.elim_inr]

/-- The actual sparse checker returns precisely the original field table position.
This remains a successful observation when the associated scalar equals zero. -/
theorem observe_factor (table : N.Tables F) (s : N.Site) (a : N.Assignment) (x : Ports bits) (tail : ℕ → Bool) (copy : ℕ) :
    (factor N table s).observe (bank N a x tail) 0 copy = some (false, some (Fintype.equivFin F (N.read table a x s)).val) := by
  let j := word (bank N a x tail) (addresses N s)
  have hj : j < 2^Fintype.card (Lane N s) := by simpa only [j,addresses,List.length_ofFn] using word_bound (bank N a x tail) (addresses N s)
  simp only [factor,Factor.observe,Nat.zero_add]
  rw [show (fun z : ℕ => z) = id from rfl,List.map_id]
  have hr : (rowIds N table s)[j]? = some (Fintype.equivFin F (row N table s j)).val := by
    rw [List.getElem?_eq_getElem (by simpa only [rowIds,List.length_ofFn] using hj)]
    simp only [rowIds,List.getElem_ofFn]
  rw [hr]
  simp [j,row_read]

end FieldDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteScalarMacro

/-! # Native field output from binary multiplicity reports

A single symbol tape scans little-endian exponents for the fixed list of field
elements. Each exponent digit is preceded by a one bit and each exponent ends
with a zero bit. The finite control squares its current base and accumulates
the product. Thus a single deterministic team private call can return the
field value even outside its prime subfield.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldScalar

open TeamPrivateTape TeamPrivateValue
open scoped BigOperators

/-- Control label for dispatching a fixed field position or scanning its exponent. -/
inductive State (k : ℕ) where
  | visit (remaining : Fin (k+1)) (acc : Fin k)
  | tag (idx base acc : Fin k)
  | bit (idx base acc : Fin k)
  deriving DecidableEq, Fintype

variable (F : Type*) [Field F] [Fintype F]
/-- An ordinal in the fixed enumeration of the coefficient field. -/
abbrev Index (F : Type*) [Fintype F] := Fin (Fintype.card F)
private noncomputable abbrev index (v : F) : Index F := Fintype.equivFin F v
private noncomputable abbrev val (i : Index F) : F := (Fintype.equivFin F).symm i

private def step (next : State (Fintype.card F)) (sym : Fin 1 → Option Bool) (right : Bool) :
    TapeChoice (State (Fintype.card F)) (Option Bool) 1 :=
  .one ⟨next,sym,fun _ => if right then some true else none⟩

/-- The finite native symbol table, with no private guesses. -/
noncomputable def table : TapeTable (State (Fintype.card F)) (Option Bool) 1
  | .visit j a, sym => if h : j.val = 0 then .halt true false else
      let i : Index F := ⟨j.val-1,by have := j.isLt; omega⟩
      step F (.tag i i a) sym false
  | .tag i b a, sym => match sym 0 with
    | none => .halt false false
    | some false => step F (.visit i.castSucc a) sym true
    | some true => step F (.bit i b a) sym true
  | .bit i b a, sym => match sym 0 with
    | none => .halt false false
    | some use => step F (.tag i (index F ((val F b)^2))
        (if use then index F (val F a * val F b) else a)) sym true

/-- Only a successful end of the field-position loop returns its accumulated scalar. -/
noncomputable def output : FieldSelect.Return (State (Fintype.card F)) (Option Bool) F 1
  | .visit _ a, _, _ => val F a
  | _, _, _ => 0

/-- The common fixed team private routine, with one input tape and three symbol tracks. -/
noncomputable def routine : TeamSite.Macro (State (Fintype.card F)) (Option Bool) 1 (Fintype.card (Option Bool)) :=
  ⟨Alphabet.ofFintype none,some,0,table F,.visit (Fin.last _) (index F 1)⟩

/-- Delimit all the digits of a single exponent; the resulting bits can be
concatenated and padded to whole addressed RAM words. -/
def encode : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: encode bs

/-- Exactly two payload bits per digit and one end marker. -/
theorem encode_length (bs : List Bool) : (encode bs).length = 2*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encode,ih]; omega

/-- Tape contents at the current input head. All already-scanned cells stay behind it. -/
private def view (left : List (Option Bool)) (xs : List Bool) : Fin 1 → SymbolTape (Option Bool) :=
  fun _ => ⟨left,(xs.map some).head?.getD none,(xs.map some).tail⟩

omit [Field F] in
private theorem stay_view (q : State (Fintype.card F)) (left : List (Option Bool)) (xs : List Bool) :
    (⟨q,fun i => (view left xs i).head,fun _ => none⟩ : TapeCommand _ _ _).apply none (view left xs) =
      view left xs := rfl

private theorem read_value (i : Index F) (bs extra : List Bool) (left : List (Option Bool))
    (a b : F) (fuel : ℕ) (choices : List Bool) :
    FieldSelect.nativeReturn (table F) none (output F) (2*bs.length+1+fuel) (.tag i (index F b) (index F a))
      (view left (encode bs ++ extra)) choices =
    FieldSelect.nativeReturn (table F) none (output F) fuel (.visit i.castSucc (index F (a*b^FieldPowers.digits bs)))
      (view ((encode bs).reverse.map some ++ left) extra) choices := by
  induction bs generalizing a b left with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+fuel = fuel+1 by simp; omega]
    simp only [encode,List.cons_append,List.nil_append,FieldSelect.nativeReturn,table,view,step,List.map_cons,
      List.head?_cons,Option.getD_some,ite_true,FieldPowers.digits,pow_zero,mul_one,List.reverse_cons,
      List.reverse_nil,List.map_nil,List.nil_append]
    rfl
  | cons use bs ih =>
    rw [show 2*(use::bs).length+1+fuel = (2*bs.length+1+fuel)+1+1 by simp; omega]
    simp only [encode,List.cons_append,FieldSelect.nativeReturn,table,step,view,List.map_cons,List.head?_cons,
      Option.getD_some,ite_true,Equiv.symm_apply_apply]
    change FieldSelect.nativeReturn (table F) none (output F) (2*bs.length+1+fuel) (.tag i (index F (b^2)) (if use then index F (a*b) else index F a))
      (view (some use::some true::left) (encode bs++extra)) choices = _
    have power : (if use then a*b else a)*(b^2)^FieldPowers.digits bs = a*b^FieldPowers.digits (use::bs) := by
      cases use <;> simp [FieldPowers.digits,pow_add,pow_mul,mul_assoc]
    have lab : (if use then index F (a*b) else index F a) = index F (if use then a*b else a) := by cases use <;> rfl
    rw [lab,ih,power]
    simp only [List.reverse_cons,List.map_append,List.append_assoc]
    rfl

/-- Data and exact native time for a finite prefix of the field-position loop,
enumerated from the highest numbered position down. -/
def packet (counts : Index F → List Bool) : (j : ℕ) → j ≤ Fintype.card F → List Bool
  | 0, _ => []
  | j+1, h => encode (counts ⟨j,by omega⟩) ++ packet counts j (by omega)

private theorem visit_value (counts : Index F → List Bool) (j : ℕ) (hj : j ≤ Fintype.card F)
    (left : List (Option Bool)) (pad : List Bool) (a : F) (slack : ℕ) (choices : List Bool) :
    FieldSelect.nativeReturn (table F) none (output F) ((packet F counts j hj).length+j+1+slack)
      (.visit ⟨j,by omega⟩ (index F a)) (view left (packet F counts j hj ++ pad)) choices =
      if choices.isEmpty then some (a * ∏ i : Fin j, val F (i.castLE hj)^FieldPowers.digits (counts (i.castLE hj))) else none := by
  induction j generalizing a left with
  | zero =>
    simp only [packet,List.length_nil,zero_add,List.nil_append]
    rw [show 1+slack=slack+1 by omega]
    simp [FieldSelect.nativeReturn,table,output,index,val]
  | succ j ih =>
    let i : Index F := ⟨j,by omega⟩
    let prev : j ≤ Fintype.card F := by omega
    let bs := counts i
    let rest := packet F counts j prev
    let fuel := rest.length+j+1+slack
    change FieldSelect.nativeReturn (table F) none (output F) ((encode bs ++ rest).length+(j+1)+1+slack)
      (.visit i.succ (index F a)) (view left ((encode bs ++ rest)++pad)) choices = _
    rw [show (encode bs++rest).length+(j+1)+1+slack = (2*bs.length+1+fuel)+1 by rw [List.length_append,encode_length]; dsimp [fuel]; omega]
    simp only [FieldSelect.nativeReturn,table,Fin.val_succ,Nat.succ_ne_zero,dite_false,Nat.add_sub_cancel,
      step,Bool.false_eq_true,ite_false,stay_view,List.append_assoc,Fin.eta]
    rw [show i = index F (val F i) from ((Fintype.equivFin F).apply_symm_apply i).symm] at ⊢
    rw [read_value]
    simp only [index,val,Equiv.apply_symm_apply]
    change FieldSelect.nativeReturn (table F) none (output F) ((packet F counts j prev).length+j+1+slack)
      (.visit ⟨j,by omega⟩ (index F (a*val F i^FieldPowers.digits bs))) (view _ (packet F counts j prev++pad)) choices = _
    rw [ih,Fin.prod_univ_castSucc]
    by_cases hh : choices.isEmpty
    · simp only [hh,ite_true,Option.some.injEq]
      let z := ∏ k : Fin j, val F (k.castLE prev)^FieldPowers.digits (counts (k.castLE prev))
      change a * val F i ^ FieldPowers.digits bs * z = a * (z * val F i ^ FieldPowers.digits bs)
      rw [mul_assoc,mul_comm (val F i^FieldPowers.digits bs) z]
    · simp [hh]

/-- On its literal, whole-word-padded private input the field routine has one
choice string and returns the true product, in time linear in the payload. -/
theorem native_value (counts : Index F → List Bool) (pad : List Bool) (slack : ℕ) (choices : List Bool) :
    let raw := packet F counts (Fintype.card F) le_rfl
    FieldSelect.nativeReturn (routine F).table (routine F).alphabet.blank (output F)
      (raw.length+Fintype.card F+1+slack) (routine F).start (input none some 0 (raw++pad)) choices =
      if choices.isEmpty then some (∏ i, val F i ^ FieldPowers.digits (counts i)) else none := by
  intro raw
  have he : input none some (0 : Fin 1) (raw++pad) = view [] (raw++pad) := by
    funext i
    have hi : i=0 := Subsingleton.elim ..
    simp [input,view,hi]
  rw [he]
  have h := visit_value F counts (Fintype.card F) le_rfl [] pad 1 slack choices
  have idx : (⟨Fintype.card F,by omega⟩ : Fin (Fintype.card F+1)) = Fin.last _ := Fin.ext rfl
  rw [idx] at h
  simpa only [routine,Alphabet.ofFintype,raw,one_mul,Fin.castLE_refl] using h

/-- Number of class dispatch steps still possible. Each non-dispatch step
consumes one input bit or stops immediately at the blank. -/
def remaining {k : ℕ} : State k → ℕ
  | .visit j _ => j.val
  | .tag i _ _ | .bit i _ _ => i.val

private theorem bounded_view (fuel : ℕ) (q : State (Fintype.card F))
    (left : List (Option Bool)) (xs : List Bool) (budget : xs.length + remaining q < fuel) :
    TapeStops (table F) none fuel q (view left xs) := by
  induction fuel generalizing q left xs with
  | zero => omega
  | succ fuel ih =>
    cases q with
    | visit j a =>
      by_cases h : j.val = 0
      · simp [TapeStops,table,h]
      · simp only [TapeStops,table,h,dite_false,step,Bool.false_eq_true,ite_false,stay_view]
        apply ih
        simp only [remaining] at budget ⊢
        omega
    | tag i b a =>
      cases xs with
      | nil => simp [TapeStops,table,view]
      | cons x xs =>
        cases x <;> simp only [TapeStops,table,view,List.map_cons,List.head?_cons,Option.getD_some,
          step,ite_true] <;> apply ih _ (some _::left) xs <;> simp only [List.length_cons,remaining,Fin.val_castSucc] at budget ⊢ <;> omega
    | bit i b a =>
      cases xs with
      | nil => simp [TapeStops,table,view]
      | cons x xs =>
        simp only [TapeStops,table,view,List.map_cons,List.head?_cons,Option.getD_some,step,ite_true]
        apply ih _ (some x::left) xs
        simp only [List.length_cons,remaining] at budget ⊢
        omega

/-- Every raw input burst, including a malformed exponent record, halts within
one transition per input bit plus a fixed number of class dispatches. -/
theorem bounded {w : ℕ} (vs : List (VPVNP.BurstRAM.Word w)) (fuel : ℕ)
    (fits : (TeamPrivateCall.inputBits vs).length + Fintype.card F < fuel) :
    (routine F).bounded fuel vs := by
  let xs := TeamPrivateCall.inputBits vs
  have he : input none some (0 : Fin 1) xs = view [] xs := by
    funext i
    have hi : i=0 := Subsingleton.elim ..
    simp [input,view,hi]
  change TapeStops (table F) none fuel (.visit (Fin.last _) (index F 1)) (input none some 0 xs)
  rw [he]
  exact bounded_view F fuel _ [] xs fits

omit [Field F] in
/-- If every reported scalar count has the same bit width, the entire encoded
argument length is linear in that width at fixed field, even with zero scalars. -/
theorem packet_length (counts : Index F → List Bool) (w : ℕ) (h : ∀ i, (counts i).length = w) :
    ∀ j (hj : j ≤ Fintype.card F), (packet F counts j hj).length = j*(2*w+1) := by
  intro j
  induction j with
  | zero => intro _; simp [packet]
  | succ j ih => intro hj; rw [packet,List.length_append,encode_length,h,ih]; ring

end FieldScalar

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCubeHostWeight

/-! # Scalar weight of a genuine assigned field packet plan

At each original site the table is read with the true private wire word and
the oriented public endpoint. Unused slots pin both independent ends to zero.
The remaining factors are the assigned scalar entries of the selected cubes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing Cube Cube.Physical Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0115 (scalarEval)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [CommRing F] (L : FieldPacketPlan N F)

/-- The scalar host table on the private wires and two independently opened
ends of each packet, with its actual slot padding tests. -/
noncomputable def scalarHost (T : N.Tables F) (x : Ports bits) (inside : ∀ c, N.InsideAssignment L.cell c)
    (single : SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth) → Bool)
    (ends : Packet L.dimension L.alphabet L.blocks → Ends L.dimension → Fin (L.copies*L.bitWidth) → Bool) : F :=
  if ∀ z ∉ Set.range L.slot, readEnd single ends false z = false ∧ readEnd single ends true z = false then
    ∏ c, ∏ v : {v : N.Site // L.cell v = c}, T v.val
      (fun i => siteWord N L.cell v.val i inside (fun dir j => readEnd single ends dir (L.slot j)))
      (fun p => x p.val)
  else 0

/-- The per-path weight computed by the actual plan factors into its scalar
host and exactly the individual entries of the selected cube tables. -/
theorem weight_eq_cubeTermWeight (T : N.Tables F) (x : Ports bits) (a : L.Path) :
    L.weight T x a = cubeTermWeight L.table (L.scalarHost T x a.1) a.2 := by
  simp only [weight, pathTag, globalEntry, scalarEval, cubeTermWeight, map_mul, map_prod,
    assignmentEntry, Network.read, packetTables, interpret_gadget, id_eq, eval_C]
  congr 1
  unfold host scalarHost
  split <;> simp only [cellTag, scalarTags, map_prod, interpret_gadget, id_eq, eval_C, map_zero]

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterRawFrame

/-! # Write confinement for arbitrary routed machine words

The byte ISA copies the raw source word, whatever its value. Every position
advances the destination by exactly one word, and no store can modify an
address outside the consecutive destination rectangle. This fact applies to
returning malformed declarations before decoding their crossing payload.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ}

private theorem raw_step (d : Digit) (r : Bank w) (m : Memory w) (base : ℕ)
    (one : r 59 = 1) (address : r 38 = word w base) (room : base < 2^w) :
    let e := d.step r m
    e.bank 38 = word w (base+1) ∧ (∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = r j) ∧
      (∀ x, x ≠ base → e.mem x = m x) ∧ (d.mode ≠ .selector → e.bank 36 = r 36) := by
  have inc : word w base+1 = word w (base+1) := (word_add w base 1).symm
  cases d with
  | privateBit bit =>
    cases bit <;> simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,writeLocal,
      Code.block,effect,BinaryOp.eval,Function.update,one,address,inc,-word_add,word_val _ _ room] <;>
      constructor <;> first | (intro j h36 h37 h38 h60; simp_all) | (intro x hx eqn; exact (hx eqn).elim)
  | selector | crossing | unused =>
    simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,BinaryOp.eval,Function.update,one,address,inc,-word_add,word_val _ _ room]
    first | (constructor <;> first | (intro j h36 h37 h38 h60; simp_all) | (intro x hx eqn; exact (hx eqn).elim))
            | (intro j h36 h37 h38 h60; simp_all)

/-- Exact destination and memory confinement of any realized native digit sequence.
Only selector digits can move the selector cursor. No premise constrains the
crossing cursor, the copied words, or the values of private choices. -/
theorem result_frame (ds : List Digit) (r : Bank w) (m : Memory w) (base : ℕ)
    (one : r 59 = 1) (address : r 38 = word w base) (room : base+ds.length ≤ 2^w) :
    let e := result ds r m
    e.bank 38 = word w (base+ds.length) ∧
      (∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = r j) ∧
      (∀ x, x < base ∨ base+ds.length ≤ x → e.mem x = m x) ∧
      (Mode.selector ∉ ds.map Digit.mode → e.bank 36 = r 36) := by
  induction ds generalizing base r m with
  | nil => exact ⟨address,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  | cons d ds ih =>
    simp only [List.length_cons] at room ⊢
    obtain ⟨ptr,keep,away,sel⟩ := raw_step d r m base one address (by omega)
    obtain ⟨ptr',keep',away',sel'⟩ := ih (d.step r m).bank (d.step r m).mem (base+1)
      ((keep 59 (by decide)).trans one) ptr (by omega)
    refine ⟨by simpa only [result,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1] using ptr',
      fun j hj => (keep' j hj).trans (keep j hj),fun j hj => (away' j (by omega)).trans (away j (by omega)),?_⟩
    intro no
    simp only [List.map_cons,List.mem_cons,not_or] at no
    exact (sel' no.2).trans (sel (Ne.symm no.1))

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryWrappedProjection

/-! # Passing an all-word projection through a full prepared and returned epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork

variable {k b : ℕ} {V W G : ℕ → Type} [∀ j,Fintype (V j)] [∀ j,Fintype (W j)] [∀ j,Fintype (G j)]
variable {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}
variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

/-- The physical input preparation and final placement may use all child arrays.
When their geometric fields commute on arbitrary valuations and the true inner
kernels do as well, the whole epoch projects on every word and every flag. -/
theorem StepsProject.wrappedEpoch (project : StepsProject pick aug plain) (before : Y → X) (after : U → Z)
    (a : Frame X (Fin (k^b) × W 0)) (v : Frame Y (Fin (k^b) × V 0))
    (endA : Frame (X ⊕ W b) Z) (endV : Frame (Y ⊕ V b) U)
    (prep : ∀ x i j, a.eval x (i,pick 0 j) = v.eval (x ∘ before) (i,j))
    (post : ∀ x y j,endA.eval (Sum.elim x y) (after j) = endV.eval (Sum.elim (x ∘ before) (y ∘ pick b)) j)
    (xg : X ⊕ Slot k G b → Bool) (result : Result U) :
    (PackedHistoryCircuit.wrappedEpoch a aug endA).eval xg (Sum.map after id result) =
      (PackedHistoryCircuit.wrappedEpoch v plain endV).eval (xg ∘ Sum.map before id) result := by
  let x := xg ∘ Sum.inl
  let g := xg ∘ Sum.inr
  have left : xg = Sum.elim x g := by funext z; cases z <;> rfl
  have right : xg ∘ Sum.map before id = Sum.elim (x ∘ before) g := by funext z; cases z <;> rfl
  have mid : Sum.elim (a.eval x) g ∘ Sum.map (Prod.map id (pick 0)) id = Sum.elim (v.eval (x ∘ before)) g := by
    funext z; cases z with
    | inl z => exact prep x z.1 z.2
    | inr z => rfl
  have inside (r : Result (V b)) := (project.flatEpoch (Sum.elim (a.eval x) g) r).trans
    (congrArg (fun y => (PackedHistoryCircuit.flatEpoch plain).eval y r) mid)
  rw [right,left]
  cases result with
  | inr z =>
    cases z
    exact (wrappedEpoch_flag a aug endA x g).trans ((inside (.inr ())).trans (wrappedEpoch_flag v plain endV _ g).symm)
  | inl z =>
    let wa := fun j => (PackedHistoryCircuit.flatEpoch aug).eval (Sum.elim (a.eval x) g) (.inl j)
    let wv := fun j => (PackedHistoryCircuit.flatEpoch plain).eval (Sum.elim (v.eval (x ∘ before)) g) (.inl j)
    have root : wa ∘ pick b = wv := funext fun j => inside (.inl j)
    have terminal := post x wa z
    rw [root] at terminal
    exact (congrFun (wrappedEpoch_state a aug endA x g) (after z)).trans
      (terminal.trans (congrFun (wrappedEpoch_state v plain endV _ g) z).symm)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCellTraceNative

/-! # Individual field returns of the cell's private stack-to-tape compiler

Each continuing stack instruction takes two native steps. The middle step
never branches. Hence each particular consumed binary tape, including an empty
tape and a successful scalar zero, has exactly its original stack return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open VPVNP.RAMTape TeamPrivateTape CellMacro.StackTape
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0088 (stay seek write pop head stay_eq push_eq pop_eq head_eq)

variable {K Q : Type} {m : ℕ} [DecidableEq K] {F : Type*}

/-- Lift a stack terminal output to the native finite-state machine. Successful
terminal instructions occur only in a ready state. -/
def terminalOutput (weight : Q → F) : FieldSelect.Return (Control Q m) (Option Bool) F m
  | .ready q, _, _ => weight q
  | .idle q, _, _ | .write _ _ q, _, _ => weight q

/-- At twice the stack clock, each individual consumed choice tape gives exactly
the indicated field output in the installed multitape instruction table. -/
theorem nativeReturn_iff (e : K ≃ Fin m) (C : StackCode K Q) (neg : Q → Bool) (weight : Q → F)
    (fuel : ℕ) (q : Q) (t : Fin m → SymbolTape (Option Bool)) (bs : List Bool) (z : F) :
    FieldSelect.nativeReturn (table e C neg) none (terminalOutput weight) (2*fuel) (.ready q) t bs = some z ↔
      (bs,z) ∈ FieldReplay.leaves C weight fuel q (values e t) := by
  classical
  have idle (q : Control Q m) (t : Fin m → SymbolTape (Option Bool)) :
      (⟨q,fun i => (t i).head,fun _ => none⟩ : TapeCommand _ _ m).apply none t = t := stay_eq t q
  induction fuel generalizing q t bs with
  | zero => simp [FieldSelect.nativeReturn,FieldReplay.leaves]
  | succ fuel ih =>
    rw [Nat.mul_succ]
    cases h : C q with
    | halt ok =>
      cases ok <;> cases bs <;> simp [FieldSelect.nativeReturn,FieldReplay.leaves,table,h,terminalOutput,eq_comm]
    | goto r =>
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves,stay]
      exact ih r t bs
    | choose l r =>
      rw [FieldReplay.mem_choose_iff C weight fuel q _ l r h]
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,table,h]
      | cons b bs =>
        cases b
        · simpa [FieldSelect.nativeReturn,table,h,stay,idle] using ih l t bs
        · simpa [FieldSelect.nativeReturn,table,h,stay,idle] using ih r t bs
    | pop k f =>
      let u := (pop f (e k) (head t)).apply none t
      have hp := ih (f (head t (e k))) u bs
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves]
      rw [← pop_eq e k f t,head_eq]
      exact hp
    | push k b r =>
      let u := (seek r (e k) b (head t)).apply none t
      have hp := ih r ((write r (e k) b (head u)).apply none u) bs
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves]
      rw [← push_eq e k b r t]
      exact hp

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyScatterGuards

/-! # Necessary word-range checks on a returning scatter instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem tail_run {a b : Code} {s m es t mt gs y my}
    (hd : a.deterministic = true) (pre : Runs pub mac a s m gs y my)
    (run : Runs pub mac (.seq a b) s m es t mt) :
    ∃ fs, Runs pub mac b y my fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | seq first second =>
    obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic hd first
    exact ⟨_, second⟩

private theorem requireLt {a : Code} {x y : Reg} {s m es t mt}
    (run : Runs pub mac (.ifLt x y a .reject) s m es t mt) :
    s x < s y ∧ ∃ fs, Runs pub mac a s m fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | ifLt child =>
    by_cases h : s x < s y
    · exact ⟨h, _, by simpa only [ite_eq_left h] using child⟩
    · rw [ite_eq_right h] at child
      cases child with | atom ha _ _ => cases ha

private theorem requireLe {a : Code} {x y : Reg} {s m es t mt}
    (run : Runs pub mac (.ifLt x y .reject a) s m es t mt) :
    s y ≤ s x ∧ ∃ fs, Runs pub mac a s m fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | ifLt child =>
    by_cases h : s x < s y
    · rw [ite_eq_left h] at child
      cases child with | atom ha _ _ => cases ha
    · exact ⟨le_of_not_gt h, _, by simpa only [ite_eq_right h] using child⟩

private theorem no_wrap (x y : Word w) (h : x ≤ x+y) : x.val + y.val < 2^w := by
  change x.val ≤ (x+y).val at h
  rw [Fin.val_add_eq_ite] at h
  have := y.isLt
  split at h <;> omega

/-- On an arbitrary returning body trace, the coordinate is in range, the increment
word is before the end of the record stream, and neither the tally address nor the
new tally wraps. These properties follow from the four emitted comparisons. -/
theorem body_guards {s t : Bank w} {m mt : Memory w} {es}
    (run : Runs pub mac body s m es t mt) :
    let coord := m (s 50).val
    let inc := m (s 50+s 63).val
    let old := m (s 48 + coord).val
    s 50+s 63 < s 51 ∧ coord < s 49 ∧ (s 48).val + coord.val < 2^w ∧ old.val + inc.val < 2^w := by
  let u := effect false s m (readNext 52)
  let v := effect false u.bank u.mem (readNext 53)
  let y := effect false v.bank v.mem (.binary .add 54 48 52)
  obtain ⟨_,r₁⟩ := tail_run (by decide) (effect_runs pub mac false s m (readNext 52) (by decide)) run
  obtain ⟨h₁,_,r₂⟩ := requireLt r₁
  obtain ⟨_,r₃⟩ := tail_run (by decide) (effect_runs pub mac false u.bank u.mem (readNext 53) (by decide)) r₂
  obtain ⟨h₂,_,r₄⟩ := requireLt r₃
  obtain ⟨_,r₅⟩ := tail_run (by decide) (effect_runs pub mac false v.bank v.mem (.binary .add 54 48 52) (by decide)) r₄
  obtain ⟨h₃,_,r₆⟩ := requireLe r₅
  obtain ⟨_,r₇⟩ := tail_run (by decide) (effect_runs pub mac false y.bank y.mem sumStep (by decide)) r₆
  obtain ⟨h₄,_,_⟩ := requireLe r₇
  simp [u,v,y,readNext,sumStep,effect,BinaryOp.eval,Function.update] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,no_wrap _ _ h₃,no_wrap _ _ h₄⟩

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI

end
