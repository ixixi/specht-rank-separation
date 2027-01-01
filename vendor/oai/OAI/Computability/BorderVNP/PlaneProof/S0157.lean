module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0147
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.BorderVNP.PlaneProof.S0148
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0146
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0012
public import OAI.Computability.BorderVNP.PlaneProof.S0026

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFixedCube

/-! # A prime-field cube selected before any possible small border circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cube Cube.Physical VPVNP MvPolynomial

/-- The one fixed cube used in every length of the stretch argument. Its table
positions, packet widths, selection cost and budget for every product alphabet
are all chosen over the original prime field. -/
structure FixedCube (K : Type*) [Field K] where
  /-- Logarithm of the fixed cube dimension. -/
  power : ℕ
  /-- Predecessor of the cube dimension, used to index its antipodal pairs. -/
  pred : ℕ
  dimension : pred+1 = 2^power
  /-- Selector fraction allowed in the physical cut budget. -/
  tolerance : ℝ
  positive : 0 < tolerance
  scale : 100*(2*((2 : ℝ)^power)^(-1/2 : ℝ)+tolerance) < 1/10^6
  /-- Number of target bits per wire in one copy. -/
  b : ℕ
  /-- Number of selected profiles per block. -/
  h : ℕ
  /-- Multiplicity of the ordinary tensor sum. -/
  copies : ℕ
  /-- Width assigned to one selected oriented edge. -/
  width : ℕ
  block_pos : 0 < h*b
  copies_pos : 1 ≤ copies
  /-- Scalar at each local matrix position of the fixed cube. -/
  table : TableEntry pred b h copies width → K
  valid : ValidTables table
  cost : ∀ d blocks : ℕ, 0 < d → ∀ select : Packet pred d blocks → Selector pred copies h,
    (cutWidth b width select (chosen b width select) : ℝ) +
      ∑ _p : Packet pred d blocks, (MotifWidths.selectorBits copies (Fintype.card (Edge (pred+1))) h : ℝ) ≤
      padded pred d blocks (h*b) * (2/Real.sqrt (pred+1) + (pred+1)/d + tolerance)

/-- The cube can be selected at any prescribed minimum width. -/
theorem exists_fixedCube (K : Type*) [Field K] (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b := by
  obtain ⟨power,η,hη,hscale⟩ := TeamScales.exists_cube_dimension
  let pred := 2^power-1
  have hd : pred+1 = 2^power := Nat.sub_add_cancel Nat.one_le_two_pow
  obtain ⟨b,h,copies,width,hmin,hpos,hcopies,table,valid,cost⟩ :=
    exists_physical_tables K pred minimum η hη
  exact ⟨⟨power,pred,hd,η,hη,hscale,b,h,copies,width,hpos,hcopies,table,valid,cost⟩,hmin⟩

/-- Scalar extension to the field containing the fixed shortening preserves the
same tuple of actual cube matrices. -/
theorem FixedCube.extend_valid {K F : Type*} [Field K] [Field F] (cube : FixedCube K) (f : K →+* F) :
    ValidTables (f ∘ cube.table) := by
  apply cube.valid.specialize
  intro z hz
  have h := congrArg f hz
  rw [map_zero] at h
  have hf : f.comp (Int.castRingHom K) = Int.castRingHom F := Subsingleton.elim _ _
  simpa only [map_eval₂Hom, hf, Function.comp_def] using h

/-- In the finite branch field both the fixed shortening and every actual cube
entry have the jointly specialized values, independently of the later layout. -/
theorem FixedCube.chart_valid {K F : Type*} [Field K] [Field F] (cube : FixedCube K) (f : K →+* F)
    {D m q k s : ℕ} {G : Crossing.PaidIdentity F D m}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G (f ∘ cube.table) q k s ord} (chart : AdvisedBranch R) :
    ValidTables (fun i => algebraMap R.E₀ chart.E (R.entry (Sum.inr i))) :=
  chart.cube_tables (cube.extend_valid f)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyUnpack

/-! # Bit serialization of the global tally words

The Fourier query circuit consumes one word per Boolean input. A fixed loop takes
the quotient and remainder of the output offset by the bit width, reads the named
counter, then shifts and masks it. The least significant bit occupies offset zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyUnpack

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Select the source word and digit corresponding to the current output offset. -/
def selectBit : Code := .block [.binary .div 54 52 49, .binary .mod 55 52 49,
  .binary .add 54 48 54, .load 56 54, .binary .add 57 50 52]

/-- Read the selected bit using one shift and one mask, then write it. -/
def storeBit : Code := .block [.binary .shiftRight 56 56 55, .binary .bitAnd 56 56 63,
  .store 57 56, .binary .add 52 52 63]

/-- One iteration has a fixed instruction count. -/
def body : Code := .seq selectBit storeBit

/-- Flatten the coordinate-major, little-endian bit array. Registers 48,49,50,51,52
hold the source base, bit width, destination base, total bit count, and current offset. -/
def unpack : Code := .whileLt 52 51 body

variable {w : ℕ}

/-- The chosen word, its bit width, and both physical memory intervals. -/
structure Frame where
  /-- Word address of the first input tally. -/
  src : ℕ
  /-- Bit width to be supplied per coordinate. -/
  width : ℕ
  /-- Word address of the first Boolean output bit. -/
  dst : ℕ
  /-- Number of coordinates times the bit width. -/
  total : ℕ

/-- Registers fixed throughout the loop. -/
def Frame.loaded (f : Frame) (s : Bank w) : Prop :=
  (s 48).val = f.src ∧ (s 49).val = f.width ∧ (s 50).val = f.dst ∧
    (s 51).val = f.total ∧ (s 63).val = 1

/-- In-bounds disjoint layout, including the final sentinel. -/
def Frame.fits (f : Frame) (w : ℕ) : Prop :=
  0 < f.width ∧ f.width ≤ w ∧ f.src+f.total/f.width+1 < 2^w ∧ f.dst+f.total < 2^w ∧
    (f.src+f.total/f.width+1 ≤ f.dst ∨ f.dst+f.total ≤ f.src)

/-- Bit at a flattened coordinate of the output array, expressed in the original memory. -/
def Frame.digit (f : Frame) (m : Memory w) (i : ℕ) : Bool :=
  (m (f.src+i/f.width)).val.testBit (i%f.width)

private theorem storedBit_value (a b one : Word w) (hb : b.val < w) (ho : one.val = 1) :
    BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval a b) one =
      word w ((a.val.testBit b.val).toNat) := by
  have hd : (a.val >>> b.val) < 2^w :=
    (by rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self ..).trans_lt a.isLt)
  rw [Nat.shiftRight_eq_div_pow] at hd
  simp only [BinaryOp.eval, hb, ite_true, Fin.val_ofNat, ho, Nat.and_one_is_mod,
    Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hd]
  by_cases h : a.val / 2^b.val % 2 = 1
  · simp [h,word]
  · have he : a.val / 2^b.val % 2 = 0 := by omega
    simp [he,word]

private theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (f : Frame) (hl : f.loaded s) (hf : f.fits w) {i : ℕ} (hi : i < f.total) (hs : (s 52).val = i) :
    ∃ es t, Runs pub mac body s m es t
        (Function.update m (f.dst+i) (word w (f.digit m i).toNat)) ∧ traceCost es ≤ 9 ∧
      f.loaded t ∧ (t 52).val = i+1 := by
  obtain ⟨s48,s49,s50,s51,s63⟩ := hl
  obtain ⟨hw,hw',hsrc,hdst,_⟩ := hf
  have hdiv : i/f.width ≤ f.total/f.width := Nat.div_le_div_right hi.le
  have hsrc' : f.src+i/f.width < 2^w := by omega
  have hdst' : f.dst+i < 2^w := by omega
  have his : i+1 < 2^w := by omega
  have ha : selectBit.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [selectBit,Code.block,Code.safeReadOnly,Code.evalNat,readings,addressOpFits,addressOp,
      Function.update,s48,s49,s50,hs,hw,hsrc',hdst']
  obtain ⟨es,t,hr,hc,ht⟩ := Code.runReadOnly selectBit pub mac m s ha
  have H : (t 55).val = i%f.width ∧ t 56 = m (f.src+i/f.width) ∧ (t 57).val = f.dst+i ∧
      f.loaded t ∧ (t 52).val = i := by
    have hh : readings t 55 = i%f.width ∧ readings t 56 = (m (f.src+i/f.width)).val ∧
        readings t 57 = f.dst+i ∧ readings t 48 = f.src ∧ readings t 49 = f.width ∧
        readings t 50 = f.dst ∧ readings t 51 = f.total ∧ readings t 63 = 1 ∧ readings t 52 = i := by
      rw [ht]
      simp [selectBit,Code.block,Code.evalNat,readings,addressOp,Function.update,s48,s49,s50,s51,s63,hs]
    exact ⟨hh.1, Fin.ext hh.2.1, hh.2.2.1, ⟨hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1⟩,hh.2.2.2.2.2.2.2.2⟩
  obtain ⟨t55,t56,t57,tFrame,t52⟩ := H
  obtain ⟨t48,t49,t50,t51,t63⟩ := tFrame
  have he : BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval (t 56) (t 55)) (t 63) =
      word w (f.digit m i).toNat := by
    rw [storedBit_value _ _ _ (by rw [t55]; exact (Nat.mod_lt _ hw).trans_le hw') t63, t56,t55]
    rfl
  let e := effect false t m storeBit
  have run := effect_runs pub mac false t m storeBit (by decide)
  have info : e.mem = Function.update m (f.dst+i) (word w (f.digit m i).toNat) ∧
      f.loaded e.bank ∧ (e.bank 52).val = i+1 ∧ TraceOK e.trace [] 4 := by
    have hadd : (t 52+t 63).val = i+1 := by rw [Fin.val_add,t52,t63,Nat.mod_eq_of_lt his]
    simp [e,storeBit,Code.block,effect,Frame.loaded,Function.update,t48,t49,t50,t51,t63,t57,
      TraceOK,tick,BinaryOp.eval] at hadd ⊢
    all_goals first | exact hadd | simp_all [BinaryOp.eval,Frame.digit]
  change Runs pub mac storeBit t m e.trace e.bank e.mem at run
  rw [info.1] at run
  refine ⟨_,_,.seq hr run, ?_, info.2.1, info.2.2.1⟩
  rw [show traceCost (es++e.trace) = traceCost es+traceCost e.trace from VPVNP.RAMBuckets.cost_append ..,
    DiagonalTallyRAM.ordinary_cost (by decide) run,info.2.2.2.1]
  have hslt : selectBit.slots = 5 := by decide
  omega

/-- Memory after writing a consecutive slice of the flattened Boolean output. -/
def writeSlice (dst : ℕ) (g : ℕ → Bool) (m : Memory w) (i : ℕ) : ℕ → Memory w
  | 0 => m
  | n+1 => writeSlice dst g (Function.update m (dst+i) (word w (g i).toNat)) (i+1) n

/-- Decode any suffix of the coordinate-major bit array. It costs at most ten
native ticks per bit and one final test, with all previous words recorded. -/
theorem unpack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (f : Frame)
    (s : Bank w) (m : Memory w) (i n : ℕ) (hf : f.fits w) (hl : f.loaded s)
    (hi : (s 52).val = i) (hlen : i+n = f.total) :
    ∃ es t, Runs pub mac unpack s m es t (writeSlice f.dst (f.digit m) m i n) ∧
      traceCost es ≤ 10*n+1 ∧ f.loaded t ∧ (t 52).val = f.total := by
  induction n generalizing i s m with
  | zero =>
    have ht := hl.2.2.2.1
    have hid : i = f.total := by omega
    refine ⟨_,_, .whileDone (by change ¬(s 52).val < (s 51).val; omega), ?_, hl, hi.trans hid⟩
    simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
  | succ n ih =>
    have hj : i < f.total := by omega
    have hg : s 52 < s 51 := by
      change (s 52).val < (s 51).val
      rw [hi,hl.2.2.2.1]
      exact hj
    obtain ⟨es,t,step,hc,ht,hti⟩ := body_runs pub mac s m f hl hf hj hi
    let m' := Function.update m (f.dst+i) (word w (f.digit m i).toNat)
    obtain ⟨fs,z,loop,hc',hz,hzi⟩ := ih t m' (i+1) ht hti (by omega)
    have he (j : ℕ) (h : j < f.total) : f.digit m' j = f.digit m j := by
      have hdiv : j/f.width ≤ f.total/f.width := Nat.div_le_div_right h.le
      have hsep := hf.2.2.2.2
      have hne : f.src+j/f.width ≠ f.dst+i := by
        rcases hsep with h₁ | h₂
        · exact ((Nat.lt_succ_of_le (Nat.add_le_add_left hdiv _)).trans_le
            (h₁.trans (Nat.le_add_right _ _))).ne
        · exact ((Nat.add_lt_add_left hj _).trans_le (h₂.trans (Nat.le_add_right _ _))).ne'
      simp [Frame.digit,m',hne]
    have congrSlice (start len : ℕ) (hbound : start+len ≤ f.total) (mem : Memory w) :
        writeSlice f.dst (f.digit m') mem start len = writeSlice f.dst (f.digit m) mem start len := by
      induction len generalizing start mem with
      | zero => rfl
      | succ len ih' => rw [writeSlice,writeSlice,he start (by omega),ih' (start+1) (by omega)]
    rw [congrSlice (i+1) n (by omega) m'] at loop
    refine ⟨_,_, .whileStep hg step loop, ?_, hz, hzi⟩
    change 1 + traceCost (es++fs) ≤ _
    rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega

/-- The native output at each named coordinate and bit has the required Boolean value. -/
theorem writeSlice_at (dst : ℕ) (g : ℕ → Bool) (m : Memory w) (i n j : ℕ)
    (hi : i ≤ j) (hj : j < i+n) : writeSlice dst g m i n (dst+j) = word w (g j).toNat := by
  have outside (mem : Memory w) (a len b : ℕ) (hb : b < a ∨ a+len ≤ b) :
      writeSlice dst g mem a len (dst+b) = mem (dst+b) := by
    induction len generalizing a mem with
    | zero => rfl
    | succ len ih => rw [writeSlice,ih _ _ (by omega),Function.update_of_ne (by omega)]
  induction n generalizing m i with
  | zero => omega
  | succ n ih =>
    rw [writeSlice]
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · rw [outside _ _ _ _ (.inl (by omega)), Function.update_self]
    · exact ih _ _ (by omega) (by omega)

/-- Output offset `c*width+j` reads bit `j` of counter `c`, in the original memory. -/
theorem digit_at (f : Frame) (m : Memory w) {c j : ℕ} (hj : j < f.width) :
    f.digit m (c*f.width+j) = (m (f.src+c)).val.testBit j := by
  have hp : 0 < f.width := by omega
  rw [Frame.digit, Nat.mul_comm c f.width, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]

end DiagonalTallyUnpack

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMAcceptance

/-!
# Returning from the tally validator forces the claimed row

This is the converse to the constructed run. It uses the actual deterministic prefixes of
the emitted table, so a false claim cannot contribute a second successful continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem seq_tail {a b : Code} {s u z : Bank w} {m mu mz : Memory w} {es fs}
    (ra : Runs pub mac a s m es u mu) (hd : a.deterministic = true)
    (r : Runs pub mac (.seq a b) s m fs z mz) : ∃ gs, Runs pub mac b u mu gs z mz := by
  cases r with
  | atom h _ _ => cases h
  | seq first second =>
    obtain ⟨_,rfl,rfl⟩ := ra.unique_of_deterministic hd first
    exact ⟨_,second⟩

/-- A successful run on a well-formed input forces agreement of all coordinates
in this team's claimed row with its true local increments. -/
theorem stage_sound (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs) {es t mt} (r : Runs pub mac stage s m es t mt) :
    ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j := by
  let localMem := DiagonalTallyScatter.after f.localBase rs m
  let packed := DiagonalTallyBits.outputMemory localMem f.claims xs
  obtain ⟨_,localFit,_,rawFit,claimFit,_,teamFit,_,widthFit⟩ := h.fits
  obtain ⟨_,s₁,r₁,_,loaded⟩ := scatterSetup_runs pub mac m s f h.initialFrame h.fits
  obtain ⟨_,s₂,r₂,_,_,_⟩ := DiagonalTallyScatter.scatter_runs pub mac s₁ m rs loaded
    (by rw [h.recordCount]) localFit.le h.separate h.recordsAt h.coords h.sumsFit
  obtain ⟨_,s₃,r₃,_,p₅₀,p₅₁,p₅₂,p₅₃,p₆₃⟩ := packSetup_runs pub mac localMem s₂ f h.afterLocalFrame h.fits
  obtain ⟨_,s₄,r₄,_,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac s₃ localMem xs p₅₀ p₅₃
    (p₅₁.trans h.claimCount.symm) p₅₂ p₆₃ widthFit h.wordLengths
    (h.claimCount ▸ rawFit) (by rw [h.claimCount]; omega)
    (h.claimCount ▸ h.packSeparate) h.bitsAt
  obtain ⟨_,s₅,r₅,_,h48,h49,h50,h63⟩ := verifySetup_runs pub mac packed s₄ f h.decodedFrame h.fits
  obtain ⟨_,rt₁⟩ := seq_tail r₁ (by decide) r
  obtain ⟨_,rt₂⟩ := seq_tail r₂ (by decide) rt₁
  obtain ⟨_,rt₃⟩ := seq_tail r₃ (by decide) rt₂
  obtain ⟨_,rt₄⟩ := seq_tail r₄ (by decide) rt₃
  obtain ⟨_,rt₅⟩ := seq_tail r₅ (by decide) rt₄
  cases rt₅ with
  | atom h _ _ => cases h
  | seq check _ =>
    have hIndex := Nat.mul_le_mul_right f.dim (Nat.succ_le_of_lt teamFit)
    rw [Nat.succ_mul] at hIndex
    have sound := verifyRow_sound (pub := pub) (macros := mac) f.dim f.localBase
      (f.claims+f.team*f.dim) s₅ packed localFit (by omega) h48 h49 h50 h63 check
    intro j hj
    have outside : f.localBase+j < f.claims ∨ f.claims+xs.length ≤ f.localBase+j := by
      rw [h.claimCount]
      rcases h.localSeparate with h | h <;> omega
    have left := DiagonalTallyBits.outputMemory_outside localMem f.claims (f.localBase+j) xs outside
    have right := contains_claimWord f xs localMem h.claimCount f.team teamFit j hj
    exact left.symm.trans ((sound j hj).trans (by
      simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using right))

/-- The fixed native table has an accepting choice tape exactly for matching claims. -/
theorem stage_accepts_iff (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs) :
    (∃ bits es, TeamRAM.execute (stage.program.fetch pub mac) ⟨0,s⟩ m bits = some es) ↔
      ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
        claimWord f xs f.team j := by
  constructor
  · rintro ⟨bits,es,run⟩
    obtain ⟨⟨t,mt,hr⟩,_⟩ := (Code.execute_iff_runs (c := stage) stage_withoutAccept).mp run
    exact stage_sound pub mac s m f rs xs h hr
  · intro hm
    obtain ⟨es,t,run,_,_⟩ := stage_runs pub mac s m f rs xs h hm
    exact ⟨_,_,(stage_execute_iff run _ _).mpr ⟨rfl,rfl⟩⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAPaddingSchedule

/-! # The zero suffix after both scheduled legs

The native suffix starts after the oriented leg loads of the round-robin allocation. Equation
(7.2) bounds the total length of all scans using just the exterior budget of the current team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Sum of the common header and the two round-robin leg lengths in this physical block. -/
def BroadcastFrame.usedPrefix (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    (width : Fin f.teams → Fin f.teams → ℕ) (v : Fin f.teams) : ℕ :=
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  f.header + Routing.legLoad fit.three width u v + Routing.legLoad fit.three width v u

private theorem pairIndex_lt {u v R base w : ℕ} (hu : u < R) (hv : v < R)
    (fit : base+R^2 ≤ 2^w) : pairIndex base R u v < 2^w := by
  have h := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at h
  unfold pairIndex
  rw [pow_two] at fit
  omega

/-- The table-driven padding start is the ordinary load formula when the prefix table
contains the round-robin schedule of the public transmission list. -/
theorem BroadcastFrame.paddingFrom_eq_usedPrefix {w b : ℕ} (f : BroadcastFrame) (fit : f.Fits w b)
    {width : Fin f.teams → Fin f.teams → ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (tab : AddressTables fit.three width pub mem) (v : Fin f.teams) :
    f.paddingFrom mem (frameField pub mem 18) v = f.usedPrefix fit width v := by
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  exact congrArg₂ (· + ·) (congrArg (f.header + ·) (tab.total u v)) (tab.total v u)

/-- Correctness of the actual padding instructions on the mathematical routing table:
every position after the header and both oriented legs is zero. -/
theorem checkPadding_schedule {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (width : Fin f.teams → Fin f.teams → ℕ)
    (tables : AddressTables fit.three width (readings pub) (readings m))
    (pairRoom : frameField (readings pub) (readings m) 18 + f.teams^2 ≤ 2^w)
    (allocated : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity) :
    NativeLinkCheck pub macros checkPadding s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ v : Fin f.teams, v.val ≠ f.team → f.ZeroFrom (readings m) (f.usedPrefix fit width v) v) := by
  let base := frameField (readings pub) (readings m) 18
  have spec (v : Fin f.teams) : f.paddingFrom (readings m) base v = f.usedPrefix fit width v :=
    f.paddingFrom_eq_usedPrefix fit tables v
  have h := checkPadding_check f pub macros s m image fit base rfl
    (fun _ hi _ => ⟨pairIndex_lt fit.own hi pairRoom,pairIndex_lt hi fit.own pairRoom⟩)
    (fun i hi hne => (spec ⟨i,hi⟩).le.trans (allocated ⟨i,hi⟩ hne))
  constructor
  · intro valid
    exact h.complete fun i hi hne => (spec ⟨i,hi⟩).symm ▸ valid ⟨i,hi⟩ hne
  · intro es t mt run
    obtain ⟨hm,ho⟩ := h.sound run
    exact ⟨hm,fun v hne => spec v ▸ ho v v.isLt hne⟩

/-- With the actual rounded per-partner field width, the number of scan ticks is linear in
the exterior budget of (7.2) and the team count, independently of literal or pin lengths. -/
theorem BroadcastFrame.linkCheckTicks_le_exterior (f : BroadcastFrame) (ξ : ℝ) (n setup extra : ℕ)
    (hlink : f.link = TeamScales.link ξ f.teams n) :
    f.linkCheckTicks setup extra ≤ (setup+extra+(zeroScanBody.slots+1)+6) *
      (TeamScales.exterior ξ f.processors n + f.teams+1) := by
  let X := TeamScales.exterior ξ f.processors n
  let nbits := TeamScales.width n (1-ξ)
  let total := X+f.teams+1
  let perBit := zeroScanBody.slots+1
  have hcap : f.teams*f.capacity ≤ X := by
    change f.teams*(f.link*f.processors) ≤ f.processors*nbits
    have h := Nat.div_mul_le_self nbits f.teams
    change f.link = nbits/f.teams at hlink
    rw [hlink]
    calc
      _ = f.processors * (nbits/f.teams*f.teams) := by ring
      _ ≤ f.processors * nbits := Nat.mul_le_mul_left _ h
  have hsetup := Nat.le_mul_of_pos_right (setup+1) (Nat.zero_lt_succ (X+f.teams))
  have hteam : (extra+5)*f.teams ≤ (extra+5)*total :=
    Nat.mul_le_mul_left _ (by dsimp [total]; omega)
  have hbits : perBit*(f.teams*f.capacity) ≤ perBit*total :=
    Nat.mul_le_mul_left _ (by dsimp [total]; omega)
  calc
    f.linkCheckTicks setup extra = (setup+1) + (extra+5)*f.teams + perBit*(f.teams*f.capacity) := by
      simp only [BroadcastFrame.linkCheckTicks,perBit]
      ring
    _ ≤ (setup+1)*total + (extra+5)*total + perBit*total :=
      Nat.add_le_add (Nat.add_le_add hsetup hteam) hbits
    _ = _ := by change _ = (setup+extra+perBit+6)*total; ring

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISARelayModel

/-!
# Typed meaning and cost of the physical relay checks

The scheduled word loops only visit the increasing half of the endpoint-pair
matrix. They check both copies of every typed hop routed through this team.
The number of occupied iterations is bounded by the exterior demand budget
plus the incomplete rounds for all endpoint pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Either orientation of a pair checks the same Boolean agreement. -/
theorem RelayWordAgrees.swap {pub : Arg → ℕ} {mem : ℕ → ℕ} {u v y q : ℕ}
    (h : RelayWordAgrees pub mem u v y q) : RelayWordAgrees pub mem y v u q :=
  ⟨h.1.symm,h.1 ▸ h.2⟩

/-- The scheduler's increasing endpoint traversal checks exactly the two physical
legs for each hop of the unordered demand list. -/
theorem relayChecks_iff_hops (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (pub : Arg → ℕ) (mem : ℕ → ℕ) :
    RelayChecks l.teams (fun u j ↦ l.partnerLength row u v j) pub mem v ↔
      ∀ (u : Fin l.teams) (p : Routing.Hop hR (l.widthMatrix row) u v),
        RelayWordAgrees pub mem u v p.1 (p.2.val / (l.teams-2)) := by
  constructor
  · intro checks u p
    have ordered (x : Fin l.teams) (h : Routing.Hop hR (l.widthMatrix row) x v)
        (hx : x < h.1) : RelayWordAgrees pub mem x v h.1 (h.2.val / (l.teams-2)) := by
      apply checks x x.isLt h.1 hx h.1.isLt
      change h.2.val / (l.teams-2) < l.partnerLength row x v h.1
      rw [l.partnerLength_eq row x v h.1, ← Routing.ordinalEquiv_val hR x h.1 v _ h.2]
      exact (Routing.ordinalEquiv hR x h.1 v _ h.2).isLt
    rcases lt_trichotomy u p.1 with hl | he | hg
    · exact ordered u p hl
    · have hp := p.2.property
      simp only [Routing.pairBits, dite_eq_right (not_ne_iff.mpr he), notMem_empty] at hp
    · exact (ordered p.1 (Routing.otherHop hR (l.widthMatrix row) p) hg).swap
  · intro checks x hx y hxy hy q hq
    let u : Fin l.teams := ⟨x,hx⟩
    let j : Fin l.teams := ⟨y,hy⟩
    let e := Routing.ordinalEquiv hR u j v (Routing.demand (l.widthMatrix row) u j)
    let k : Fin (Routing.scheduledLength u j v (Routing.demand (l.widthMatrix row) u j)) :=
      ⟨q,(l.partnerLength_eq row u v j) ▸ hq⟩
    let p := e.symm k
    have eq := Routing.ordinalEquiv_val hR u j v _ p
    change (e (e.symm k)).val = p.val / (l.teams-2) at eq
    rw [e.apply_symm_apply] at eq
    change q = p.val / (l.teams-2) at eq
    rw [eq]
    exact checks u ⟨j,p⟩

/-- At a fixed relay the total number of occupied inner iterations is at most
the exterior budget plus one incomplete round per endpoint pair. -/
theorem relayIterations_le (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (X : ℕ)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ X / 64) :
    ∑ u ∈ Ico 0 l.teams, ∑ j ∈ Ico (u+1) l.teams, l.partnerLength row u v j ≤ X+l.teams^2 := by
  have one (u : Fin l.teams) :
      ∑ j ∈ Ico (u.val+1) l.teams, l.partnerLength row u v j ≤ X/(64*(l.teams-2))+l.teams := by
    calc
      _ ≤ ∑ j ∈ range l.teams, l.partnerLength row u v j := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2
        · exact fun _ _ _ ↦ Nat.zero_le _
      _ = Routing.legLoad hR (l.widthMatrix row) u v := l.legPrefix_eq_legLoad row hR u v
      _ ≤ X/(64*(l.teams-2))+l.teams := by
        rw [← Nat.div_div_eq_div_mul]
        exact (Routing.legLoad_le hR _ u v).trans (Nat.add_le_add_right
          (Nat.div_le_div_right (budget u)) _)
  have denom : l.teams ≤ 64*(l.teams-2) := by omega
  have prod : l.teams * (X/(64*(l.teams-2))) ≤ X :=
    (Nat.mul_le_mul_right _ denom).trans (Nat.mul_div_le X _)
  calc
    _ = ∑ u : Fin l.teams, ∑ j ∈ Ico (u.val+1) l.teams, l.partnerLength row u v j := by
      rw [Nat.Ico_zero_eq_range]
      exact (Fin.sum_univ_eq_sum_range (fun u ↦ ∑ j ∈ Ico (u+1) l.teams, l.partnerLength row u v j) _).symm
    _ ≤ ∑ _u : Fin l.teams, (X/(64*(l.teams-2))+l.teams) := sum_le_sum fun u _ ↦ one u
    _ = l.teams * (X/(64*(l.teams-2))) + l.teams^2 := by simp [Nat.mul_add,pow_two]
    _ ≤ X+l.teams^2 := Nat.add_le_add_right prod _

/-- A single team's physical relay scan uses O(X+R²) native ticks, including
all zero-length pair scans and all guard ticks. -/
theorem relayCheckCost_le (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (X : ℕ)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ X/64) :
    relayCheckCost l.teams (fun u j ↦ l.partnerLength row u v j) ≤
      tableSetup.slots+6+l.teams*4+l.teams^2*(scheduledLengthWord.slots+4)+
        (X+l.teams^2)*(relayBody.slots+1) := by
  let len := fun (u j : ℕ) ↦ l.partnerLength row u v j
  let K := scheduledLengthWord.slots+4
  let B := relayBody.slots+1
  have each (u : ℕ) :
      relayRowCost l.teams len u+1 ≤ 4 + l.teams*K +
        (∑ j ∈ Ico (u+1) l.teams, len u j)*B := by
    have eq (j : ℕ) : relayPairCost (len u j)+1 = K+len u j*B := by
      dsimp [relayPairCost,K,B]; omega
    simp only [relayRowCost,eq,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_id,←sum_mul]
    have bound := Nat.mul_le_mul_right K (Nat.sub_le l.teams (u+1))
    omega
  have bound := sum_le_sum (s := Ico 0 l.teams) (fun u _ ↦ each u)
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,←sum_mul] at bound
  have prod := Nat.mul_le_mul_right B (relayIterations_le l row hR v X budget)
  unfold relayCheckCost
  change tableSetup.slots+4+1+((∑ u ∈ Ico 0 l.teams, (relayRowCost l.teams len u+1))+1) ≤
    tableSetup.slots+6+l.teams*4+l.teams^2*K+(X+l.teams^2)*B
  rw [pow_two, Nat.mul_assoc]
  change _ ≤ tableSetup.slots+6+l.teams*4+l.teams*(l.teams*K)+(X+l.teams*l.teams)*B
  rw [pow_two] at prod
  change (∑ u ∈ Ico 0 l.teams, ∑ j ∈ Ico (u+1) l.teams, len u j)*B ≤
    (X+l.teams*l.teams)*B at prod
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,mul_one]
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionProgram

/-! # Execution of the complete physical transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Memory obtained by processing the first rows in order. Guesses are indexed by
row and bit offset; an unrelated team's row has no memory effect. -/
def tableMemory (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) : ℕ → Memory w
  | 0 => m
  | i+1 => (rows i).apply self pub (tableMemory rows self pub m bits i) (bits i)

/-- Public directory address after consuming `i` rows with the indicated stride. -/
def cursorAt (base stride : Word w) (i : ℕ) : Word w :=
  base + i • stride

/-- Numeric conditions for executing a selected row. The sender's comparison and
all read-only arithmetic are checked against the memory after the preceding bits. -/
def Range.allowed (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → Bool) : Prop :=
  ∃ role, row.selected self = some role ∧
    ∀ mode, role = some mode → ∀ j < row.width.val, ∀ t : Bank w,
      rangeBank t = row → t 0 = self → t 1 = 1 → t 2 = 0 → t 16 = Fin.ofNat _ j →
      mode.permits pub t (rangeMemory mode pub (row.bank self) m bits j)

private theorem ready_of_allowed {row : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {bits : ℕ → Bool} {s : Bank w}
    (ok : row.allowed self pub m bits) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    ∃ role, row.selected self = some role ∧ Ready role pub s m bits := by
  obtain ⟨role, sel, allow⟩ := ok
  refine ⟨role, sel, ?_⟩
  intro mode hmode j hj t ht
  have eq (i : Reg) (hi : i.val < 16) : t i = s i := by
    rw [ht i hi.le, Function.update_of_ne (by intro e; subst i; omega)]
  have tr : rangeBank t = row := by
    rw [← hr]
    simp only [rangeBank, eq 8 (by decide), eq 9 (by decide), eq 10 (by decide), eq 11 (by decide),
      eq 12 (by decide), eq 13 (by decide), eq 14 (by decide), eq 15 (by decide)]
  rw [Range.memory_eq hr hself h1 h0]
  exact allow mode hmode j ((congrArg Range.width hr) ▸ hj) t tr
    ((eq 0 (by decide)).trans hself) ((eq 1 (by decide)).trans h1) ((eq 2 (by decide)).trans h0)
    ((ht 16 (by decide)).trans (Function.update_self ..))

/-- Register contents on arrival at row `i`, including the two independent directory cursors. -/
structure AtRow (teamId base count ord : Word w) (i : ℕ) (s : Bank w) : Prop where
  /-- The executing team. -/
  team : s 0 = teamId
  /-- Unit increment word. -/
  one : s 1 = 1
  /-- Word used for zero tag and offset. -/
  zero : s 2 = 0
  /-- Address of the next seven-word descriptor. -/
  baseAddr : s 3 = cursorAt base 7 i
  /-- Total number of rows loaded at startup. -/
  bound : s 4 = count
  /-- Number of completed descriptors. -/
  index : (s 5).val = i
  /-- Address of the next ordinal word. -/
  ordinal : s 6 = cursorAt ord 1 i

private theorem directory_step {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {r : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = r)
    (bits : ℕ → Bool) (ok : r.allowed self pub m bits) :
    ∃ es t, Runs pub macros step s m es t (r.apply self pub m bits) ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + r.teamCost self := by
  obtain ⟨es,a,load,hc,ha,ha3,ha6,hoff,hkeep⟩ := loadRange_runs pub macros s m hs.one hs.zero
  have hr : rangeBank a = r := by rwa [hs.baseAddr, hs.ordinal, table] at ha
  have ateam := (hkeep 0 (by decide) (by decide)).trans hs.team
  have aone := (hkeep 1 (by decide) (by decide)).trans hs.one
  have azero := (hkeep 2 (by decide) (by decide)).trans hs.zero
  obtain ⟨role,sel,hready⟩ := ready_of_allowed ok hr ateam aone azero
  obtain ⟨fs,b,dispatch,low,hf⟩ := Decision.run pub macros a m bits
    ((Range.role_eq hr ateam aone azero).trans sel) aone hoff hready
  rw [decision_code, Range.finished_eq hr ateam aone azero sel] at dispatch
  let t := Function.update b 5 (b 5 + b 1)
  have inc : Runs pub macros (.binary .add 5 5 1) b (r.apply self pub m bits) [tick w] t
      (r.apply self pub m bits) := Runs.localStep _ rfl rfl
  refine ⟨_,t,load.seq (dispatch.seq inc),?_,?_⟩
  · have same (j : Reg) (hj : j.val < 16) (h5 : j ≠ 5) : t j = a j :=
      (Function.update_of_ne h5 ..).trans (low j hj)
    refine ⟨(same 0 (by decide) (by decide)).trans ateam, (same 1 (by decide) (by decide)).trans aone,
      (same 2 (by decide) (by decide)).trans azero, ?_, ?_, ?_, ?_⟩
    · rw [same 3 (by decide) (by decide), ha3, hs.baseAddr]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
    · exact (same 4 (by decide) (by decide)).trans ((hkeep 4 (by decide) (by decide)).trans hs.bound)
    · have h5 := hkeep 5 (by decide) (by decide)
      have hfit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt count.isLt
      simp only [t,Function.update_self,low 5 (by decide),low 1 (by decide),aone,h5,
        Fin.val_add, hs.index]
      have hw : 1 < 2^w := by omega
      simp [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hfit]
    · rw [same 6 (by decide) (by decide), ha6, hs.ordinal]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
  · have hp : r.teamCost self = payloadCost role (a 11).val := by
      rw [Range.teamCost, sel, ← congrArg Range.width hr]
      rfl
    rw [cost_append,cost_append,hc,hp]
    change 17 + (traceCost fs + 1) ≤ _
    omega

/-- The fixed program reads its two public directory cursors, executes each incident
range on the current team, and produces the ordered memory fold. Its charge is linear
in the number of rows plus payload work on this team alone. -/
theorem table_runs (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val,
      (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) :
    ∃ es t, Runs pub macros transmitRanges s m es t
        (tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val) ∧
      traceCost es ≤ setup.slots + (20 + decision.depth) * (directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 := by
  let self := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows self pub m bits
  let Inv := fun i t mt => AtRow self base count ord i t ∧ mt = M i
  let cost := fun i => 19 + decision.depth + (rows i).teamCost self
  obtain ⟨es,a,rs,hc,hself,h1,h0,h5,h3,h4,h6⟩ := setup_runs pub macros s m
  have init : Inv 0 a m :=
    ⟨⟨hself,h1,h0,by simpa [cursorAt,base] using h3,h4,by simp [h5],by simpa [cursorAt,ord] using h6⟩,rfl⟩
  have oneStep i (hi : i < count.val) t mt (h : Inv i t mt) :
      ∃ es z mz, Runs pub macros step t mt es z mz ∧ Inv (i+1) z mz ∧ traceCost es ≤ cost i := by
    rcases h with ⟨h, rfl⟩
    obtain ⟨fs,z,r,hz,hf⟩ := directory_step (macros := macros) h hi (table i hi) (bits i) (allowed i hi)
    exact ⟨fs,z,_,r,⟨hz,rfl⟩,hf⟩
  obtain ⟨fs,z,mz,r,hz,hf⟩ := loop_runs 5 4 step count.val cost Inv
    (fun _ _ _ h => ⟨h.1.index, congrArg Fin.val h.1.bound⟩) oneStep 0 (Nat.zero_le _) a m init
  refine ⟨_,z,rs.seq (hz.2 ▸ r),?_⟩
  rw [cost_append]
  have he : (∑ i ∈ Finset.Ico 0 count.val, (cost i + 1)) =
      (20 + decision.depth) * count.val + ∑ i ∈ Finset.range count.val, (rows i).teamCost self := by
    rw [Nat.Ico_zero_eq_range]
    have eq (i : ℕ) : cost i + 1 = (20 + decision.depth) + (rows i).teamCost self := by
      dsimp [cost]; omega
    simp only [eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
    ring
  rw [he] at hf
  exact (Nat.add_le_add hc hf).trans (by dsimp [count,self]; omega)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionInverseScan

/-! # Recovering the actual local choices and sender checks of a full bit scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A loop invariant carrying the chronological binary choice stream. -/
theorem Runs.while_choices_invariant {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : List Bool → Bank w → Memory w → Prop)
    (step : ∀ {bs s m es t mt}, Inv bs s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv (bs ++ es.flatMap TeamRAM.Event.choices) t mt)
    (same : c = .whileLt cursor bound body) (bs : List Bool) (init : Inv bs s m) :
    Inv (bs ++ es.flatMap TeamRAM.Event.choices) t mt ∧ ¬t cursor < t bound := by
  induction run generalizing bs with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone hg => cases same; exact ⟨by simpa [tick] using init, hg⟩
  | whileStep hg r _ _ ih =>
    cases same
    simpa [tick, List.append_assoc] using ih rfl _ (step init hg r)

namespace Transmission

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0126 (output_sameRange)

variable {w : ℕ}

/-- The trace word for the first `k` positions of a role, empty at nonlocal roles. -/
def Role.prefixBits (mode : Role) (k : ℕ) (bits : ℕ → Bool) : List Bool :=
  if mode = .sharedHere then List.ofFn (fun i : Fin k => bits i.val) else []

/-- Choices beyond a prefix do not affect that prefix's actual memory. -/
theorem rangeMemory_congr (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    {a b : ℕ → Bool} {k : ℕ} (h : ∀ i < k, a i = b i) :
    rangeMemory mode pub s m a k = rangeMemory mode pub s m b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, h k (by omega), ih (fun i hi => h i (by omega))]

private theorem prefixBits_update (mode : Role) (k : ℕ) (a : ℕ → Bool) (v : Bool) :
    mode.prefixBits k a ++ mode.bits v = mode.prefixBits (k+1) (Function.update a k v) := by
  by_cases h : mode = .sharedHere
  · simp only [Role.prefixBits, Role.bits, h, ite_true, List.ofFn_succ', List.concat_eq_append,
      Fin.val_last, Fin.val_castSucc, Function.update_self]
    congr 2
    funext i
    exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) ..).symm
  · simp [Role.prefixBits, Role.bits, h]

private theorem permits_congr (mode : Role) (pub : Arg → Word w) {s t : Bank w} {m : Memory w}
    (h : sameRange s t) (safe : mode.addressSafe pub t m) (ok : mode.permits pub s m) :
    mode.permits pub t m := by
  cases mode with
  | sendData =>
    refine ⟨safe, ?_⟩
    have eq := ok.2
    simpa only [endpointNat_eq, h 10 (by decide), h 12 (by decide), h 15 (by decide), h 16 (by decide)]
      using eq
  | sharedHere | dataHere | receiveA | receiveB => exact safe

/-- All endpoint arithmetic stays in range on each possible guessed prefix. This
assumption does not require any source/link equality. -/
def SafeScan (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  ∀ bits : ℕ → Bool, ∀ j < (s 11).val, ∀ t,
    sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
    mode.addressSafe pub t (rangeMemory mode pub s m bits j)

/-- Every returning scan has the precise memory and guess effects of a permitted
role assignment. The guard's exit also fixes the final offset exactly. -/
theorem scan_sound (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h1 : s 1 = 1) (h0 : s 16 = 0) (safe : SafeScan mode pub s m)
    {es t mt} (r : Runs pub macros (scan mode.bitCode) s m es t mt) :
    ∃ bits : ℕ → Bool, es.flatMap TeamRAM.Event.choices = mode.prefixBits (s 11).val bits ∧
      mt = rangeMemory mode pub s m bits (s 11).val ∧ sameRange (Function.update s 16 (s 11)) t ∧
      Ready (some mode) pub s m bits := by
  let N := (s 11).val
  let bank (i : ℕ) := Function.update s 16 (Fin.ofNat _ i)
  let mem (bits : ℕ → Bool) (i : ℕ) := rangeMemory mode pub s m bits i
  let Inv (bs : List Bool) (t : Bank w) (mt : Memory w) :=
    ∃ i ≤ N, ∃ bits : ℕ → Bool, bs = mode.prefixBits i bits ∧
      sameRange (bank i) t ∧ mt = mem bits i ∧
      ∀ j < i, ∀ v, sameRange (bank j) v → mode.permits pub v (mem bits j)
  have cursor {i : ℕ} {v : Bank w} (hi : i ≤ N) (hv : sameRange (bank i) v) :
      (v 16).val = i ∧ (v 11).val = N := by
    have hfit := hi.trans_lt (s 11).isLt
    simp only [hv 16 (by decide), hv 11 (by decide), bank, N, Function.update_self,
      Function.update_of_ne (by decide : (11 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt hfit, and_self]
  have step {bs v mv fs z mz} (init : Inv bs v mv) (guard : v 16 < v 11)
      (hr : Runs pub macros (.seq mode.bitCode (.binary .add 16 16 1)) v mv fs z mz) :
      Inv (bs ++ fs.flatMap TeamRAM.Event.choices) z mz := by
    obtain ⟨i, hi, bits, rfl, hv, rfl, hprev⟩ := init
    have hlt : i < N := by
      change (v 16).val < (v 11).val at guard
      simpa [(cursor hi hv).1,(cursor hi hv).2] using guard
    cases hr with
    | atom ha => cases ha
    | @seq _ _ _ _ gs u mu hs _ _ rbit rinc =>
      let b := (gs.flatMap TeamRAM.Event.choices).headD false
      let bits' := Function.update bits i b
      obtain ⟨hperm, hmem, hbits, hu, _⟩ := role_sound mode pub macros v _ (safe bits i hlt v hv) rbit
      change gs.flatMap TeamRAM.Event.choices = mode.bits b at hbits
      have inc : Runs pub macros (.binary .add 16 16 1) u mu [tick w]
          (Function.update u 16 (u 16 + u 1)) mu := Runs.localStep _ rfl rfl
      obtain ⟨einc, ebank, emem⟩ := inc.unique_of_deterministic (by decide) rinc
      subst hs; subst z; subst mz
      have earlier {j : ℕ} (hj : j ≤ i) : mem bits' j = mem bits j :=
        rangeMemory_congr mode pub s m (fun k hk => Function.update_of_ne (by omega : k ≠ i) ..)
      refine ⟨i+1, hlt, bits', ?_, ?_, ?_, ?_⟩
      · simp only [List.flatMap_append, tick, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hbits]
        exact prefixBits_update mode i bits b
      · intro j hj
        by_cases he : j = 16
        · subst j
          simp only [Function.update_self, hu 16 (by decide), hu 1 (by decide), hv 1 (by decide),
            hv 16 (by decide), bank, Function.update_self, Function.update_of_ne (by decide : (1 : Reg) ≠ 16), h1]
          exact Fin.ext (Nat.add_mod ..).symm
        · simp only [bank, Function.update_of_ne he, hu j hj, hv j hj]
      · change mu = mode.output pub (bank i) (mem bits' i) (bits' i)
        rw [earlier le_rfl, show bits' i = b from Function.update_self .., hmem]
        exact output_sameRange _ _ _ _ hv
      · intro j hj v' hv'
        have hji : j ≤ i := by omega
        rw [earlier hji]
        by_cases hji' : j = i
        · subst j
          apply permits_congr mode pub (fun k hk => (hv' k hk).trans (hv k hk).symm)
            (safe bits i hlt v' hv') hperm
        · exact hprev j (by omega) v' hv'
  have init : Inv [] s m := by
    refine ⟨0, Nat.zero_le _, fun _ => false, ?_, ?_, rfl, by simp⟩
    · simp [Role.prefixBits]
    · intro j _
      by_cases he : j=16 <;> simp [bank, he, h0]
  obtain ⟨⟨i,hi,bits,hbits,ht,rfl,perm⟩,exit⟩ :=
    r.while_choices_invariant 16 11 _ Inv step rfl [] init
  have hit : i = N := by
    change ¬(t 16).val < (t 11).val at exit
    rw [(cursor hi ht).1, (cursor hi ht).2] at exit
    omega
  subst i
  refine ⟨bits, by simpa using hbits, rfl, ?_, ?_⟩
  · simpa only [bank,N,Fin.ofNat_val_eq_self] using ht
  · intro other he
    cases he
    exact perm

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBranchScale

/-! # The selected arithmetic data fit the signed diagonal at the paper's scales -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch MvPolynomial
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- At every sufficiently large length a small circuit yields an advised branch
whose entire chart and fixed scalar data fit in an arbitrarily small fixed
fraction of one batch. This choice precedes all pin and routing choices. -/
theorem eventually_advised_branches (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, k+1 = n → ∀ s ≤ stretch σ n,
      ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
        BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
          ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
            factor * chartBitBudget (Fintype.card (G.Entry ⊕ ι)) (pairedTableParameters (k+1) s)
              (Nat.clog 2 (Nat.card chart.E)) (Nat.clog 2 R.p) < stretch ρ n := by
  obtain ⟨A,C,select⟩ := joint_advice_of_borderApprox.{u,v} q G aux
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (factor*A*5^C) C] with n hbudget
  intro k hk s hs ord F _ _ hp
  obtain ⟨R,chart,hc⟩ := select k s ord F hp
  refine ⟨R,chart,?_⟩
  have hm : 2*(k+1)+s+2 ≤ 5*adviceScale σ ρ n := by
    unfold adviceScale
    omega
  calc
    _ ≤ factor*(A*(2*(k+1)+s+2)^C) := Nat.mul_le_mul_left factor hc
    _ ≤ factor*(A*(5*adviceScale σ ρ n)^C) := by gcongr
    _ = factor*A*5^C*adviceScale σ ρ n^C := by rw [mul_pow]; ring
    _ < _ := hbudget

/-- Every monomial from the chosen unary powers, including unrestricted choices,
fits this Section 11 degree bound. -/
def batchDegree (teams h r k : ℕ) : ℕ :=
  teams * h * (2 ^ Nat.clog 2 (r*(2*k+1)+1) - 1)

/-- This covers the full substituted row at every choice of external pins. -/
theorem processors_fit_degree (teams h r k : ℕ) (hh : 1 ≤ h) :
    Fintype.card (Fin teams × Fin r) * (2*k+1) ≤ batchDegree teams h r k := by
  have cap := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*k+1)+1)
  have hbits : r*(2*k+1) ≤ 2^Nat.clog 2 (r*(2*k+1)+1)-1 := by omega
  simp only [Fintype.card_prod, Fintype.card_fin, batchDegree]
  rw [Nat.mul_assoc teams r]
  exact (Nat.mul_le_mul_left teams hbits).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh))

/-- Binary length of the full degree bound depends logarithmically on both
replication counts, the number of parameters, and the parse degree. -/
theorem batchDegree_bits (teams h r k : ℕ) :
    Nat.clog 2 (batchDegree teams h r k + 1) ≤
      Nat.clog 2 (teams+1) + Nat.clog 2 (h+1) + Nat.clog 2 (r+1) + Nat.clog 2 (2*k+2) := by
  let b := Nat.clog 2 (r*(2*k+1)+1)
  have z : r*(2*k+1)+1 ≤ (r+1)*(2*k+2) := by nlinarith
  have w : b ≤ Nat.clog 2 (r+1) + Nat.clog 2 (2*k+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact z.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  apply Nat.clog_le_of_le_pow
  rw [Nat.add_assoc (Nat.clog 2 (teams+1) + _) _ _, pow_add, pow_add]
  have hb : 1 ≤ 2^b := Nat.one_le_two_pow
  calc
    batchDegree teams h r k + 1 ≤ (teams+1)*(h+1)*2^b := by
      change teams*h*(2^b-1)+1 ≤ _
      have hl := Nat.sub_le (2^b) 1
      nlinarith only [Nat.mul_le_mul_left (teams*h) hl, hb, Nat.zero_le (teams*2^b), Nat.zero_le (h*2^b)]
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
      (Nat.pow_le_pow_right (by decide) w)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionBudget

/-! # Uniform time constants for reading public ranges and their incident bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- An unrelated team pays only the descriptor overhead; an incident team scans its width
once even if both endpoints are local. -/
def Range.incident (row : Range w) (team : Word w) : ℕ :=
  if team = row.teamA ∨ team = row.teamB then row.width.val else 0

/-- The longest single-bit handler, including the full addressed two-hop calculation,
fits in a fixed 256-slot budget. -/
theorem bitCode_budget (mode : Role) : mode.bitCode.slots+2 ≤ 256 := by cases mode <;> decide

/-- Executing the payload on one team costs a constant times its incident bit width. -/
theorem Range.teamCost_le (row : Range w) (team : Word w) : row.teamCost team ≤ 256*row.incident team := by
  by_cases h : team = row.teamA ∨ team = row.teamB
  · rw [Range.teamCost,Range.incident,ite_eq_left h]
    cases row.selected team with
    | none => exact Nat.zero_le _
    | some role =>
      cases role with
      | none => exact Nat.zero_le _
      | some mode =>
        exact (Nat.mul_le_mul_left _ (bitCode_budget mode)).trans_eq (Nat.mul_comm ..)
  · have ha : team ≠ row.teamA := fun he => h (.inl he)
    have hb : team ≠ row.teamB := fun he => h (.inr he)
    have hs : row.selected team =
        if row.kind = 0 then some none else if row.kind = 1 then some none else none := by
      change (if row.kind = 0 then
        (if team = row.teamA then (if row.teamA=row.teamB then some (some Role.sharedHere) else some (some Role.receiveA))
         else if team=row.teamB then some (some Role.receiveB) else some none) else
         if row.kind=1 then (if team=row.teamA then (if row.teamA=row.teamB then some (some Role.dataHere) else some (some Role.sendData))
          else if team=row.teamB then some (some Role.receiveB) else some none) else none) = _
      simp [ha,hb]
    rw [Range.teamCost,hs,Range.incident,ite_eq_right h]
    split <;> first | rfl | split <;> rfl

/-- The concrete bound used when inserting the transmission fragment into the team clock.
It is linear in the number of public records plus the incident bit width at this team. -/
theorem directory_tick_bound (rows : ℕ → Range w) (team : Word w) (count : ℕ) :
    setup.slots + (20+decision.depth)*count +
      (∑ i ∈ Finset.range count, (rows i).teamCost team) + 1 ≤
      256*(1+count+∑ i ∈ Finset.range count, (rows i).incident team) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range count) => (rows i).teamCost_le team)
  rw [← Finset.mul_sum] at h
  have hs : setup.slots + 1 ≤ 256 := by decide
  have hd : 20+decision.depth ≤ 256 := by decide
  have ht := Nat.mul_le_mul_right count hd
  omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end
