module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0146
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0182
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0118
public import OAI.Computability.BorderVNP.PlaneProof.S0191
public import OAI.Computability.BorderVNP.PlaneProof.S0192
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0127
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0183

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionSiteAdvice

/-! # Reading the distributed reference index from the physical signed processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Absolute literal offset of the distributed advice bit on every processor, after its
program prefix, four compact startup parameters, and padded control metadata. -/
noncomputable def adviceOffset (r w n : ℕ) : ℕ :=
  (programPrefix (TeamSite.Processor.machine P lib)).length + cutWidth n + setupWidth (w+1) n +
    prefixCapacity r k reg w n

/-- Absolute advice-bit offset of an arbitrary physically installed interpreter. -/
noncomputable def adviceOffsetWith (r k reg w n : ℕ) : ℕ :=
  (programPrefix physical).length + cutWidth n + setupWidth (w+1) n + prefixCapacity r k reg w n

/-- The actual word loaded from the common literal offset encodes this processor's chosen
advice bit, including at the first owner and at sites with a second virtual block. -/
theorem literal_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    TeamTapeInputEmit.headerWord w (F.literal j) (adviceOffsetWith physical r k reg w n) =
      TeamTapeInputEmit.word w (S.advice u j).toNat := by
  intro G F
  let pr := physical
  let stride := entryStride pr (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let first := programPrefix pr ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let last := payload (S.publicWords u) S.block S.limit S.burst
    (S.start P u) j e n (S.advice u j) (S.free u j)
  have split : F.literal j = first ++ last := by
    change programPrefix pr ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,last,List.append_assoc]
  have length : adviceOffsetWith physical r k reg w n = first.length + prefixCapacity r k reg w n := by
    simp [first,adviceOffsetWith,pr,cutWidth,length_setupBits,TeamTapeInput.length_parameters,Nat.add_assoc]
  have bit : last[prefixCapacity r k reg w n]? = some (S.advice u j) := payload_advice ..
  simp only [TeamTapeInputEmit.headerWord, split, length, List.getElem?_append_right (by omega :
    first.length ≤ first.length+prefixCapacity r k reg w n), Nat.add_sub_cancel_left,bit,Option.getD_some]

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem literal_advice (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    TeamTapeInputEmit.headerWord w (F.literal j) (adviceOffset P lib r w n) =
      TeamTapeInputEmit.word w (S.advice u j).toNat :=
  literal_adviceWith (TeamSite.Processor.machine P lib) P S d link n e fit u j pin ext ibase hbase starbase

/-- After the real native gather, all addressed words of the copied packet have the
actual assigned literal bits; outside the packet the original memory is retained. -/
theorem gather_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P S d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffsetWith physical r k reg w n →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin r, i.val < A.count → z.mem (A.dst+i.val) = (TeamTapeInputEmit.word w (S.advice u i).toNat).val) := by
  intro G L F broadcast pins input fields frameRoom room off
  have lit : f.literal = L.literal := broadcast.2.2.2.1.symm.trans pins.literal
  have literal : A.offset < L.literal := lit ▸ room.literal
  have result := readLiteralAdvice_processorFields mac s F broadcast pins input fields frameRoom room
  apply result.mono le_rfl Iff.rfl
  rintro z ⟨image,_,copied⟩
  refine ⟨image, fun i hi => ?_⟩
  let j : Fin L.literal := ⟨A.offset,literal⟩
  have loaded := copied i hi j rfl
  have bit := literal_adviceWith physical P S d link n e fit u i pin ext ibase hbase starbase
  change z.mem (A.dst+i.val) = (TeamTapeInputEmit.headerWord w (F.literal i) A.offset).val at loaded
  rw [off] at loaded
  exact loaded.trans (congrArg Fin.val bit)

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem gather_advice (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib S d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffset P lib r w n →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin r, i.val < A.count → z.mem (A.dst+i.val) = (TeamTapeInputEmit.word w (S.advice u i).toNat).val) :=
  gather_adviceWith (TeamSite.Processor.machine P lib) P S d link n e fit u pin ext ibase hbase starbase pub mac s mem f A

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdviceRate

/-! # Literal reserve and running time for the geometry advice

A fixed polynomial in the rounded address length can be absorbed in the
exponent gap between the input charge and the geometry clock. One eighth of
each literal suffices for its stripe, starting at one quarter. The processor
prefix and the private directory tail are both disjoint from this interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open Filter TeamScales VPVNP TeamContraction

/-- Number of reserved geometry bits per processor, with at least one position
so that the stripe reader's Euclidean division is always defined. -/
def stripeWidth (bits r : ℕ) := max 1 (bits ⌈/⌉ r)

/-- Every serialized bit has a processor and an offset in its stripe. -/
theorem stripe_capacity (bits : ℕ) {r : ℕ} (hr : 1 ≤ r) : bits ≤ r*stripeWidth bits r :=
  (ceilDiv_le_iff_le_mul hr).mp (le_max_right ..)

private theorem charge_bound {g k u o b W r n D E : ℕ} {A B σ : ℝ} (hσ : 0 ≤ σ)
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hb : 1 ≤ b) (hk : k ≤ 4*g)
    (hsize : ((g+u+o*b : ℕ) : ℝ) ≤ A*r*(n:ℝ)^σ*(logWidth r n : ℝ)^D)
    (hword : (W : ℝ) ≤ B*(logWidth r n : ℝ)^E) :
    ((ticks k u o b W + packetWords k u o b*W : ℕ) : ℝ) ≤
      r * (3072*(A+1)*(B+1)*(n:ℝ)^σ*(logWidth r n : ℝ)^(D+E)) := by
  let L : ℝ := logWidth r n
  let H := (r : ℝ)*(n:ℝ)^σ*L^D
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (indexWidths hr hn).1
  have hN : 1 ≤ (n:ℝ)^σ := Real.one_le_rpow (by exact_mod_cast hn) hσ
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) hN) (one_le_pow₀ hL)
  have hS : ((g+u+o*b+1 : ℕ) : ℝ) ≤ (A+1)*H := by
    have hs : ((g+u+o*b : ℕ) : ℝ) ≤ A*H := by simpa [H,L,mul_assoc] using hsize
    rw [Nat.cast_add_one,add_mul,one_mul]
    linarith
  have hW : ((W+1 : ℕ) : ℝ) ≤ (B+1)*L^E := by
    rw [Nat.cast_add_one,add_mul,one_mul]
    exact add_le_add hword (one_le_pow₀ hL)
  have h := charge_le (W := W) (u := u) (o := o) hk hb
  calc
    _ ≤ (3072:ℝ)*((g+u+o*b+1:ℕ):ℝ)*((W+1:ℕ):ℝ) := by exact_mod_cast h
    _ ≤ (3072:ℝ)*((A+1)*H)*((B+1)*L^E) := by
      have nonneg := (Nat.cast_nonneg (g+u+o*b+1)).trans hS
      gcongr
    _ = _ := by simp only [H,L,pow_add]; ring

/-- One team-size exponent suffices for both native time and literal storage,
uniformly for all constants in the fixed polynomial bounds. The input bound uses
the original frame gate count, the query wires, and all output bits. The physical
processor startup uses the actual fixed program, register frame, metadata fields
and the independent residue-advice bit. -/
theorem eventually_fits_exponent (D E : ℕ) {σ γ α : ℝ} (hσ : 0 ≤ σ) (slack : σ < γ) (hα : γ < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^σ*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let bits := packetWords k u o b*W
      ticks k u o b W + bits ≤ r*width n γ ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  let δ := (γ-σ)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hγ : 0 < γ := hσ.trans_lt slack
  obtain ⟨ω,hω,hlog⟩ := exists_polylog_budget (D+E+1) hδ
  refine ⟨ω,hω,fun A B hA hB p args regs => ?_⟩
  let C := (3072:ℝ)*(A+1)*(B+1)
  let M : ℝ := (UniversalMachine.programPrefix p).length + (args+regs+12:ℕ)*B + 12 + 16
  have clock := Packing.eventually_le_rounded_width (by dsimp [δ]; linarith : σ+δ<γ)
    hγ (by norm_num : (0:ℝ)<1) C
  have head := Packing.eventually_le_rounded_width (by dsimp [δ]; linarith : δ<γ)
    hγ (by norm_num : (0:ℝ)<1) M
  have room := Packing.eventually_le_rounded_width hα (by linarith) (by norm_num : (0:ℝ)<1) 16
  filter_upwards [hlog,clock,head,room,eventually_ge_atTop 1] with n logN clockN headN roomN hn
  simp only [one_mul] at clockN headN roomN
  intro r g k u o b W hr hrω hb hk hsize hword bits
  let L : ℝ := logWidth r n
  let powN := (n:ℝ)^δ
  let clockWidth := width n γ
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (indexWidths hr hn).1
  have oneN : 1 ≤ powN := Real.one_le_rpow (by exact_mod_cast hn) hδ.le
  have logPow (i : ℕ) (hi : i ≤ D+E+1) : L^i ≤ powN :=
    (pow_le_pow_right₀ hL hi).trans (logN r hr hrω)
  have hcost : ticks k u o b W + bits ≤ r*clockWidth := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    calc
      _ ≤ (r:ℝ)*(C*(n:ℝ)^σ*L^(D+E)) :=
        charge_bound hσ hr hn hb hk hsize hword
      _ ≤ (r:ℝ)*(C*(n:ℝ)^σ*powN) := by
        have hC : 0 ≤ C := by unfold C; positivity
        gcongr
        exact logPow _ (by omega)
      _ = (r:ℝ)*(C*(n:ℝ)^(σ+δ)) := by
        rw [mul_assoc C, ← Real.rpow_add npos]
      _ ≤ _ := mul_le_mul_of_nonneg_left clockN (by positivity)
  have hpre : entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) ≤ clockWidth := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hp := prefix_le p args regs W hr hn
    have hw := hword.trans (mul_le_mul_of_nonneg_left (logPow E (by omega)) hB)
    have hl : L ≤ powN := by simpa using logPow 1 (by omega)
    calc
      _ ≤ (((UniversalMachine.programPrefix p).length : ℝ) + (args+regs+12:ℕ)*(W:ℝ) + 12*L+16) := by
        dsimp only [L]
        exact_mod_cast hp
      _ ≤ (UniversalMachine.programPrefix p).length*powN + (args+regs+12:ℕ)*(B*powN) + 12*powN+16*powN := by
        gcongr
        · exact (le_mul_of_one_le_right (by positivity) oneN)
        · linarith
      _ = M*powN := by unfold M; ring
      _ ≤ _ := headN
  have hwpos : 1 ≤ clockWidth := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      (Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ)) hγ.le)
  have scale : 16*clockWidth ≤ literal α n := by
    have hf : (clockWidth:ℝ) ≤ (n:ℝ)^γ := Nat.floor_le (by positivity)
    exact_mod_cast ((mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 16)).trans roomN)
  have hs : stripeWidth bits r ≤ clockWidth := max_le hwpos ((ceilDiv_le_iff_le_mul hr).mpr (by omega))
  exact ⟨hcost,by omega,stripe_capacity bits hr,by omega,by omega⟩

/-- The previously used 0.93-to-0.95 rate follows by specializing the two exponents. -/
theorem eventually_fits (D E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let bits := packetWords k u o b*W
      ticks k u o b W + bits ≤ r*width n (95/100:ℝ) ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 :=
  eventually_fits_exponent D E (by norm_num) (by norm_num) hα

/-- A 0.92 input exponent leaves a strictly smaller than 0.93 native running
time in Proposition 7.2(ii), including the physical packet. -/
theorem eventually_paper_clock (D E : ℕ) {α : ℝ} (hα : (93/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      ((ticks k u o b W+packetWords k u o b*W:ℕ):ℝ) < r*(n:ℝ)^(93/100:ℝ) := by
  obtain ⟨ω,hω,h⟩ := eventually_fits_exponent D E (σ:=92/100) (γ:=37/40) (by norm_num)
    (by norm_num) (lt_trans (by norm_num : (37/40:ℝ)<93/100) hα)
  refine ⟨ω,hω,fun A B hA hB => ?_⟩
  filter_upwards [h A B hA hB UniversalMachine.emptyProgram 0 0,eventually_ge_atTop 2] with n hn hn2
  intro r g k u o b W hr small hb hk size word
  have ct := (hn r g k u o b W hr small hb hk size word).1
  have floor : ((width n (37/40):ℕ):ℝ) ≤ (n:ℝ)^(37/40:ℝ) := Nat.floor_le (by positivity)
  have nr : (1:ℝ) < n := by exact_mod_cast (by omega : 1<n)
  have rr : (0:ℝ) < r := by exact_mod_cast (by omega : 0<r)
  exact (by exact_mod_cast ct : ((ticks k u o b W+packetWords k u o b*W:ℕ):ℝ) ≤
    (r:ℝ)*(width n (37/40):ℝ)).trans_lt (mul_lt_mul_of_pos_left
      (floor.trans_lt (Real.rpow_lt_rpow_of_exponent_lt nr (by norm_num))) rr)

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorWeightEvents

/-! # Native finite-field path weights with the actual adaptive routine identifier

The signed external event records its old words and choice tape. Its source
program counter determines which private routine computes the field factor.
Replaying the architectural transitions retains that information at every call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP TeamSite TeamRAM TeamPrivateFragment TeamPrivateTape TeamContraction
open VPVNP.BurstRAM (Word)
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g width : ℕ} {F : Type*} [Field F]

omit [Field F] in
private theorem track_isSome {d : ℕ} {T : Table Q d} {n q t bs out u} (h : Run T n q t bs out u)
    (w : Q → (Fin d → Bool) → Bool → F) (fuel : ℕ) (hf : n < fuel) :
    (trackReturn T w fuel q t bs).isSome = out.isSome := by
  induction h generalizing fuel with
  | @stop q t ok sg op =>
    cases fuel with
    | zero => omega
    | succ f => cases ok <;> simp [trackReturn,op]
  | one op _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simpa only [trackReturn,op] using ih f (by omega)
  | two b op _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simpa only [trackReturn,op] using ih f (by omega)

/-- The selected native routine sees its actual words and its own exact branch tape. -/
noncomputable def returned (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (fuel : ℕ) (e : Event width) : Option F :=
  FieldSelect.nativeReturn M.table M.alphabet.blank w fuel M.start
    (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits e.old)) e.choices

/-- Scalar factor of the source instruction fetched at the actual program counter. -/
noncomputable def eventWeight (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (tag : TeamOpcode.Exit p r a) (e : Event width) : F :=
  match tag with
  | .call j .. => (returned (lib j) (w j) fuel e).getD 0
  | _ => (e.sign.value : F)

/-- The factor added by the field instrumentation of that same private instruction. -/
noncomputable def eventAdjustment (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (tag : TeamOpcode.Exit p r a) (e : Event width) : F :=
  match tag with
  | .call j .. => adjustment (signBit e.sign) (returned (lib j) (w j) fuel e)
  | _ => 1

/-- On a fetched native transition, the signed event weight times the processor's
correction is precisely the original finite-field value, even on a zero return. -/
theorem event_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (s next : TeamOpcode.State width p r) (e : Event width)
    (adv : (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old = some (next,e.sign)) :
    eventWeight lib w fuel (TeamOpcode.prepare P pub s).1 e = (e.sign.value : F) * eventAdjustment lib w fuel (TeamOpcode.prepare P pub s).1 e := by
  rw [← TeamOpcode.prepare_action] at adv
  cases tag : (TeamOpcode.prepare P pub s).1 with
  | native | sign => simp [eventWeight,eventAdjustment]
  | call j addr len pc =>
    simp only [tag,TeamOpcode.Exit.action,Instr.advance] at adv
    split at adv <;> try contradiction
    obtain ⟨sg,eval,eq⟩ := Option.map_eq_some_iff.mp adv
    have hs : sg = e.sign := congrArg Prod.snd eq
    obtain ⟨n,hn,out,u,native,hsg⟩ := ((lib j).eval_iff ..).mp eval
    have hnz := track_isSome native (fun q h b => w j q (symbols (lib j).alphabet h) b) fuel hn
    unfold Macro.initial at hnz
    rw [trackReturn_eq] at hnz
    change (returned (lib j) (w j) fuel e).isSome = out.isSome at hnz
    rw [← hs,← hsg]
    cases out with
    | none =>
      have hz : returned (lib j) (w j) fuel e = none := by cases hz : returned (lib j) (w j) fuel e <;> simp_all
      simp [eventWeight,eventAdjustment,hz,TeamPrivateCall.sign,Sign.value,signBit]
    | some sg =>
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hnz
      cases sg <;> simp [eventWeight,eventAdjustment,hz,← hs,← hsg,TeamPrivateCall.sign,Sign.value,signBit,adjustment,signed]

/-- Fold native event factors by reconstructing the actual next program counter
and registers at every branch, including data-dependent read instructions. -/
noncomputable def foldEvents (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (factor : TeamOpcode.Exit p r a → Event width → F) :
    TeamOpcode.State width p r → List (Event width) → F
  | _, [] => 1
  | s, e :: es => match (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old with
    | none => 0
    | some (next,_) => factor (TeamOpcode.prepare P pub s).1 e * foldEvents P pub lib fuel factor next es

/-- Full source-side field product along an adaptive architectural path. -/
noncomputable def pathProduct (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ) :=
  foldEvents P pub lib fuel (eventWeight lib w fuel)

/-- The processor's sign compensation multiplies over the true fetched private calls. -/
theorem pathProduct_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (s : TeamOpcode.State width p r) (es : List (Event width))
    (localSteps : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) s es) :
    pathProduct P pub lib w fuel s es = (pathWeight es : F) * foldEvents P pub lib fuel (eventAdjustment lib w fuel) s es := by
  induction es generalizing s with
  | nil => simp [pathProduct,foldEvents,pathWeight]
  | cons e es ih =>
    obtain ⟨_,next,adv,tail⟩ := localSteps
    simp only [pathProduct,foldEvents,adv,pathWeight,List.map_cons,List.prod_cons,Function.comp_apply,Int.cast_mul]
    rw [event_eq P pub lib w fuel s next e adv]
    have eq := ih next tail
    change foldEvents P pub lib fuel (eventWeight lib w fuel) next es = _ at eq
    rw [eq]
    unfold pathWeight
    ring

/-- Discarding signed-zero native paths preserves the full field-valued sum.
A genuine private return of scalar zero at a successful signed halt remains
among the indexed paths with its exact choice bits. -/
theorem sum_nonzero (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (start : TeamOpcode.State width p r) (I : ℕ) (header : ℕ → Word width) (ticks burst clock : ℕ) :
    let M : MachineInput width (TeamOpcode.State width p r) := ⟨P.fetch pub (TeamSiteEvents.macros lib fuel),start,I,header⟩
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    (∑ z : NativePath M ticks burst clock, pathProduct P pub lib w fuel start z.val) =
      ∑ z : NonzeroPath M ticks burst clock, pathProduct P pub lib w fuel start z.val.val := by
  intro M
  let := Fintype.ofFinite (NativePath M ticks burst clock)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z : NativePath M ticks burst clock => pathWeight z.val ≠ 0)
    (fun z => pathProduct P pub lib w fuel start z.val)]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro z _
  have eq : pathWeight z.val.val = 0 := not_ne_iff.mp z.property
  rw [pathProduct_eq _ _ _ _ _ _ _ (execute_spec z.val.property.1).1,eq,Int.cast_zero,zero_mul]

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorRow

/-! # Exact physical replay of a processor row

A row starts at the raw input. Its fixed prefix has run to the frame decoder, its
initializer has produced the specified word records, and its local sorter sees the
two streams cut from that input. Every RAM replay that reaches a tested outgoing
frame then has a complete physical terminal witness, including legitimate zero
weights and arbitrary proposed successor and sorting messages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeSorting TeamTapeHandoff
open scoped Classical

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}

/-- The prepared row, together with its actual deterministic execution from the raw input.
The input layout construction supplies these data and proofs for every interior assignment. -/
structure Context (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (n d e w : ℕ) where
  /-- The complete physical processor input, including its own program prefix. -/
  raw : List Bool
  /-- All physical stacks after the deterministic prefix. -/
  base : Stacks (Layout.Port r k (m*g))
  /-- Whether this processor must check the final halt. -/
  last : Bool
  /-- Exact source-stack steps spent before decoding the incoming frame. -/
  preludeTicks : ℕ
  prelude : StackRuns (code P lib) preludeTicks start (StackCompiler.labeledInput input raw) (beginBlock last) base
  /-- Public operands of the fixed RAM template. -/
  pub : Fin k → Word w
  /-- The logical tick allocation for this block. -/
  block : Word w
  /-- The global tick limit for the whole team. -/
  limit : Word w
  /-- The maximum length of a private read. -/
  cap : Word w
  /-- The typed incoming register frame supplied by the predecessor or first literal. -/
  frame : Frame w r
  startup : base ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input pub block limit cap frame.bits
  payload : base .payload = []
  /-- The actual assignment to physical sorting and boundary wires. -/
  fields : Fields d e (w+1)
  /-- The real virtual-sorter block owned by the processor. -/
  primary : Word d
  /-- The optional padding block checked by the same physical processor. -/
  secondary : Option (Word d)
  distinct : ∀ u, secondary = some u → u ≠ primary
  /-- Time-zero records emitted from this processor’s own initialized memory segment. -/
  initial : List (WordRecord (w+1))
  hw₂ : 2 ≤ w+1
  capacity : 2^d*2^e < 2^(w+1)
  hd : d ≤ n
  hw : w+1 ≤ n
  hB : 2^e ≤ n
  hL : TeamTapeInputRoute.comparisonSize d e (w+1) ≤ n
  work : Work.Ready hw₂ (2^e) initial (base ∘ site)
  space : initial.length+2*block.val ≤ 4*(2^e)
  fits : p ≤ 2^w
  route : RouteReady n fields primary secondary base

variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Word records for the real sorting lane of this row. -/
def Context.slots (es : List (TeamRAM.Event w)) :=
  X.initial ++ chunkSlots (X.frame.elapsed.val+1) es

/-- Virtual padding owners have empty rows. Only the primary lane consumes the records
of this RAM block. -/
def Context.rows (es : List (TeamRAM.Event w)) (v : Word d) : List (WordRecord (w+1)) :=
  if v = X.primary then X.slots es else []

@[simp] theorem Context.rows_primary (es : List (TeamRAM.Event w)) : X.rows es X.primary = X.slots es := by
  simp [Context.rows]

/-- All physical comparisons and boundary checks on the owner's occupied lanes. -/
def Context.sorted (es : List (TeamRAM.Event w)) : Prop :=
  TeamTapeInputRoute.Verify.ownerValid X.hw₂ X.capacity X.fields (rowInput e (X.rows es)) X.primary X.secondary

/-- Required final halt, or exact equality of all proposed bits of the successor. -/
def Context.guard (output : Frame w r) : Bool :=
  if X.last then output.halted else decide (output.bits=X.base .outgoing)

/-- A concrete whole-processor time envelope using this prefix's actual elapsed time. -/
def Context.cost (body : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  X.preludeTicks + Budget.endpoint r w body + Budget.close w (2^e) (X.slots es).length + Budget.sort n d e w

/-- A physically checked terminal carries the original sorter accept bit even when
the coefficient machine assigns that path weight zero. -/
def Checked (q : Label P Q m g) (sg : Option Bool) : Prop :=
  ∃ z, q = .sort sg (some z) ∧ TeamTapeInputRoute.Verify.processor.body.code z = .halt true

/-- Complete replay from the sole input stack, with its physical and unmasked terminal
outcomes. The recorded finite bit list is exactly the consumed choice prefix. -/
def Context.Model (bits : List Bool) (sg : Option Bool) (pass : Prop) (clock : ℕ) : Prop :=
  ∃ t < clock, ∃ q out b, StackRuns (replay (code P lib)) t (start,bits)
    (StackCompiler.labeledInput input X.raw) (q,[]) out ∧ code P lib q = .halt b ∧
    (b = true ↔ pass ∧ sg.isSome = true) ∧
    (∀ z, Checked q z ↔ pass ∧ z = sg) ∧ (b = true → negative q = sg.getD false)

/-- A full endpoint replay is extended through the real physical record close and sorter.
Incorrect successor bits reject before sorting. Valid zero-weight endpoints still undergo
the complete memory validation and retain its verdict in their terminal label. -/
theorem Context.finish (es : List (TeamRAM.Event w)) (sg : Option Bool) (ok : Bool) (body : ℕ)
    {ticks : ℕ} {out : Stacks (Endpoint.Port r k (m*g))}
    (bound : ticks ≤ TeamLocalClock.Startup.budget r w+1+body+(7*r+45)*(w+1))
    (ep : StackRuns (replay (Endpoint.code P lib)) ticks (.startup X.last (TeamLocalClock.Startup.entry p r),chunkBits es)
      (X.base ∘ endpoint) (Endpoint.finishLabel sg ok,[]) out)
    (buffered : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es)
      (out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer)) :
    X.Model (chunkBits es) sg (ok=true ∧ X.sorted es) (X.cost body es) := by
  let full := installStacks endpoint X.base out
  have pre := replay_segment X.prelude (chunkBits es)
  have mid := endpoint_replay P lib ep X.base rfl
  have whole := pre.trans mid
  have budget : X.preludeTicks + ticks + 1 ≤ X.preludeTicks + Budget.endpoint r w body := by
    unfold Budget.endpoint; omega
  cases ok with
  | false =>
    refine ⟨_, ?_, _,_,false,whole,rfl,by simp,?_,by simp⟩
    · have hpos : 0 < Budget.sort n d e w := by unfold Budget.sort; omega
      unfold Context.cost; omega
    · intro z; simp [Checked,Endpoint.finishLabel]
  | true =>
    have eq (i : RecordBuffer.Port) :
        full (buffer i) = out (.site (probe (.buffer i))) := installStacks_at endpoint_injective X.base out (.site (probe (.buffer i)))
    have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.rows es X.primary) (full ∘ buffer) := by
      rw [X.rows_primary]
      have hv : full ∘ buffer = out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer := funext eq
      rw [hv]; exact buffered
    obtain ⟨t,ht,q,b,srt,finishRun,sortRow,check,row⟩ := closeSort_replay P lib sg n X.hw₂ X.capacity
      X.fields X.primary X.secondary (X.rows es) (fun u h => by simp [Context.rows,X.distinct u h])
      full (X.route.installEndpoint _) X.hd X.hw X.hB X.hL hb (Budget.sort n d e w) (by rfl)
    have fin := (whole.trans (endpoint_done P lib sg full [])).trans (finishRun [])
    refine ⟨_, ?_, _,_,_,fin,row,?_,?_,?_,⟩
    · change t < Budget.sort n d e w + Budget.close w (2^e) (X.rows es X.primary).length at ht
      rw [X.rows_primary] at ht
      unfold Context.cost; omega
    · simp only [Bool.and_eq_true_iff,true_and,Context.sorted]
      exact and_congr_left (fun _ => check)
    · intro z
      constructor
      · rintro ⟨z',e,h⟩
        have h' := Label.sort.inj e
        obtain ⟨rfl,he⟩ := h'
        obtain rfl := Option.some.inj he
        exact ⟨⟨rfl,check.mp (StackOp.halt.inj (sortRow.symm.trans h))⟩,rfl⟩
      · rintro ⟨⟨_,pass⟩,rfl⟩
        exact ⟨q,rfl,check.mpr pass ▸ sortRow⟩
    · intro _; rfl

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorWeightContraction

/-! # The field processor contraction over the original signed branch tapes

All interface wires, instructions, local replay strings and site clock limits
are unchanged by the finite field accumulator. Each original accepting leaf is
assigned the exact terminal field output of its unique instrumented replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamContraction UniversalMachine Filter
open scoped BigOperators Classical

variable {Q Γ : Type} [Fintype Q] {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]
variable {R batch t d link inner n : ℕ} {Edge : Type}

/-- Weight of one actual original signed physical leaf under the finite-field processor. -/
noncomputable def leafValue (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) (G : Wiring R batch t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R batch link → Bool) (int : Edge → Bool) (team : Fin (R+1)) (j : Fin batch)
    (x : ↥(TeamContraction.physicalLeaves G TeamSite.Layout.input (Processor.code P lib) Processor.negative
      Processor.start 36 pin ext int team j)) : F :=
  ((FieldStack.leafEquiv (Processor.code P lib) (factor lib w) terminal Processor.negative (n^36)
    Processor.start (StackCompiler.labeledInput TeamSite.Layout.input (G.input pin ext int team j)) 1) x).val.2

/-- With its own true field prefix, the actual team contraction sums exactly the
same accepted original branch tapes, weighted by their instrumented outputs. -/
theorem eventually_contraction (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) :
    ∀ᶠ n : ℕ in atTop, ∀ (R batch t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R batch t d link inner n Edge), G.program = programPrefix (machine P lib w) →
      ∀ pin, FieldTeam.fieldContraction G F pin =
        ∑ ext : Exterior R batch link → Bool, ∏ team : Fin (R+1), ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin batch) → ↥(TeamContraction.physicalLeaves G TeamSite.Layout.input
            (Processor.code P lib) Processor.negative Processor.start 36 pin ext int team j),
            ∏ j, leafValue P lib w G pin ext int team j (leaves j) := by
  filter_upwards [FieldTeam.eventually_replay_contraction TeamSite.Layout.input 36 (by decide) (by decide)
    (code P lib w) (FieldStack.productOutput (factor lib w) terminal) (Processor.start,Fintype.equivFin F 1)] with n h
  intro R batch t d link inner Edge _ G hg pin
  rw [h _ _ _ _ _ _ _ G hg]
  apply Finset.sum_congr rfl
  intro ext _
  apply Finset.prod_congr rfl
  intro team _
  apply Finset.sum_congr rfl
  intro int _
  let E := Equiv.piCongrRight (fun j : Fin batch => FieldStack.leafEquiv (Processor.code P lib) (factor lib w)
    terminal Processor.negative (n^36) Processor.start
    (StackCompiler.labeledInput TeamSite.Layout.input (G.input pin ext int team j)) 1)
  exact (E.sum_comp (fun xs => ∏ j, (xs j).val.2)).symm

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionSiteEquiv

/-! # Signed reindexing from actual finite site leaves to checked native executions

The branch scripts, raw links and accumulator signs determine the finite-site witness.
When the endpoint replay produces a unique checked history for those spellings, this
identification composes with the native RAM history equivalence, preserving signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {M : Setup teams w p regs pub a e} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- The verified physical parsing and the checked row reconstruction supply these two
directions. Their common relation contains the exact machine input bits and sign, so
finite terminal paths are never counted by a guessed multiplicity. -/
structure SpellingBijection (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1)) : Prop where
  /-- Each actual collection of successful processor scripts recovers one native history. -/
  sound : ∀ s : SiteWitness G M.program lib pin ext team, ∃! z : M.Histories, Spells z.val s
  /-- Each nonzero history runs its exact script successfully on every real processor. -/
  complete : ∀ z : M.NonzeroHistories, ∃ s : SiteWitness G M.program lib pin ext team, Spells z.val.val s

variable (b : SpellingBijection M G lib pin ext team)

/-- The explicit bijection from physical finite scripts and shared bits to nonzero
checked histories. It retains the original links, private choices and endpoint sign. -/
noncomputable def SpellingBijection.rawEquiv : SiteWitness G M.program lib pin ext team ≃ M.NonzeroHistories where
  toFun s := ⟨(b.sound s).choose, ((b.sound s).choose_spec.1.weight ▸ siteWeight_ne_zero s)⟩
  invFun z := (b.complete z).choose
  left_inv s := (b.complete _).choose_spec.physical_unique (b.sound s).choose_spec.1
  right_inv z := Subtype.ext (((b.sound _).choose_spec.2 _ (b.complete z).choose_spec).symm)

/-- Every bit and sign agree pointwise under the physical-to-raw identification. -/
theorem SpellingBijection.spells_equiv (s : SiteWitness G M.program lib pin ext team) :
    Spells (b.rawEquiv s).val.val s := (b.sound s).choose_spec.1

/-- Physical accepted witnesses correspond to genuine nonzero RAM paths on the entire
shared mutable memory, with their complete native tapes and original word bounds. -/
noncomputable def SpellingBijection.nativeEquiv :
    SiteWitness G M.program lib pin ext team ≃ NonzeroPath M.machine M.limit.val M.cap.val M.privateClock :=
  b.rawEquiv.trans M.nonzeroEquiv

/-- Physical terminal weights agree pointwise with the product of signs on actual RAM instructions. -/
theorem SpellingBijection.native_weight (s : SiteWitness G M.program lib pin ext team) :
    siteWeight s = pathWeight (b.nativeEquiv s).val.val :=
  (b.spells_equiv s).weight.trans (M.rawEquivNative_weight (b.rawEquiv s).val)

include b in
/-- Reindexing the actual finite integer sum along the proved path equivalence preserves
the full native signed RAM value, including the harmless zero contributions. -/
theorem SpellingBijection.sum_eq_native :
    (∑ s : SiteWitness G M.program lib pin ext team, siteWeight s) =
      nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  let := Fintype.ofFinite (NativePath M.machine M.limit.val M.cap.val M.privateClock)
  rw [nativeValue_nonzero]
  apply Finset.sum_equiv b.nativeEquiv (by simp)
  intro s _
  exact b.native_weight s

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTraversalSort

/-! # Local sorter checks and the unique decoded history of a team

A real processor's post-pass inspects its own row and possibly one empty padded
row. Its local input therefore gives exactly the verdict computed with the entire
array once the decoded predecessor timestamp is known. On a fixed link assignment
the complete physical branch spelling determines all the semantic rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open VPVNP RAMTape TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency TeamTapeSorting
open TeamSite TeamTapeInputRoute.Verify TeamEventRecords
open BurstRAM (Word)
open RAMSerialization (WordRecord)
open TeamRAM (Event)

variable {w r k e d W p pub a m g : ℕ} {Q Γ : Type}

private theorem valid_same (hw : 2 ≤ W) (hc : 2^d*2^e < 2^W) (f : Fields d e W)
    (v : Word d) (xs ys : Word d → List (WordRecord W)) (eq : xs v = ys v) :
    valid hw hc f (rowInput e xs) v ↔ valid hw hc f (rowInput e ys) v := by
  have blocks : RAMSort.block (2+e) v.val (wire (rowInput e xs)) =
      RAMSort.block (2+e) v.val (wire (rowInput e ys)) := by
    funext i
    simp [RAMSort.block, wire, rowInput, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt i.isLt,
      Nat.mul_comm v.val, Nat.mod_eq_of_lt i.isLt, v.isLt,eq]
  simp only [valid,blocks]

/-- The actual sort predicate evaluated on the real row data and the empty secondary
row, before any data at other sites is known. -/
def sorted (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (links : Edge r k w e (w+1) → Bool) (j : Fin r) (f : Frame w k) (es : List (Event w)) : Prop :=
  let slots := TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    TeamEventRecords.historySlots (f.elapsed.val+1) es
  let rows := fun v => if v = primary j then slots else []
  ownerValid hw hc (edgeEquiv links).2 (rowInput e rows) (primary j) (secondary j)

/-- The local memory post-pass and the complete physical sorting array agree exactly
on this owner's data. The time equality follows by counting charges along the shared
predecessor frames. -/
theorem sorted_iff_global (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (links : Edge r k w e (w+1) → Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (f : Frame w k) (elapsed : f.elapsed.val+1 = 1+blockOffset blocks j) :
    sorted hw hc input links j f (blocks j) ↔
      ownerValid hw hc (edgeEquiv links).2 (array e input blocks) (primary j) (secondary j) := by
  let slots := TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    TeamEventRecords.historySlots (f.elapsed.val+1) (blocks j)
  let xs (v : Word (Nat.clog 2 r)) := if v = primary j then slots else []
  let ys := padRows (realRows input blocks)
  have main : xs (primary j) = ys (primary j) := by
    simp [xs,slots,ys,padRows,realRows,primary,elapsed]
  have other (u : Word (Nat.clog 2 r)) (hu : secondary j = some u) : xs u = ys u := by
    unfold secondary at hu
    split at hu <;> try contradiction
    cases hu
    have notReal : ¬ j.val+r < r := by omega
    have neq : (⟨j.val+r,by assumption⟩ : Word (Nat.clog 2 r)) ≠ primary j := by
      intro h
      have hh := congrArg Fin.val h
      change j.val+r = j.val at hh
      have := j.isLt
      omega
    simp [xs,ys,padRows,notReal,neq]
  change (valid hw hc _ (rowInput e xs) _ ∧ ∀ u, secondary j = some u → valid hw hc _ (rowInput e xs) u) ↔
    valid hw hc _ (rowInput e ys) _ ∧ ∀ u, secondary j = some u → valid hw hc _ (rowInput e ys) u
  apply and_congr (valid_same hw hc _ _ _ _ main)
  exact forall_congr' fun u => imp_congr_right fun hu => valid_same hw hc _ _ _ _ (other u hu)

/-- Two fully checked histories with the same raw interior assignment and the same
physical choice spelling coincide. The argument uses the unique incoming frame at
each receiver and the actual native decoder for every local block. -/
theorem histories_unique_fuel (cfg : Setup r w p k pub a e) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (hlib : cfg.lib = TeamSiteEvents.macros lib fuel) (bound : max 1 (fuel-1) ≤ cfg.privateClock)
    (x y : cfg.Histories) (links : x.val.links = y.val.links)
    (bits : ∀ j, chunkBits (x.val.blocks j) = chunkBits (y.val.blocks j)) : x = y := by
  have hx := (cfg.endpointChecks_iff_fuel x.val lib fuel hlib bound).mpr x.property
  have hy := (cfg.endpointChecks_iff_fuel y.val lib fuel hlib bound).mpr y.property
  have incoming := same_inputs hx.2.2.1 (raw := (edgeEquiv x.val.links).1) (links ▸ hy.2.2.1)
  have eq (j : Fin r) : x.val.blocks j = y.val.blocks j ∧ x.val.frames j = y.val.frames j := by
    have left := hx.1 j
    have right := hy.1 j
    rw [← incoming] at right
    apply EndpointRow.determined cfg.program cfg.pub lib fuel cfg.block cfg.limit cfg.cap cfg.pcs _
      (bits := bits j)
    · simpa only [← hlib] using left
    · simpa only [← hlib] using right
  apply Subtype.ext
  obtain ⟨⟨xb,xf,xl⟩,xvalid⟩ := x
  obtain ⟨⟨yb,yf,yl⟩,yvalid⟩ := y
  exact (congrArg₂ (fun u v => RawHistory.mk u v xl) (funext fun j => (eq j).1) (funext fun j => (eq j).2)).trans
    (congrArg (RawHistory.mk yb yf) links)

/-- The same uniqueness at a native evaluator clock equal to the declared choice bound. -/
theorem histories_unique (cfg : Setup r w p k pub a e) (lib : Fin a → Macro Q Γ m g)
    (hlib : cfg.lib = TeamSiteEvents.macros lib cfg.privateClock) (fuel : 0 < cfg.privateClock)
    (x y : cfg.Histories) (links : x.val.links = y.val.links)
    (bits : ∀ j, chunkBits (x.val.blocks j) = chunkBits (y.val.blocks j)) : x = y :=
  histories_unique_fuel cfg lib cfg.privateClock hlib (by omega) x y links bits

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSiteRoles

/-! # Real owner roles in the pinned processor literal and its wired interior stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff TeamSite.Processor

variable {r k reg w e a : ℕ}

/-- Physical endpoint flags from the processor ordinal. -/
def first (j : Fin r) : Bool := decide (j.val = 0)

/-- The right boundary of the real processor range. -/
def last (j : Fin r) : Bool := decide (j.val+1 = r)

/-- The first owner takes its incoming frame from its public literal. Other owners receive
the raw, unrestricted handoff from the preceding processor. -/
def ingress (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  if j.val=0 then start.bits else Wires.frameInput (Wires.edgeEquiv int).1 true j

/-- Actual proposed outgoing frame, empty at the last processor. -/
def egress (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  Wires.frameInput (Wires.edgeEquiv int).1 false j

/-- Remaining interior fields after both physical register messages have been consumed. -/
def sortTail (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  TeamTapeInputRoute.ownerBits (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) ++
    List.replicate (Wires.innerWidth r reg w e (w+1) -
      (Wires.activeSlots j : List (Option (Wires.Edge r reg w e (w+1)))).length) false

/-- Each incoming frame has the true register bank width, regardless of the handoff bits. -/
theorem ingress_size (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    (ingress start int j).length = TeamSite.Layout.frameSize reg w := by
  by_cases h : j.val = 0
  · simp [ingress,h,Frame.bits_length,TeamSite.Layout.frameSize]
  · simp [ingress,h,Wires.frameInput,Wires.frameIndex,show 0 < j.val by omega,
      TeamSite.Layout.frameSize,Wires.frameWidth]

/-- Every processor with a successor receives a full candidate outgoing frame. -/
theorem egress_size (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (hl : last j = false) :
    (egress int j).length = TeamSite.Layout.frameSize reg w := by
  have h : j.val+1 < r := by
    have := j.isLt
    simp [last] at hl
    omega
  simp [egress,Wires.frameInput,Wires.frameIndex,h,TeamSite.Layout.frameSize,Wires.frameWidth]

/-- The final owner has no outgoing frame. -/
theorem egress_at_last (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (hl : last j = true) :
    egress int j = [] := by
  have h : j.val+1 = r := of_decide_eq_true hl
  simp [egress,Wires.frameInput,Wires.frameIndex,h]

/-- The handoff decoder's role-dependent stream is exactly the wired contraction stream. -/
theorem ownerStream_roles (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    ownerStream int j = incidentBytes (first j) (last j) (ingress start int j) (egress int j)
      (sortTail int j) := by
  by_cases hf : j.val = 0 <;> by_cases hl : j.val+1 = r <;>
    simp [ownerStream,incidentBytes,first,last,ingress,egress,sortTail,hf,hl,Wires.frameInput,
      Wires.frameIndex,List.append_assoc]
  all_goals rintro rfl; rfl

/-- The unconsumed literal after reading both endpoint flags and the optional first frame.
Its head carries the real metadata required by the owner sorter. -/
def metadataTail (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) : List Bool :=
  TeamTapeInputRoute.metadataBits n e (w+1) (Wires.primary j) (Wires.secondary j) ++
    List.replicate (prefixCapacity r k reg w n-(sitePrefix pub H limit burst start j e n).length) false ++
      [advice] ++ List.ofFn free

/-- The public loader and role decoder consume their actual contiguous bytes. -/
theorem payload_roles (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool)
    (int : Wires.Edge r reg w e (w+1) → Bool) (tail : List Bool) :
    payload pub H limit burst start j e n advice free ++ tail =
      TeamPublicWords.bytes (TeamSite.Layout.parameters pub H limit burst) ++
        roleBytes (first j) (last j) (ingress start int j)
          (metadataTail pub H limit burst start j e n advice free ++ tail) := by
  by_cases h : j.val = 0 <;> simp [payload,sitePrefix,roleBytes,first,last,ingress,metadataTail,h,List.append_assoc]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end
