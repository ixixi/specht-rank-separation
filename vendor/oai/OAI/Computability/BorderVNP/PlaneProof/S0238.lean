module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0231
public import OAI.Computability.BorderVNP.PlaneProof.S0137
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0223
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import OAI.Computability.BorderVNP.PlaneProof.S0158

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionJointReads

/-! # Reads from the jointly installed physical processor input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins
open Packing.Directory

/-- The free suffix contains both public stripes and the private half-tail, in order. -/
structure JointRoom (D : Packing.Directory.Layout) (start a : ℕ) (boot geom : GeometryAdvice.Stripe) : Prop where
  /-- The actual padded literal has the directory width. -/
  literal : start+a = D.literal
  /-- Boot fields follow the parsed literal and its single distributed advice bit. -/
  bootStart : start ≤ boot.offset
  /-- The wider startup copy precedes the shared geometry description. -/
  bootEnd : boot.offset+boot.width ≤ geom.offset
  /-- All geometry bits precede the private half-tail. -/
  geomEnd : geom.offset+geom.width ≤ D.literal-D.literal/2

/-- The jointly assigned free bit in an arbitrary real processor-input layout.
Its hypotheses say how the chosen literal was constructed. They apply to both signed
and field-valued processor instruction tables. -/
structure JointImage (D : Packing.Directory.Layout) (start a : ℕ) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (team : ℕ) {L : Pins.Layout} (F : Pins.ProcessorFields L) : Prop where
  /-- The ordered, disjoint physical regions. -/
  room : JointRoom D start a boot geom
  /-- All slots in the free suffix contain their constructed value. -/
  free (j : Fin L.processors) {addr : ℕ} (lo : start ≤ addr) (hi : addr < D.literal) :
    (F.literal j)[addr]? = some (D.literalBit (fun _ => jointHead boot geom bootBits geomBits)
      strings team j.val addr)

section Image
variable {D : Packing.Directory.Layout} {start a w team : ℕ} {boot geom : GeometryAdvice.Stripe}
    {bootBits geomBits : List Bool} {strings : Fin D.entries → Fin D.description → Bool}
    {L : Pins.Layout} {F : Pins.ProcessorFields L}

/-- The installed literal contains the serialized bit of either stripe at the true
processor index and remainder. This proof covers both copies using their actual
position relative to the two neighboring regions. -/
theorem JointImage.stripe_get (im : JointImage D start a boot geom bootBits geomBits strings team F) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) (i : Fin xs.length) :
    let p : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
    (F.literal p)[target.offset+i.val%target.width]? = some xs[i.val] := by
  intro p
  have hr := Nat.mod_lt i.val pos
  have idx : p.val*target.width+(target.offset+i.val%target.width-target.offset) = i.val := by
    dsimp only [p]
    rw [Nat.add_sub_cancel_left,Nat.mul_comm,Nat.div_add_mod]
  have inSlot := (show target.offset ≤ target.offset+i.val%target.width ∧
    target.offset+i.val%target.width < target.offset+target.width from ⟨by omega,by omega⟩)
  have bs := im.room.bootStart
  have be := im.room.bootEnd
  have ge := im.room.geomEnd
  have ranges : start ≤ target.offset ∧ target.offset+target.width ≤ D.literal-D.literal/2 := by
    cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true] at pick <;> rw [pick.1] <;> omega
  have inHead : target.offset+i.val%target.width < D.literal-D.literal/2 := by omega
  rw [im.free p
    (by omega) (by omega), D.literalBit_head _ _ _ _ _ inHead]
  cases first with
  | false =>
    change target = geom ∧ xs = geomBits at pick
    obtain ⟨rfl,rfl⟩ := pick
    simp only [jointHead,ite_eq_right (by omega : ¬target.offset+i.val%target.width < target.offset),
      ite_eq_left inSlot,idx,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  | true =>
    change target = boot ∧ xs = bootBits at pick
    obtain ⟨rfl,rfl⟩ := pick
    simp only [jointHead,ite_eq_left (by omega : target.offset+i.val%target.width < geom.offset),
      ite_eq_left inSlot,idx,List.getElem?_eq_getElem i.isLt,Option.getD_some]

/-- The bytecode's striped-source address returns the requested actual bit, before any
writes to scratch. This uses the physically wired processor inputs. -/
theorem JointImage.stripe_read (im : JointImage D start a boot geom bootBits geomBits strings team F) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) (i : Fin xs.length)
    (mem : Memory w) (input : F.ContainsInput mem) :
    mem (target.src L.stride i.val) = DiagonalResidueRAM.word w xs[i.val].toNat := by
  let p : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
  have bit := im.stripe_get first target xs pick pos cap i
  have existsBit : (F.literal p)[target.offset+i.val%target.width]? = some xs[i.val] := bit
  have hj : target.offset+i.val%target.width < L.literal := by
    rw [← F.literal_length p]
    exact List.getElem?_eq_some_iff.mp existsBit |>.choose
  have read := input.literal p ⟨_,hj⟩
  rw [GeometryAdvice.Stripe.src,Nat.add_assoc]
  exact read.trans (by simp only [TeamTapeInputEmit.headerWord,existsBit,Option.getD_some]; rfl)

end Image

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : Fits P lib r w a R link n e)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)

local notation "start" => freeStart P lib r w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "fields" => Wiring.processorFields (wiring P lib sites d link n e fit) u pin ext ib hb sb
local notation "region" => fun _ : ℕ => jointHead boot geom (bootBits u) (geomBits u)

/-- Every free physical word has the canonical bit, including the final zero-padded
processor in a stripe and the private half-tail. -/
theorem joint_free_at (room : JointRoom D start a boot geom) (j : Fin r) {addr : ℕ}
    (lo : start ≤ addr) (hi : addr < D.literal) :
    ((fields).literal j)[addr]? = some (D.literalBit region strings u.val j.val addr) := by
  have len := room.literal
  let z : Fin a := ⟨addr-start, by omega⟩
  have off : start+z.val = addr := by dsimp only [z]; omega
  have bit := literal_free_get P lib sites link n e fit u j pin ext ib hb sb z
  change ((fields).literal j)[start+z.val]? = some (D.literalBit region strings u.val j.val (start+z.val)) at bit
  rwa [off] at bit

/-- The actual installed signed processor has the joint image. -/
theorem signed_joint_image (room : JointRoom D start a boot geom) :
    JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val (fields) :=
  ⟨room, fun j _ lo hi => joint_free_at P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room j lo hi⟩

/-- The installed literal contains the serialized bit of either stripe at the true
processor index and remainder. This proof covers both copies using their actual
position relative to the two neighboring regions. -/
theorem joint_stripe_get (room : JointRoom D start a boot geom) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits u else target = geom ∧ xs = geomBits u)
    (pos : 0 < target.width) (cap : xs.length ≤ r*target.width) (i : Fin xs.length) :
    let p : Fin r := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
    ((fields).literal p)[target.offset+i.val%target.width]? = some xs[i.val] :=
  (signed_joint_image P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room).stripe_get
    first target xs pick pos cap i

/-- The bytecode's striped-source address returns the requested actual bit, before any
writes to scratch. This uses the physically wired processor inputs. -/
theorem joint_stripe_read (room : JointRoom D start a boot geom) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits u else target = geom ∧ xs = geomBits u)
    (pos : 0 < target.width) (cap : xs.length ≤ r*target.width) (i : Fin xs.length)
    (mem : Memory w) (input : (fields).ContainsInput mem) :
    let L := (wiring P lib sites d link n e fit).pinLayout u ib hb sb
    mem (target.src L.stride i.val) = DiagonalResidueRAM.word w xs[i.val].toNat :=
  (signed_joint_image P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room).stripe_read
    first target xs pick pos cap i mem input

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamProcessorLiteralScale

/-!
# Fitting the real fixed processor code, public header and interior ports

All fixed code and metadata, the distributed advice bit, and the arbitrary
free suffix occupy the manuscript's single literal of length t₀. Its duplicate
pin field and the direct exterior links form exactly the native input stride.
The physical comparator ports, including both possible virtual sorting lanes,
fit with these inputs uniformly throughout the prescribed range of team sizes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamScales Wires Filter
open TeamTapeInputRoute (comparisonSize)

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- Free coordinates after the program, all encoded parameters and the designated advice bit. -/
noncomputable def siteFree (α : ℝ) (teams w n : ℕ) : ℕ :=
  literal α n - freeStart P lib teams w n

private theorem log_width (teams n : ℕ) : logWidth teams n = Nat.clog 2 (2*n*teams) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

private theorem log_dominates {teams n : ℕ} (ht : 0 < teams) (hn : 0 < n) :
    1 ≤ logWidth teams n ∧ Nat.clog 2 (n+1) ≤ logWidth teams n ∧ Nat.clog 2 teams ≤ logWidth teams n := by
  rw [log_width]
  have h : 2*n ≤ 2*n*teams := Nat.le_mul_of_pos_right _ ht
  have t : teams ≤ 2*n*teams := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨Nat.clog_pos (by decide) (by omega), Nat.clog_mono_right _ (by omega), Nat.clog_mono_right _ t⟩

/-- Explicit cost of the true finite program prefix and every public parameter in its
literal. The logarithm includes the incoming PC and both sorting roles. -/
theorem freeStart_le (teams w n : ℕ) (ht : 0 < teams) (hn : 0 < n) (wide : logWidth teams n ≤ w) :
    freeStart P lib teams w n ≤ ((programPrefix (TeamSite.Processor.machine P lib)).length + k + reg + 48)*w := by
  obtain ⟨hL,hnlog,htlog⟩ := log_dominates ht hn
  have h₁ : Nat.clog 2 (n+1) ≤ w := hnlog.trans wide
  have h₂ : Nat.clog 2 teams ≤ w := htlog.trans wide
  have hw : 1 ≤ w := hL.trans wide
  let len := (programPrefix (TeamSite.Processor.machine P lib)).length
  have hp : len ≤ len*w := Nat.le_mul_of_pos_right _ hw
  rw [freeStart_eq]
  unfold entryLiteral cutWidth setupWidth prefixCapacity
  change len + (4*Nat.clog 2 (n+1)+2 + ((2*(w+1)+1 + (2*Nat.clog 2 (n+1)+1)) +
    ((k+8)*w+2 + (1+(reg+2)*w) + (2*Nat.clog 2 (n+1)+1) + 2*(2*Nat.clog 2 teams+1)+1+1))) ≤
    (len+k+reg+48)*w
  nlinarith

/-- Reducing the team-size exponent preserves every previous large-input bound. -/
theorem admissible_smaller {n teams : ℕ} {u v : ℝ} (hn : 1 ≤ n) (huv : u ≤ v)
    (h : (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^u)) : (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^v) :=
  h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) huv))

/-- One team-size exponent accommodates arbitrary fixed code overheads in the reserved
literal and arbitrary constant multiples of the physical bit-port budget. -/
theorem exists_common_exponent (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      c*logWidth teams n^D ≤ literal α n ∧ c*block ξ n*logWidth teams n^(D+2) ≤ n := by
  let γ := (1-α/3)/2
  obtain ⟨u,hu,hp⟩ := exists_polylog_budget D (show 0 < γ by dsimp [γ]; linarith)
  obtain ⟨v,hv,hs⟩ := eventually_sorting_links (D+2) hξ
  refine ⟨min u v,lt_min hu hv,fun c => ?_⟩
  filter_upwards [hp,hs c,eventually_ge_atTop 1,
    eventually_rpow_gap (show γ < 1-α/3 by dsimp [γ]; linarith) c] with n hl hsort hn hgap
  intro teams ht bound
  have a := hl teams ht (admissible_smaller hn (min_le_left _ _) bound)
  refine ⟨?_,hsort teams ht (admissible_smaller hn (min_le_right _ _) bound)⟩
  apply Nat.le_floor
  push_cast
  exact (mul_le_mul_of_nonneg_left a (by positivity)).trans hgap

/-- Uniform geometric and input-layout facts used by the actual compiler and validator.
The literal has the exact prescribed length, and at least half is available for the
two shared geometry stripes and original private descriptions. -/
structure SiteGeometry (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
    (α ξ : ℝ) (teams n other w e : ℕ) : Prop where
  /-- Word arithmetic, global sort addresses and the exact manuscript clock fit. -/
  baseline : TeamSiteConsistency.Geometry teams n pc w (block ξ n) (width n (1/2)) (ticks ξ teams n) e
  /-- Every real processor and virtual sorter index can be decoded at input length n. -/
  dimensions : 2+e+Nat.clog 2 teams ≤ n
  /-- The widened paired read/write sorter uses words of at most n bits. -/
  widened : w+1 ≤ n
  /-- The actual comparator portion, including every Batcher layer, fits the public input. -/
  comparators : comparisonSize (Nat.clog 2 teams) e (w+1) ≤ n
  /-- Free suffix in the actual literal, after the advice bit and code. -/
  reserved : 2*freeStart P lib teams w n ≤ literal α n
  /-- Exact complete literal, including the encoded finite machine's program prefix. -/
  literalSize : entryLiteral (TeamSite.Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n) = literal α n
  /-- The initialized field order is literal, exterior, then the optional pin copy. -/
  stride : entryStride (TeamSite.Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n) other (link ξ (other+1) n) =
    2*literal α n+other*link ξ (other+1) n
  /-- All three fields together require at most three local logical blocks. -/
  localInput : 2*literal α n+other*link ξ (other+1) n ≤ 3*block ξ n
  /-- The actual per-site parser, its pin input and the interior wiring fit in n physical slots. -/
  fits : Fits P lib teams w (siteFree P lib α teams w n) other (link ξ (other+1) n) n e

/-- Choose the polynomial logarithmic word exponent before the admissible team exponent.
Every fixed RAM program then has one large-input threshold, uniform in positive team
size, number of exterior teams, all fixed pins and all actual interior assignments. -/
theorem eventually_siteGeometry (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      ∀ other : ℕ, SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1)) (sortExponent (block ξ n)) := by
  obtain ⟨ω,hω,cap⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨ω,hω,?_⟩
  intro pc reg k routines m g Q Γ inst P lib
  let len := (programPrefix (TeamSite.Processor.machine P lib)).length
  let C := 2*(len+k+reg+48) + (2*reg+700)
  filter_upwards [cap C,TeamSiteConsistency.eventually_setupGeometry hξ hsmall pc D,
    eventually_ge_atTop 1] with n hcap hgeo hn
  intro teams hr hrmax other
  let L := logWidth teams n
  let w := L^(D+1)
  let H := block ξ n
  let e := sortExponent H
  let V := H*L^(D+1+2)
  obtain ⟨prefixBound,slots⟩ := hcap teams hr hrmax
  change C*w ≤ literal α n at prefixBound
  change C*H*L^(D+1+2) ≤ n at slots
  rw [Nat.mul_assoc] at slots
  change C*V ≤ n at slots
  have geo := hgeo teams hr
  obtain ⟨hL,_,hd⟩ := log_dominates hr hn
  have hH : 0 < H := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ))
      (show 0 ≤ 1-ξ/3 by linarith)
  have hwide : L ≤ w := by
    change L ≤ L^(D+1)
    simpa only [pow_one] using Nat.pow_le_pow_right hL (show 1 ≤ D+1 by omega)
  have hPow : w ≤ L^(D+1+2) := Nat.pow_le_pow_right hL (by omega)
  have hwV : w ≤ V := hPow.trans (Nat.le_mul_of_pos_left _ hH)
  have hV : 1 ≤ V := (hL.trans hwide).trans hwV
  have hHV : H ≤ V := Nat.le_mul_of_pos_right _ (pow_pos hL _)
  have hp := freeStart_le P lib teams w n hr hn hwide
  have hpre : 2*freeStart P lib teams w n ≤ literal α n := by
    apply (Nat.mul_le_mul_left 2 hp).trans
    change 2*((len+k+reg+48)*w) ≤ _
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right w (by dsimp [C]; omega)).trans prefixBound
  let a := siteFree P lib α teams w n
  have literalEq : entryLiteral (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity teams k reg w n+1+a) = literal α n := by
    have base := freeStart_eq (r := teams) (w := w) P lib n
    unfold entryLiteral at base ⊢
    dsimp only [a,siteFree]; omega
  have strideEq : entryStride (TeamSite.Processor.machine P lib) (w+1) n
      (prefixCapacity teams k reg w n+1+a) other (link ξ (other+1) n) = 2*literal α n+other*link ξ (other+1) n := by
    simp only [entryStride,literalEq]
  have fields : 2*literal α n+other*link ξ (other+1) n ≤ 3*H := by
    simpa only [Nat.add_sub_cancel] using input_fields_le hn hξ.le horder (other+1)
  have inner : innerWidth teams reg w e (w+1) ≤ (2*reg+686)*V := by
    simpa only [w,L,V,H,e,Nat.mul_assoc] using innerWidth_bound hr hn hH reg (D+1)
  have portBound : 3*H + innerWidth teams reg w e (w+1) ≤ n := by
    refine (Nat.add_le_add (Nat.mul_le_mul_left 3 hHV) inner).trans ?_
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right V (by dsimp [C]; omega)).trans slots
  have hE : 2^e ≤ 4*H := (TeamSorting.padding_lt_twice (show 0 < 2*H by omega)).le.trans_eq (by ring)
  have ee : e ≤ 2^e := Nat.lt_two_pow_self.le
  have ddim : Nat.clog 2 teams ≤ V := (hd.trans hwide).trans hwV
  have slack : 10*V ≤ n := (Nat.mul_le_mul_right _ (by dsimp [C]; omega : 10 ≤ C)).trans slots
  change SiteGeometry P lib α ξ teams n other w e
  refine ⟨geo,by omega,by omega,?_,hpre,literalEq,strideEq,fields,?_⟩
  · have hi := (Nat.le_add_left _ _).trans portBound
    unfold innerWidth at hi
    omega
  · unfold Fits
    rw [strideEq]
    exact (Nat.add_le_add_right fields _).trans portBound

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorLoopPrivate

/-! # Physical read interval and native finite-field callback

The ordinary RAM loop passes the previous words directly to the private
interpreter. The original burst, native choices, cleanup and sign continuation
use exactly their existing bounded elementary time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Work TeamPrivateFragment
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}
variable {rs : List (WordRecord (w+1))}

/-- The actual weighted callback from the charged register bank, through each probe
and the bounded native path, back to the next RAM instruction's reset label. -/
theorem loop_private_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (TeamSite.Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    {n choices sign u} (native : Run (TeamPrivateTape.trackTable (lib j).alphabet (lib j).table)
      n (lib j).start ((lib j).initial vs) choices sign u) (fuel : ℕ) (hf : n < fuel) (suffix : List Bool) :
    let ret := FieldSelect.nativeReturn (lib j).table (lib j).alphabet.blank (weights j) fuel (lib j).start
      (TeamPrivateTape.input (lib j).alphabet.blank (lib j).digit (lib j).inputTape (TeamPrivateCall.inputBits vs)) choices
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0 +
        ((2*g+4)*(vs.length*w)+n*(3*(m*g)+2)+2*(m*g)+6) ∧
      StackRuns (replay (loopCode P lib weights)) t
        ((.clock sg (.exit (.callback (.call j addr len pc))),Fintype.equivFin F acc),TeamBurstProbe.choices vs++(choices++suffix)) s
        ((Loop.resume (Loop.times sg sign) pc,Fintype.equivFin F (acc * adjustment sign ret)),suffix) out ∧
      Ready hw H (rs++TeamBurstProbe.records start tick vs) out ∧ out ∘ TeamSite.Port.clock = s ∘ TeamSite.Port.clock := by
  intro ret
  obtain ⟨t,b,ht,burst,ready,clock⟩ := burst_run P lib weights acc sg j addr len pc h start length tick cap
    address count stamp maxBurst legal free vs hv (choices++suffix)
  let raw := TeamPrivateCall.inputBits vs
  let label := fun q : FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F =>
    (Loop.Label.privateCall (P := P) sg j pc q.1,q.2)
  have run := FieldProcessor.private_run (lib j) (weights j) raw native fuel hf acc suffix
  have path := TeamLink.replay_lift run (loopCode P lib weights) privateTape privateTape_injective label b (by
    rintro ⟨q,i⟩ hc
    cases q with
    | result sg => simp [privateCode,FieldStack.productCode,TeamPrivateCompiler.code,StackOp.returns] at hc
    | load z | run z =>
      simp only [loopCode,FieldStack.productCode,label,loopFactor,Loop.code,Macro.rows,privateCode]
      generalize TeamPrivateCompiler.code (lib j).alphabet (lib j).digit (lib j).inputTape (lib j).table (lib j).start _ = op
      cases op <;> rfl)
  rw [installStacks_eq privateTape_injective b (TeamPrivateInput.initial raw) (congrFun ready.privateInput),installPrivate] at path
  let after := Fintype.equivFin F (acc*adjustment sign ret)
  have last : StackRuns (replay (loopCode P lib weights)) 1 ((.privateCall sg j pc (.result sign),after),suffix) (clearPrivate b)
      ((Loop.resume (Loop.times sg sign) pc,after),suffix) (clearPrivate b) := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,privateFactor,StackOp.rename])
  have time := TeamPrivateCompiler.run_input_cost_le (lib j).alphabet (lib j).digit (lib j).inputTape
    (lib j).table (lib j).start raw native
  rw [show raw.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at time
  exact ⟨_,_,by omega,(burst.trans path).trans last,ready.clearPrivate,clock⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorRowIff

/-! # Native certificates for the complete signed physical processor

At a clock covering the measured row costs, an actual accepting leaf has exactly the
native bit spelling and weight. The unmasked physical consistency check also certifies
zero-weight native paths, after validating every proposed handoff and sorting bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamSiteEvents TeamContraction.Replay

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Every accepting leaf of the signed raw input is exactly a native guarded row
with the supplied incident frame, consistent memory records and the same sign. -/
theorem Context.row_iff (fuel clock : ℕ)
    (bound : ∀ j vs, vs.length ≤ X.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (time : ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
      X.cost (nativeCost w m g fuel es) es ≤ clock) (bits : List Bool) (negativeBit : Bool) :
    (bits,negativeBit) ∈ leaves (code P lib) negative clock start (StackCompiler.labeledInput Layout.input X.raw) ↔
      X.certified fuel bits (some negativeBit) :=
  X.leaf_iff_of_models (envelope := fun es => X.cost (nativeCost w m g fuel es) es) (X.forward fuel)
    (X.supply fuel bound) time bits negativeBit

/-- The terminal consistency witness includes paths whose private sign is zero.
It always reaches the actual unmasked successful sorter row. -/
theorem Context.checked_row_iff (fuel clock : ℕ)
    (bound : ∀ j vs, vs.length ≤ X.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (time : ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
      X.cost (nativeCost w m g fuel es) es ≤ clock) (bits : List Bool) (sg : Option Bool) :
    X.checkedRun clock bits sg ↔ X.certified fuel bits sg :=
  X.checked_iff_of_models (envelope := fun es => X.cost (nativeCost w m g fuel es) es) (X.forward fuel)
    (X.supply fuel bound) time bits sg

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSiteRowChecks

/-! # Identifying the installed endpoint and memory checks with team traversal

The public first frame or the shared predecessor bits determine the typed input.
The final owner tests for a halt, and every other owner compares every successor
bit. The rows used by the physical sorter begin at the same addresses and clock
offsets as the traversal's chronological rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamSite TeamSite.Processor
open TeamSiteTraversal (Reads Writes)

variable {pc reg k routines m g R r w a n e : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}
variable {S : SiteData R r reg k w a} {u : Fin (R+1)} {j : Fin r}
    {int : Wires.Edge r reg w e (w+1) → Bool} {f : Frame w reg}
    {raw data : List Bool} {address : ℕ} {X : Row.Context P lib n (Nat.clog 2 r) e w}

/-- The traversal predicate reads exactly the sender or public frame chosen by the
real local processor. At the first site this uses injectivity of the frame bits. -/
theorem ingress_eq_iff (start f : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    f.bits = ingress start int j ↔ Reads (Wires.edgeEquiv int).1 start j f := by
  by_cases first : j.val = 0
  · simp only [ingress,Reads,first,ite_true]
    exact Frame.bits_injective.eq_iff
  · simp only [ingress,Reads,first,ite_false]

/-- The actual guard for a proposed endpoint is the traversal's full frame comparison
at an interior owner and its accepting-halt test at the last owner. -/
theorem RowInstalled.guard_iff (h : RowInstalled S u j int f raw data address X) (out : Frame w reg) :
    X.guard out = true ↔ Writes (Wires.edgeEquiv int).1 j out := by
  have bound := j.isLt
  by_cases interior : j.val+1 < r
  · have later : j.val+1 ≠ r := by omega
    simp [Row.Context.guard,h.lastEq,last,later,h.outgoing,egress,Writes,interior]
  · have final : j.val+1 = r := by omega
    simp [Row.Context.guard,h.lastEq,last,final,Writes]

/-- The two real sorting lanes read the chronological probes for exactly this owner,
starting at its global input address and at the tick of the decoded predecessor. -/
theorem RowInstalled.sorted_iff (h : RowInstalled S u j int f raw data address X)
    (rows : Fin r → List Bool) (source : data = rows j)
    (offset : address = TeamTapeInputEmit.rowStart rows j) (es : List (TeamRAM.Event w)) :
    X.sorted es ↔ TeamSiteTraversal.sorted X.hw₂ X.capacity rows int j f es := by
  have eq : X.rows es = fun v => if v = Wires.primary j then
      TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart rows j) (rows j) ++
        TeamEventRecords.historySlots (f.elapsed.val+1) es else [] := by
    funext v
    simp only [Row.Context.rows,Row.Context.slots,h.primaryEq,h.initialEq,h.frameEq,source,offset,chunkSlots]
  simp only [Row.Context.sorted,TeamSiteTraversal.sorted,eq,h.primaryEq,h.secondaryEq,h.fieldsEq]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedCoefficient

/-! # The signed coefficient on the actual clocked processor rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine Filter
open TeamContraction TeamContraction.ProcessorSlots TeamTapeHandoff

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)

local notation "physical" => machine P lib mark
local notation "body" => code P lib mark
local notation "input" => Layout.input (r := reg) (k := k) (d := (m+1)*g)

/-- One length threshold works for every team, live pin, exterior and interior
assignment, private site data and installed scalar values. The true polynomial
coefficient runs the timed table on the physically constructed input. -/
theorem eventually_wired_value :
    ∀ᶠ n : ℕ in atTop, ∀ {R r w a d link e : ℕ} (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
      (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool),
      let G := wiringWith physical P S d link n e fit
      let raw := List.ofFn (G.word pin ext int u j)
      signedCount (G.word pin ext int u j) =
        TeamStack.paths body (negative P) (n^36-TeamClocked.prepSteps 25 n)
          (.site Processor.start) (TrustedClock.installed input raw) := by
  filter_upwards [physical_value P lib mark] with n sized
  intro R r w a d link e S fit u j pin ext int G raw
  let F := G.processorFields u pin ext 0 0 0
  let pad := List.replicate (n-(entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link+
    Wires.innerWidth r reg w e (w+1))) false
  let tail := List.ofFn (G.literal u j) ++ (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad
  have row := wordEqWith physical P S d link n e fit u j pin ext int 0 0 0
  have eq : raw = programPrefix physical ++ tail := by
    change raw = F.row j ++ ownerStream int j ++ pad at row
    rw [row]
    change ((((programPrefix physical ++ List.ofFn (G.literal u j)) ++ (F.exterior j).flatten) ++ F.pins j)
      ++ ownerStream int j) ++ pad = _
    simp only [tail,List.append_assoc]
  have len : (programPrefix physical ++ tail).length = n := eq ▸ List.length_ofFn
  have value := sized tail len
  rw [← eq] at value
  change signedCount (List.ofFn (G.word pin ext int u j)).get = _ at value
  simpa only [signedCount,List.ofFn_get,List.length_ofFn,List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self] using value

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketRecipe

/-! # Fixed per-selector and per-vertex packet address recipes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.BurstRAM VPVNP.RAMSerialization VPVNP.MotifBase
open DiagonalResidueRAM DiagonalTallyGather

/-- One source for a lookup digit, given before the packet placement is known. -/
inductive Reference
  | literal (b : Bool)
  | packet (offset : ℕ)
  deriving DecidableEq

/-- A literal uses one of the two shared constant words. A packet offset is relative to
the actual packet bank selected by the current team's ownership record. -/
def Reference.address (base zeroAddr oneAddr : ℕ) : Reference → ℕ
  | .literal false => zeroAddr
  | .literal true => oneAddr
  | .packet k => base+k

/-- Compact native encoding in one public word. -/
def Reference.code : Reference → ℕ
  | .literal b => b.toNat
  | .packet k => k+2

variable {n b h K s D w : ℕ}

/-- The fixed numeric argument length of every lookup for this identity. -/
noncomputable def argumentWidth (n b h K s : ℕ) : ℕ :=
  selectorWidth n K h+Nat.clog 2 (Fintype.card (Vertex (n+1)))+maximumWidth n b h K s

/-- Static relative addresses, padding and vertex digits for one finite lookup template. -/
noncomputable def recipe (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) : List Reference :=
  (List.ofFn fun j : Fin (selectorWidth n K h) => Reference.packet j.val).reverse ++
  (prefixDigits (vertexOrder _) v).map Reference.literal ++
  List.replicate (maximumWidth n b h K s-rowWidth u v b s) (.literal false) ++
  (List.ofFn fun k => Reference.packet (rowOffset u v ((bitOrder u v b s).symm k))).reverse

theorem recipe_length (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    (recipe u v b s).length = argumentWidth n b h K s := by
  have h := rowWidth_le u v b s
  simp [recipe,argumentWidth,prefixDigits]; omega

/-- Field values actually resident at the indicated physical packet base. Every
selector word has the finite radix encoding, and the reads of all supply endpoints
agree because they use the shared address for the edge. -/
structure BankAt (m : Memory w) (base : ℕ) (u : Selector n K h)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : Prop where
  /-- The common packet selector in the fixed prefix. -/
  selector : ∀ j : Fin (selectorWidth n K h), (m (base+j.val)).val =
    ((VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat
  /-- Both demand endpoint banks. -/
  demand : ∀ e j, (m (base+demandOffset n b h K e j)).val = (x e j).toNat
  /-- One supply word per directed edge. -/
  supply : ∀ e j, (m (base+supplyOffset n b h K s e j.val)).val = (z e j).toNat

/-- Local condition on the words a single owned cube vertex can actually read. Remote
ends and nonincident supply cables may occupy no initialized words on this team. -/
structure VertexAt (m : Memory w) (base : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : Prop where
  /-- The common selector is available at the owner. -/
  selector : ∀ j : Fin (selectorWidth n K h), (m (base+j.val)).val =
    ((VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat
  /-- The attached demand ends are local to the vertex. -/
  demand : ∀ e : Ends n, (if e.2 then stop e.1 else start e.1) = v → ∀ j,
    (m (base+demandOffset n b h K e j)).val = (x e j).toNat
  /-- Incident supply bits come either from the same group or the shared cut. -/
  supply : ∀ e : Edge (n+1), e.1=v ∨ head e=v → ∀ j,
    (m (base+supplyOffset n b h K s e j.val)).val = (z e j).toNat

/-- A complete physical packet bank induces every one of its local views. -/
theorem BankAt.atVertex {m : Memory w} {base : ℕ} {u : Selector n K h}
    {x : Ends n → Fin (h*b) → Bool} {z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool}
    (h : BankAt m base u x z) (v : Vertex (n+1)) : VertexAt m base u v x z :=
  ⟨h.selector,fun e _ => h.demand e,fun e _ => h.supply e⟩

/-- Concrete arguments to the table at a vertex of this physical packet. -/
def packetEntry (D b s : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    TableEntry n b h K s := ⟨u,v,packetRow D b s u v (fun i => z i.val) (fun i => x i.val)⟩

/-- Native reference words read exactly the bits of the actual packet table position. -/
theorem recipe_reads_at (m : Memory w) (base zeroAddr oneAddr : ℕ) (u : Selector n K h)
    (v : Vertex (n+1)) (x : Ends n → Fin (h*b) → Bool)
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (hb : VertexAt m base u v x z) (hzero : (m zeroAddr).val = 0) (hone : (m oneAddr).val = 1) :
    ((recipe u v b s).map fun r => (m (r.address base zeroAddr oneAddr)).val) =
      (lookupDigits (selectorOrder n K h) (vertexOrder _) (packetEntry D b s u v x z)).map Bool.toNat := by
  have lit (b : Bool) : (m ((Reference.literal b).address base zeroAddr oneAddr)).val = b.toNat := by
    cases b <;> assumption
  have selectorEq :
      (List.ofFn fun j : Fin (selectorWidth n K h) => (m (base+j.val)).val) =
        List.ofFn (fun j : Fin (selectorWidth n K h) => ((VPVNP.RAMSerialization.wordBits _
          ⟨(selectorOrder n K h u).val,(selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat) :=
    congrArg List.ofFn (funext hb.selector)
  have rowEq (k : RowBit u v b s) :
      (m (base+rowOffset u v k)).val = (rowBits u v b s (packetEntry D b s u v x z).2.2 k).toNat := by
    change _ = (rowBits u v b s (packetRow D b s u v (fun i => z i.val) (fun i => x i.val)) k).toNat
    rw [packetRow_bits (D := D) (s := s) (b := b) u v (fun i => z i.val) (fun i => x i.val) k]
    cases k with
    | inl j =>
      cases j with
      | inl j => exact hb.demand (j.1.val,false) j.1.property j.2
      | inr j => exact hb.demand (j.1.val,true) j.1.property j.2
    | inr j =>
      cases j with
      | inl j => exact hb.supply _ (.inl j.1.property) j.2
      | inr j => exact hb.supply _ (.inr j.1.property) j.2
  have atPacket (i : ℕ) : (Reference.packet i).address base zeroAddr oneAddr = base+i := rfl
  simp only [recipe,lookupDigits,packetEntry,List.map_append,List.map_reverse,List.map_ofFn,
    Function.comp_def,atPacket,List.map_replicate,lit,prefixDigits,
    VPVNP.BurstRAM.wordBits,physicalDigits,selectorEq]
  simp only [rowEq,packetEntry]
  rfl

/-- A complete bank also realizes every vertex's recipe. -/
theorem recipe_reads (m : Memory w) (base zeroAddr oneAddr : ℕ) (u : Selector n K h)
    (v : Vertex (n+1)) (x : Ends n → Fin (h*b) → Bool)
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (hb : BankAt m base u x z) (hzero : (m zeroAddr).val = 0) (hone : (m oneAddr).val = 1) :
    ((recipe u v b s).map fun r => (m (r.address base zeroAddr oneAddr)).val) =
      (lookupDigits (selectorOrder n K h) (vertexOrder _) (packetEntry D b s u v x z)).map Bool.toNat :=
  recipe_reads_at m base zeroAddr oneAddr u v x z (hb.atVertex v) hzero hone

/-- Fixed size of the row-ID directory: no lookup index exceeds this many slots. -/
theorem lookupIndex_lt (e : TableEntry n b h K s) :
    lookupIndex (selectorOrder n K h) (vertexOrder _) e < 2^argumentWidth n b h K s := by
  rw [← lookupDigits_index]
  let bs := lookupDigits (selectorOrder n K h) (vertexOrder _) e
  have hv := VPVNP.TapeWord.value_lt bs.reverse
  have hr := readDigits_reverse bs.reverse
  simp only [List.reverse_reverse,List.length_reverse] at hv hr
  have len : bs.length = argumentWidth n b h K s := by
    have h := rowWidth_le e.1 e.2.1 b s
    simp [bs,lookupDigits,prefixDigits,physicalDigits,argumentWidth,selectorWidth]; omega
  rw [← hr,len] at hv
  exact hv

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRowClock

/-! # Clock of the owned group-row traversal

A team tests all ordered symbol pairs. Each owned first symbol selects its
role in the unordered row; a team owning both distinct symbols has two roles.
Packets and singleton bits charge their original padded widths to that first
symbol. Its weight in the public assignment therefore bounds the local work.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset

variable {n d : ℕ}

/-- Number of physical packets in an unordered symbol row. -/
def packetCount (blocks : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  Fintype.card {p : Packet n d blocks // itemRow i (.inl p : Item n d blocks 0) = Sym2.mk u v}

/-- Number of singleton bits in an unordered row, counting all actual orientations. -/
def singleCount (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  Fintype.card {z : SingleSlot n d blocks width // itemRow i (.inr z) = Sym2.mk u v}

/-- Raw packet wires and singleton bits processed in this role. -/
def rowRaw (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  packetCount blocks i u v*(2^n*width) + singleCount blocks width i u v

private theorem fiber_charge {T : Type*} [Fintype T] (row : T → Sym2 (Fin d))
    (u : Fin d) (width : ℕ) :
    (∑ v : Fin d, Fintype.card {z : T // row z = Sym2.mk u v}*width) =
      ∑ z : T, if u ∈ row z then width else 0 := by
  classical
  have per (v : Fin d) :
      Fintype.card {z : T // row z = Sym2.mk u v}*width =
        ∑ z : T, if row z = Sym2.mk u v then width else 0 := by
    rw [← sum_filter, Fintype.card_subtype]
    simp
  simp_rw [per]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases hit : u ∈ row z
  · obtain ⟨t,ht⟩ := Sym2.mem_iff_exists.mp hit
    have he (v : Fin d) : row z = Sym2.mk u v ↔ t = v := ht ▸ (Sym2.mkEmbedding u).injective.eq_iff
    simp [he,hit]
  · have miss (v : Fin d) : row z ≠ Sym2.mk u v := fun h => hit (Sym2.mem_iff_exists.mpr ⟨v,h⟩)
    simp [miss,hit]

/-- Summing over partners counts each physical item once for this endpoint
symbol, even when both endpoints of a singleton have the same symbol. -/
theorem sum_rowRaw (blocks width : ℕ) (i : Fin (n+1)) (u : Fin d) :
    (∑ v, rowRaw blocks width i u v) = groupRaw (blocks*width) i u := by
  simp only [rowRaw,packetCount,singleCount,sum_add_distrib]
  rw [fiber_charge (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks 0))]
  have hs := fiber_charge (fun z : SingleSlot n d blocks width => itemRow i (.inr z)) u 1
  simp only [mul_one] at hs
  rw [hs]
  rw [← item_raw_eq_groupRaw (blocks := blocks) (width := width) i u]
  apply congrArg₂ Nat.add
  all_goals
    apply sum_congr rfl
    intro z _
    simp only [itemRow]
  all_goals split_ifs <;> rfl

/-- Total raw volume assigned to the given team. -/
def ownedRaw (owner : Fin d → ℕ) (team S : ℕ) (i : Fin (n+1)) :=
  ∑ u : Fin d, if owner u = team then groupRaw S i u else 0

/-- Actual ordered outer-loop clock with a fixed per-position owner test.
The accepted callback receives the owned endpoint first. -/
def teamClock (owner : Fin d → ℕ) (team overhead : ℕ) (cost : Fin d → Fin d → ℕ) :=
  ∑ u : Fin d, ∑ v : Fin d, (overhead + if owner u = team then cost u v else 0)

/-- Sum a fixed candidate allowance over the actual square traversal. Only the
owned first symbols contribute a term for their raw wires. -/
theorem teamClock_le_rows (blocks width : ℕ) (i : Fin (n+1)) (owner : Fin d → ℕ)
    (team overhead rowProbe bit : ℕ) (cost : Fin d → Fin d → ℕ)
    (row : ∀ u v, cost u v ≤ rowProbe + bit*rowRaw blocks width i u v) :
    teamClock owner team overhead cost ≤ d*d*(overhead+rowProbe) + bit*ownedRaw owner team (blocks*width) i := by
  have localBound (u : Fin d) :
      (∑ v, (overhead + if owner u = team then cost u v else 0)) ≤
        d*(overhead+rowProbe) + bit*(if owner u = team then groupRaw (blocks*width) i u else 0) := by
    by_cases owned : owner u = team
    · simp only [owned,ite_true]
      calc
        _ ≤ ∑ v : Fin d, ((overhead+rowProbe) + bit*rowRaw blocks width i u v) :=
          sum_le_sum fun v _ => by have := row u v; omega
        _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_rowRaw]; simp
    · simp [owned,Nat.mul_add]
  calc
    _ ≤ ∑ u : Fin d, (d*(overhead+rowProbe) + bit*(if owner u = team then groupRaw (blocks*width) i u else 0)) :=
      sum_le_sum fun u _ => localBound u
    _ = _ := by
      rw [sum_add_distrib]
      simp only [ownedRaw,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Finset.mul_sum]
      ring

/-- Aggregate bound for the filtered traversal, with per-row candidate preparation
and variable work charged only to the raw volume of the symbols the team owns. -/
theorem teamClock_le (blocks width : ℕ) (i : Fin (n+1)) (owner : Fin d → ℕ)
    (team overhead probe bit : ℕ) (cost : Fin d → Fin d → ℕ)
    (row : ∀ u v, cost u v ≤ probe*(d^(n+1))^2 + bit*rowRaw blocks width i u v) :
    teamClock owner team overhead cost ≤
      (overhead+probe)*(d^(n+1))^4 + bit*ownedRaw owner team (blocks*width) i := by
  let Z := d^(n+1)
  have hd : d ≤ Z := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hsq : d*d ≤ Z^2 := by simpa only [pow_two] using Nat.mul_le_mul hd hd
  have h4 : d*d ≤ Z^4 := hsq.trans (by
    rw [show Z^4 = (Z^2)^2 by ring]
    exact Nat.le_self_pow (by decide) _)
  apply (teamClock_le_rows blocks width i owner team overhead _ bit cost row).trans
  apply Nat.add_le_add_right
  have b1 := Nat.mul_le_mul_right overhead h4
  have b2 := Nat.mul_le_mul_right probe (Nat.mul_le_mul_right (Z^2) hsq)
  rw [show Z^2*Z^2 = Z^4 by ring] at b2
  change d*d*(overhead+probe*Z^2) ≤ (overhead+probe)*Z^4
  rw [Nat.mul_add,show d*d*(probe*Z^2) = d*d*Z^2*probe by ring,
    Nat.add_mul,Nat.mul_comm overhead,Nat.mul_comm probe]
  exact Nat.add_le_add b1 b2

/-- Each ordered symbol position fixes one coordinate of each endpoint label.
Its two tails have only `d^(2n)` candidates, so the total candidate volume is exactly `Z²`. -/
theorem teamClock_le_sq (blocks width : ℕ) (i : Fin (n+1)) (owner : Fin d → ℕ)
    (team overhead probe bit : ℕ) (cost : Fin d → Fin d → ℕ)
    (row : ∀ u v, cost u v ≤ probe*(d^n)^2 + bit*rowRaw blocks width i u v) :
    teamClock owner team overhead cost ≤
      (overhead+probe)*(d^(n+1))^2 + bit*ownedRaw owner team (blocks*width) i := by
  apply (teamClock_le_rows blocks width i owner team overhead _ bit cost row).trans
  apply Nat.add_le_add_right
  have hd : d ≤ d^(n+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have eq : d*d*(probe*(d^n)^2) = probe*(d^(n+1))^2 := by rw [pow_succ]; ring
  rw [Nat.mul_add,eq,Nat.add_mul]
  apply Nat.add_le_add_right
  rw [Nat.mul_comm overhead,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hd)

private theorem loads_owned (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) (j : Fin (r+1)) :
    TeamNative.loads r ws k j =
      ∑ i ∈ range k, if TeamNative.owner r ws i = j then ws i else 0 := by
  induction k with
  | zero => simp [TeamNative.loads]
  | succ k ih =>
    rw [sum_range_succ]
    by_cases hit : TeamNative.owner r ws k = j
    · subst j
      simp only [TeamNative.owner,TeamNative.loads,Function.update_self,ite_true] at ih ⊢
      rw [ih]
    · have miss : j ≠ firstMinimum (TeamNative.loads r ws k) := Ne.symm hit
      simp [TeamNative.loads,miss,ih,hit]

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- The scaled team word is exactly the sum over its stored owner fiber. -/
theorem stored_team_eq (result : GroupWeights.ScheduleResult l teams orig mem) (team : Fin (teams.r+1)) :
    mem (teams.totals+team.val) =
      ∑ u : Fin l.groups, if mem (teams.owners+u.val) = team.val then mem (l.weights+u.val) else 0 := by
  rw [result.totals, loads_owned, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro u _
  simp only [result.owners u.val u.isLt, result.weights u.val u.isLt, Fin.val_inj]

/-- The scanned raw volume on the actual native owner fiber is bounded by
the stored scaled team weight, which includes one unit for each raw wire. -/
theorem ownedRaw_le_stored (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) :
    ownedRaw (fun u : Fin l.groups => mem (teams.owners+u.val)) team.val (blocks*(h*b)) D.1 ≤ mem (teams.totals+team.val) := by
  rw [stored_team_eq result team]
  apply sum_le_sum
  intro u _
  by_cases hit : mem (teams.owners+u.val) = team.val
  · simp only [hit,ite_true,result.weights u.val u.isLt,image.weight_eq,TeamNative.scaledWeight]
    omega
  · simp only [hit,ite_false,le_refl]

/-- Applying the genuine per-team exterior bound yields a clock controlled
by the fourth power of the label count and by `X₀`. -/
theorem teamClock_le_exterior (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (X overhead probe bit : ℕ) (cost : Fin l.groups → Fin l.groups → ℕ)
    (row : ∀ u v, cost u v ≤ probe*(l.groups^(n+1))^2 + bit*rowRaw blocks (h*b) D.1 u v)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    teamClock (fun u => mem (teams.owners+u.val)) team.val overhead cost ≤
      (overhead+probe)*(l.groups^(n+1))^4 + bit*(1000000*X/256) := by
  have hw := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).2 cap
  exact (teamClock_le blocks (h*b) D.1 _ team.val overhead probe bit cost row).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((ownedRaw_le_stored result image team).trans hw)) _)

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end
