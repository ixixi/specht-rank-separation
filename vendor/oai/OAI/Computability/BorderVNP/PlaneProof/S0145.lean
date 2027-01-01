module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0132
public import OAI.Computability.BorderVNP.PlaneProof.S0135
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0133
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import Mathlib.Data.Nat.ModEq

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicEndpoint

/-!
# Batched lookup of the two old sites of each cable

In a shortening epoch the public cable row contains its width and the two
site addresses. The public site row stores its local position, tile address,
and pointer to its private table. A single sort-and-scan circuit reads both
endpoint records for all cables, using the stable row numbers as table keys.
The cost counts public record bits and is independent of cable widths and
private table lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Fields of a public site record: the local-position tag, the coordinates
of its deck address, and its public table pointer. -/
abbrev SiteBit (tagBits coordinates addressBits pointerBits : ℕ) :=
  Fin tagBits ⊕ ((Fin coordinates × Fin addressBits) ⊕ Fin pointerBits)

/-- Public site payloads and cable rows in stable name order. Each cable
holds a width, source address (true), and destination address (false). -/
abbrev Inputs (FieldBit : Type*) (sites cables k w : ℕ) :=
  (Fin sites × FieldBit) ⊕ (Fin cables × (Fin w ⊕ (Bool × Fin k)))

/-- Joined endpoint records, retaining the original public arrays. -/
abbrev Outputs (FieldBit : Type*) (sites cables k w : ℕ) :=
  Inputs FieldBit sites cables k w ⊕ ((Fin cables × Bool) × FieldBit)

variable {FieldBit : Type*} {sites cables k w : ℕ}

/-- Decoded big-endian address at one end of a public cable row. -/
def address (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool) : ℕ :=
  value (fun j => x (.inr (row, .inr (source,j))))

private noncomputable def table [Fintype FieldBit] (row : Fin sites) (j : Fin (Fintype.card FieldBit)) :
    Expr (Inputs FieldBit sites cables k w) :=
  .input (.inl (row,(Fintype.equivFin FieldBit).symm j))

private def request (q : Fin cables × Bool) (j : Fin k) : Expr (Inputs FieldBit sites cables k w) :=
  .input (.inr (q.1, .inr (q.2,j)))

/-- Join the dynamic source and target addresses of all cables against
the site array in one shared Boolean network. -/
noncomputable def join (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    Frame (Inputs FieldBit sites cables k w) (Outputs FieldBit sites cables k w) :=
  ((PackedLookup.lookup (layout (Fin sites) (Fin cables × Bool)) (Fin.castLEEmb fit)
    table request).select (fun qj : (Fin cables × Bool) × FieldBit =>
      (qj.1,Fintype.equivFin FieldBit qj.2))).withInput

/-- Every public input row is still accessible after the join. -/
theorem join_input [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (j : Inputs FieldBit sites cables k w) :
    (join FieldBit w fit).eval x (.inl j) = x j := Frame.withInput_eval_inl _ _ _

/-- Every bit of a valid source or target record agrees with the addressed
site's public data, even for repeated endpoint requests. -/
theorem join_bits [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool)
    (site : Fin sites) (valid : address x row source = site.val) (j : FieldBit) :
    (join FieldBit w fit).eval x (.inr ((row,source),j)) = x (.inl (site,j)) := by
  rw [join, Frame.withInput_eval_inr, Frame.select_eval]
  have result := PackedLookup.lookup_bits (layout (Fin sites) (Fin cables × Bool))
    (Fin.castLEEmb fit) table request x (row,source) site valid (Fintype.equivFin FieldBit j)
  simpa only [table, Equiv.symm_apply_apply, StatementCircuit.Expr.eval] using result

/-- Gate bound with one physical lane per site or endpoint request up to
binary padding, and cubic overhead in address, row, and ordinal lengths. -/
theorem join_size (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    (join (cables := cables) FieldBit w fit).size ≤
      300 * (sites + 2*cables + 1) *
        (Nat.clog 2 (sites + 2*cables) + k + Fintype.card FieldBit + 1)^3 := by
  let Q := Fin cables × Bool
  let b := PackedDeckScore.batchBits (Fin sites) Q
  have hb : b = Nat.clog 2 (sites+2*cables) := by
    simp [b, Q, PackedDeckScore.batchBits, Nat.mul_comm]
  have pad : 2^b ≤ 2*(sites+2*cables+1) := by
    by_cases hp : 0 < sites+2*cables
    · have := PackedHistogram.layout_size (Fin sites) Q (by simpa [Q, Nat.mul_comm] using hp)
      rw [hb]
      simp only [Q, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm cables] at this
      omega
    · have hz : sites+2*cables = 0 := Nat.eq_zero_of_not_pos hp
      simp [hb, hz]
  have base : (join (cables := cables) FieldBit w fit).size ≤
      PackedDeckScore.queryCost b k (Fintype.card FieldBit) := by
    rw [join, Frame.withInput_size, Frame.select_size]
    simpa only [PackedLookup.lookup, PackedDeckScore.queryCost, b, PackedDeckScore.batchBits, Nat.mul_one] using
      queries_size (layout (Fin sites) Q) (fun i => PackedHistogram.fixed (Fin.castLEEmb fit i))
        (table (FieldBit := FieldBit) (cables := cables) (k := k) (w := w)) request 1 le_rfl
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  calc
    _ ≤ 2^b * (150*(b+k+Fintype.card FieldBit+1)^3) := base.trans (PackedDeckScore.queryCost_le ..)
    _ ≤ (2*(sites+2*cables+1)) * (150*(b+k+Fintype.card FieldBit+1)^3) := Nat.mul_le_mul_right _ pad
    _ = _ := by rw [hb]; ring

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPhysical

/-! # Physical correctness of the compiled seed bank

The public output words of the bank compiler are the names, endpoints and
widths of the actual cables entering the next combining step. Their address
bounds come directly from the rectangular capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening StaticRows CombiningStep SeedIntervals

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : Crossing.PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- Look up the column of a bank cable in the actual sewn network. -/
noncomputable def physical (a : A) (u : TemplateEdge e) : Column → ℕ :=
  let L := (output e p bin perm positive first q).layout
  let edge : L.Edge := .inr (.inr ⟨a,u⟩)
  let sites := siteRows e p oldSite seed
  fun c => match c with
    | .row => (outputRows e p bin perm positive first q oldEdge seed edge).val
    | .source => (sites (L.src edge)).val
    | .destination => (sites (L.dst edge)).val
    | .width => L.width edge

/-- The arithmetic formulas agree with the fields of the actual branch for every cable. -/
theorem read_physical (a : A) (u : TemplateEdge e) (c : Column) :
    read e (fun s => (seed s).val) nSites nEdges a u
      (fun f => f.elim (blocks p.layout bin perm m a) (q a).val) c =
    physical e p bin perm positive first q oldSite oldEdge seed a u c := by
  have hf := bank_fields e p bin perm positive first q a u
  cases c with
  | row => exact (bankRow e p bin perm oldEdge seed a u).symm
  | source =>
    change _ = (siteRows e p oldSite seed _).val
    rw [hf.1]
    exact (siteRow_seed e p oldSite seed a _).symm
  | destination =>
    change _ = (siteRows e p oldSite seed _).val
    rw [hf.2.1]
    exact (siteRow_seed e p oldSite seed a _).symm
  | width => exact hf.2.2.symm

/-- A single Boolean frame implements all the physical bank cable rows on every
accepted histogram branch. Word fit is expressed in terms of the physical capacities
and the actual branch cable widths. -/
theorem exists_physicalFrame {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w))
    (siteFits : siteCapacity e nSites nSeeds ≤ 2^w)
    (edgeFits : edgeCapacity e nEdges nSeeds ≤ 2^w) :
    ∃ f : Frame σ (A × TemplateEdge e × Column × Fin w),
      f.size ≤ source.size + 1 + Fintype.card A *
        (4 * (∑ u : TemplateEdge e, nodeBudget e u) * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (q : Counts e p bin perm),
        (∀ a i, value (fun j => source.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
        (∀ a u, physical e p bin perm positive first q oldSite oldEdge seed a u .width < 2^w) →
        ∀ a u c, value (fun j => f.eval x (a,u,c,j)) =
          physical e p bin perm positive first q oldSite oldEdge seed a u c := by
  obtain ⟨f,hs,hf⟩ := exists_bankFrame e (fun s => (seed s).val) nSites nEdges w source
  refine ⟨f,hs,fun x q hx hwidth a u c => ?_⟩
  have hcolumns : read e (fun s => (seed s).val) nSites nEdges a u
        (fun i => value (fun j => source.eval x (a,i,j))) c =
      physical e p bin perm positive first q oldSite oldEdge seed a u c := by
    rw [funext (hx a)]
    exact read_physical e p bin perm positive first q oldSite oldEdge seed a u c
  have hfit : physical e p bin perm positive first q oldSite oldEdge seed a u c < 2^w := by
    cases c with
    | row => exact (outputRows e p bin perm positive first q oldEdge seed _).isLt.trans_le edgeFits
    | source | destination => exact (siteRows e p oldSite seed _).isLt.trans_le siteFits
    | width => exact hwidth a u
  exact (hf x a u c (hcolumns.trans_lt hfit)).trans hcolumns

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryBudgetFamily

/-! # Singly exponential coefficient and exponent bounds suffice for short matrix entries

The available hypotheses are on binary sizes of the field cardinality, extraction power,
chart radius and interval. They yield polynomial query and guess lengths, gate count and
serialized advice length simultaneously in the manuscript's size parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueEntryField

/-- If the coefficient field embeds in the interpolation field, both basis dimensions
and the modulus fit the one interpolation-field bit bound. -/
theorem field_dimensions {p D d : ℕ} [Fact p.Prime] {E K : Type*} [Field E] [Field K]
    [Fintype E] [Fintype K] [Algebra (ZMod p) E] [Algebra (ZMod p) K] (φ : E →+* K)
    (B₀ : Module.Basis (Fin D) (ZMod p) E) (B : Module.Basis (Fin d) (ZMod p) K) :
    D ≤ Nat.clog 2 (Fintype.card K) ∧ d ≤ Nat.clog 2 (Fintype.card K) ∧ p ≤ Fintype.card K := by
  have hk := Nat.le_pow_clog Nat.one_lt_two (Fintype.card K)
  have he := (Fintype.card_le_of_injective φ φ.injective).trans hk
  exact ⟨(dimensions_le B₀ he).1,(dimensions_le B hk).1,by
    simpa only [ZMod.card] using Fintype.card_le_of_injective _ (algebraMap (ZMod p) K).injective⟩

private theorem size_pred_le_clog (n : ℕ) : (n-1).size ≤ Nat.clog 2 n := by
  apply Nat.size_le.mpr
  have := Nat.le_pow_clog Nat.one_lt_two n
  have : 0 < 2^Nat.clog 2 n := by positivity
  omega

/-- Under the paper's dimension and logarithmic cardinality/radius bounds all four
entry resources are polynomially bounded in the original index. Here `card` is the
interpolation field's cardinality, so `(card-1-1).size` is the width of the Fermat
exponent used by the circuit for the inverse of a nonzero grid element. -/
theorem polynomiallyBounded_paperResources {h charts s q H width card D d p labels m : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hc : PolynomiallyBounded charts) (hs : PolynomiallyBounded s)
    (hq : PolynomiallyBounded fun n => Nat.clog 2 (q n))
    (hH : PolynomiallyBounded fun n => Nat.clog 2 (H n))
    (hwidth : PolynomiallyBounded fun n => Nat.clog 2 (width n))
    (hf : PolynomiallyBounded fun n => Nat.clog 2 (card n))
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m)
    (hfield : ∀ n, D n ≤ Nat.clog 2 (card n) ∧ d n ≤ Nat.clog 2 (card n) ∧ p n ≤ card n) :
    let idx := fun n => ResidueIndex.workWidth (q n) (H n) (width n)
    let b := fun n => Nat.clog 2 (p n)
    let w := fun n => b n + 1
    let dag := fun n => gadgetBudget (charts n) (h n) (s n) (q n - 1).size (card n - 1 - 1).size
      (idx n) (labels n) (m n)
    let gates := fun n => jointBudget (h n) (idx n) (D n) (d n) (w n) (labels n) (m n) (dag n)
    let u := fun n => queryWidth (h n) (idx n) (D n) (labels n) (m n)
    let v := fun n => guessWidth (h n) (d n) (w n) (b n)
    PolynomiallyBounded u ∧ PolynomiallyBounded v ∧ PolynomiallyBounded gates ∧
      PolynomiallyBounded fun n => adviceBits (u n) (v n) (gates n) := by
  have hi := ResidueIndex.polynomiallyBounded_workWidth hq hH hwidth
  have hb := hf.of_le (fun n => Nat.clog_mono_right 2 (hfield n).2.2)
  have hw := hb.add (.const 1)
  have hD := hf.of_le fun n => (hfield n).1
  have hd := hf.of_le fun n => (hfield n).2.1
  have hqbits := hq.of_le fun n => size_pred_le_clog (q n)
  have hfbits := hf.of_le fun n => (Nat.size_le_size (show card n-1-1 ≤ card n-1 by omega)).trans
    (size_pred_le_clog (card n))
  have hdag := polynomiallyBounded_gadgetBudget hc hh hs hqbits hfbits hi hL hm
  have hgate := polynomiallyBounded_jointBudget hh hi hD hd hw hL hm hdag
  have hu := polynomiallyBounded_queryWidth hh hi hD hL hm
  have hv := polynomiallyBounded_guessWidth hh hd hw hb
  exact ⟨hu,hv,hgate,polynomiallyBounded_adviceBits hu hv hgate⟩

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketFinishCount

/-! # Computing a packed descriptor's burst length in fixed-width registers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM

private theorem length_pack_split {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    (CompactFrame.pack w xs).length = xs.length / w + xs.length / w + 1 +
      (if xs.length % w < w - xs.length % w then 0 else 1) := by
  rw [CompactFrame.length_pack, show 2 * xs.length + 1 + w - 1 = xs.length + xs.length + w by omega,
    Nat.add_div_right _ hw]
  have rem := Nat.mod_lt xs.length hw
  by_cases carry : xs.length % w < w - xs.length % w
  · rw [ite_eq_left carry, Nat.add_div_eq_of_add_mod_lt (by omega : xs.length % w + xs.length % w < w)]
  · rw [ite_eq_right carry, Nat.add_div_eq_of_le_mod_add_mod (by omega : w ≤ xs.length % w + xs.length % w) hw]

/-- Count the framed words by doubling the quotient of the payload length and comparing
the remainder with its complement. The full framed bit length need never fit in a register. -/
def countBurst : Code := .block [.constant 1 1, .binary .div 15 4 2, .binary .mod 16 4 2,
  .binary .sub 17 2 16, .binary .add 15 15 15, .binary .add 15 15 1,
  .ifLt 16 17 .nop (.binary .add 15 15 1)]

/-- The native counter returns the packed length while preserving the burst base and memory.
Only the final length must fit, even if twice the original bit length overflows. -/
theorem countBurst_run {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (payload : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (length : readings s 4 = payload.length)
    (fit : (CompactFrame.pack w payload).length < 2^w) :
    BoundedRun pub macros countBurst s m 9 (fun z =>
      z.reg 15 = (CompactFrame.pack w payload).length ∧ z.reg 5 = readings s 5 ∧ z.mem = readings m) := by
  rw [length_pack_split hw] at fit ⊢
  have one := Nat.one_lt_two_pow hw.ne'
  have rem := Nat.mod_lt payload.length hw
  by_cases carry : payload.length % w < w - payload.length % w <;>
    simp only [carry, ↓reduceIte, Nat.add_zero] at fit ⊢
  all_goals
    have safe : countBurst.fixedSafe w (readings pub) (.ofWords s m) := by
      simp (config := {decide := true}) [countBurst, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, NatState.ofWords, length, width, carry]
      omega
    apply (countBurst.runFixed pub macros s m safe).mono le_rfl
    rintro _ rfl
    simp (config := {decide := true}) [countBurst, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, length, width, carry]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end
