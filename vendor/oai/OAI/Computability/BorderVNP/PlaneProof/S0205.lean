module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0179
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.BorderVNP.PlaneProof.S0138
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0057
public import OAI.Computability.BorderVNP.PlaneProof.S0197
public import OAI.Computability.BorderVNP.PlaneProof.S0134
public import OAI.Computability.BorderVNP.PlaneProof.S0175
public import OAI.Computability.BorderVNP.PlaneProof.S0093
public import OAI.Computability.BorderVNP.PlaneProof.S0188

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenFramedPublicPlacement

/-!
# The sampled canonical placements implement the finite iteration pattern

The motion table is indexed by the permutation and Hecke words. The seed
table is indexed by the relative class and its bin. Neither table depends
on the output level, the number of input records, or the deck post-shift.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions CombiningStep
open scoped Classical

variable {D n : ℕ} {S : Type} [Fintype S] (r : S → ℝ) {η : ℝ}
    (C : ∀ s, BinChart D (relativeWindow (Cube D)) (r s) η)

/-- Finite public pattern for one round of actual frame and canonical-bin motions. -/
noncomputable def publicPattern (n : ℕ) : Catalog.Pattern (Cube D) D := by
  let e := Fintype.equivFin ((s : S) × Fin (C s).bins)
  exact samplePattern (Cube D) D n _ (fun k => (C (e.symm k).1).seed (e.symm k).2)

/-- The canonical public motion number of a permutation and its component words. -/
noncomputable def publicMoveCode (n : ℕ) :
    (Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) ≃ Fin (publicPattern r C n).moves :=
  sampleNames (Cube D) n

/-- The motion at this number acts by the selected sample’s permutation. -/
theorem publicMoveCode_perm (u : Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) :
    (publicPattern r C n).perm (publicMoveCode r C n u) = u.1 := by
  exact congrArg Prod.fst ((sampleNames (Cube D) n).symm_apply_apply u)

/-- Its component matrices are exactly the words used in the sampled histogram. -/
theorem publicMoveCode_matrix (u : Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) :
    (publicPattern r C n).matrix (publicMoveCode r C n u) = wordMatrix u.2 := by
  exact congrArg (fun v => wordMatrix v.2) ((sampleNames (Cube D) n).symm_apply_apply u)

/-- The relative public seed name, with the absolute deck name removed. -/
noncomputable def seedCode (n : ℕ) {T : Type} (a : CanonicalPlacement.Address r C T) :
    Fin (publicPattern r C n).bins := Fintype.equivFin _ a.2

/-- The enumerated chart table is the canonical seed at this actual bin. -/
theorem publicPattern_chart {T : Type} (a : CanonicalPlacement.Address r C T) :
    (publicPattern r C n).chart (seedCode r C n a) = CanonicalPlacement.chart r C a := by
  let e := Fintype.equivFin ((s : S) × Fin (C s).bins)
  change (C (e.symm (e a.2)).1).seed (e.symm (e a.2)).2 = (C a.2.1).seed a.2.2
  rw [e.symm_apply_apply]

variable {copies d m : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} [Field K]
    (input : Fin copies → Pack D P bits K)
    (data : (parallelPacks input).layout.Edge → Option
      (CanonicalPlacement.Segment (Cube D → Deck (d+1)) S (relativeWindow (Cube D))))
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1+2*n))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- Produce the public placement certificate needed by the catalog recursion, for any
physical placement built from the checked sampled sites and canonical seed projections. -/
noncomputable def publicPlacementForBin (bin : (parallelPacks input).layout.Edge →
    Option (CanonicalPlacement.Address r C (Cube D → Deck (d+1)))) (initial : Finset (HyperbolicHost (Cube D)))
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlift : ∀ i v, productProjection (d+1+2*n) (lifts i v) = sites i v)
    (hcatalog : ∀ i v, Catalog.normalize (lifts i v) ∈ initial)
    (g : Placement (m := m) (parallelPacks input) bin
      (CanonicalPlacement.perm r C) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart r C)
    (hproject : g.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern r C n) initial (parallelPacks input)
      bin (CanonicalPlacement.perm r C) d g := by
  exact
    { copyMotion := fun v => publicMoveCode r C n ((ω v.1).1,(ω v.1).2.1)
      oldLift := fun v => lifts v.1 v.2
      oldDeck := fun v => deckRep (ω v.1).2.2
      oldType := fun v => hcatalog v.1 v.2
      moved := fun v => by
        rw [hold]; change sampleMove (ω v.1) (sites v.1 v.2) = _
        rw [← hlift v.1 v.2]
        rw [publicMoveCode_perm,publicMoveCode_matrix]
        exact sampleMove_projection (ω v.1) (lifts v.1 v.2)
      code := seedCode r C n
      chartEq := fun a => hchart ▸ (publicPattern_chart r C a).symm
      deck := fun a => deckRep a.1
      projects := fun a z => by rw [hproject]; rfl }

/-- Produce the public placement certificate needed by the catalog recursion, for any
physical placement built from the checked sampled sites and canonical seed projections. -/
noncomputable def publicPlacement (initial : Finset (HyperbolicHost (Cube D)))
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlift : ∀ i v, productProjection (d+1+2*n) (lifts i v) = sites i v)
    (hcatalog : ∀ i v, Catalog.normalize (lifts i v) ∈ initial)
    (g : Placement (m := m) (parallelPacks input) (CanonicalPlacement.bin r C (parallelPacks input) data)
      (CanonicalPlacement.perm r C) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart r C)
    (hproject : g.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern r C n) initial (parallelPacks input)
      (CanonicalPlacement.bin r C (parallelPacks input) data) (CanonicalPlacement.perm r C) d g :=
  publicPlacementForBin r C input sites ω _ initial lifts hlift hcatalog g hold hchart hproject

/-- An actual quotient site always has a lift. -/
theorem exists_site_lift {I : Type*} (d : ℕ) (x : SurfaceHost I d) :
    ∃ z : HyperbolicHost I, productProjection d z = x := by
  let z : HyperbolicHost I := WithLp.toLp 2 fun i => (x i).out
  refine ⟨z,?_⟩
  ext1 i
  exact Quotient.out_eq (x i)

/-- An input site's relative membership supplies the lifted membership used by
`publicPlacement`, for a single simultaneous choice on all retained sites. -/
theorem exists_catalog_site_lifts {I V : Type*} (d : ℕ)
    (initial : Finset (HyperbolicHost I)) (x : V → SurfaceHost I (d+1))
    (h : ∀ v, Catalog.relative d (x v) ∈ initial) :
    ∃ z : V → HyperbolicHost I, (∀ v, productProjection (d+1) (z v) = x v) ∧
      ∀ v, Catalog.normalize (z v) ∈ initial := by
  choose z hz using fun v => exists_site_lift (d+1) (x v)
  exact ⟨z,hz,fun v => by rw [← Catalog.relative_projection d,hz]; exact h v⟩

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckPackRunData

/-! # Numerical invariants of a running physical pack bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open PackedDeckCandidate

/-- Actual input count for a candidate of one pack. -/
def tableCount {B : Type*} {q l m w K : ℕ} (z : PackTables B q l m w K → Bool)
    (i : Fin K) (j : Fin m) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun s => z (i,j,b,g,s)

/-- Count at a physical tile after the indicated number of circuit steps. -/
noncomputable def bankAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (r : ℕ) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun s => priorAt step z r (.inl (b,g,s))

/-- Cleared numerator of the running mean bank read from its actual circuit wires. -/
noncomputable def storedAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (r : ℕ) (b : B) : ℕ :=
  ParseBatchSort.value fun s => priorAt step z r (.inr (b,s))

/-- Sum of unconditional means of all packs already processed. -/
noncomputable def baseAt {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ)
    (z : PackTables B q l m w K → Bool) : ℕ → B → ℚ
  | 0, _ => 0
  | r+1, b => baseAt prob z r b + if hr : r < K then
      PackedDeckMean.mean prob (tableCount z ⟨r,hr⟩) b 1 else 0

theorem baseAt_succ {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ)
    (z : PackTables B q l m w K → Bool) (i : Fin K) (b : B) :
    baseAt prob z (i.val+1) b = baseAt prob z i.val b + PackedDeckMean.mean prob (tableCount z i) b 1 := by
  simp [baseAt,i.isLt]

/-- A convex average of counts bounded by H is bounded by H, even after
the independent uniform deck posttranslation. -/
theorem packMean_le {B J G : Type*} [Fintype J] [Fintype G] [Group G] (prob : J → ℚ)
    (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1) (C : J → B → G → ℕ) (H : ℕ)
    (hc : ∀ j b g, C j b g ≤ H) (b : B) (x : G) : PackedDeckMean.mean prob C b x ≤ H := by
  rw [PackedDeckMean.mean_eq]
  calc
    _ ≤ ∑ j, prob j * H := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (show (0:ℚ) < Fintype.card G by exact_mod_cast Fintype.card_pos)).mpr (by
        have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hc j b g)
        have h' : ∑ g, C j b g ≤ H * Fintype.card G := by simpa [mul_comm] using h
        exact_mod_cast h')) (hn j)
    _ = H := by rw [← Finset.sum_mul,hs,one_mul]

/-- The cumulative rational mean is bounded by the number of processed
packs times the per-cell input bound. -/
theorem baseAt_le {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j)
    (hs : ∑ j, prob j = 1) (z : PackTables B q l m w K → Bool) (H : ℕ)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H) (r : ℕ) (b : B) :
    baseAt prob z r b ≤ (r:ℚ)*H := by
  induction r with
  | zero => simp [baseAt]
  | succ r ih =>
    have h : (if hr : r < K then PackedDeckMean.mean prob (tableCount z ⟨r,hr⟩) b 1 else 0) ≤ H := by
      split
      · exact packMean_le prob hn hs _ H (hc _) b 1
      · positivity
    simpa [baseAt,add_mul] using add_le_add ih h

private theorem value_false (w : ℕ) : ParseBatchSort.value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [ParseBatchSort.value] using ih

@[simp] theorem bankAt_zero {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (b : B) (g : Fin q → Deck l) :
    bankAt step z 0 b g = 0 := value_false w

@[simp] theorem storedAt_zero {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (b : B) : storedAt step z 0 b = 0 := value_false w

/-- Reading the count and mean banks of the next circuit stage is exactly
reading the new count and numerator ports of this stage. -/
theorem nextBank_eq {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) :
    (∀ b g, bankAt step z (i.val+1) b g = ParseBatchSort.value (fun s => stateAt step z i (.inr (b,g,s)))) ∧
    (∀ b, storedAt step z (i.val+1) b =
      meanNumerator (fun a => stateAt step z i (.inl (.inl (.inl (.inl a))))) b) := by
  constructor <;> intros <;> simp [bankAt,storedAt,priorAt_succ,meanNumerator,nextPriorPin]

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryInputSize

/-! # Physical length of the sparse program supplied to a private cell

The cell's local load controls its static syntax mass. A polynomial bound on numeric
fields contributes just one factor of the binary width of the global input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Generator

/-- Quantitative one-copy description and report bounds at local load scale `M`. -/
structure Directory.StaticBounds (D : Directory) (A M : ℕ) : Prop where
  /-- Wiring and profile descriptors. -/
  records : D.recordMass ≤ A*(M+1)^2
  /-- One-copy box table dimensions for one static sweep. -/
  boxes : D.boxMass ≤ A*(M+1)
  /-- Total binary digits reported for all gadget positions. -/
  digits : D.reportWidth ≤ A*(M+1)^2
  /-- Number of subtotal scans, one per reported position. -/
  reports : D.reportedCounts.length ≤ A*(M+1)

/-- A coefficient independent of the cell size absorbs the additional scans and their
binary-digit comparisons. -/
def directoryMassCoefficient (A : ℕ) : ℕ := A^2 + 2004*A + 1010

/-- Static syntax mass grows quadratically with the physical local load. -/
theorem Directory.program_mass_quadratic (D : Directory) (p : ℕ) {A M : ℕ} (h : D.StaticBounds A M) :
    (D.program p).mass ≤ directoryMassCoefficient A*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have ha : A*X ≤ A*X^2 := Nat.mul_le_mul_left A hX2
  obtain ⟨hr,hb,hw,hn⟩ := h
  apply (D.program_mass_le p).trans
  unfold Directory.gadgetMass
  calc
    _ ≤ A*X^2 + A*X + ((A*X+1)*(A*X) + 1000*(A*X^2+A*X+1)) + 10 := by
      gcongr
    _ ≤ _ := by
      change _ ≤ directoryMassCoefficient A*X^2
      unfold directoryMassCoefficient
      nlinarith only [ha,hX,hX2,Nat.zero_le (A*X^2)]

/-- Length of the actual framed command stream from an arbitrary polynomial upper bound
on its source fields. The numerical exponent enters only the constant coefficient. -/
theorem Directory.program_serialized_length_le (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (h : D.StaticBounds A M) (hf : D.CompactFields p U) (hu : U ≤ B*(n+2)^j) :
    (serialized 8 (D.program p)).length ≤
      (16^4*64^9 * directoryMassCoefficient A * ((10000*(B+2)^3).size+3*j+3)) *
        (M+1)^2 * (n.size+1) := by
  let s := D.program p
  have hp : 1 ≤ (n+2)^j := Nat.one_le_pow _ _ (by omega)
  have hu' : U+2 ≤ (B+2)*(n+2)^j := by rw [Nat.add_mul]; omega
  have hfield : s.field ≤ (10000*(B+2)^3)*(n+2)^(3*j) := by
    apply (D.program_field_le p hf).trans
    calc 10000*(U+2)^3 ≤ 10000*((B+2)*(n+2)^j)^3 := by gcongr
         _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm j 3]; ring
  have hsize := size_of_polynomial_field hfield
  have hlex : s.lexical ≤ 2 := D.program_lexical_le p
  have hdigits : 1+s.field.size+s.lexical ≤ ((10000*(B+2)^3).size+3*j+3)*(n.size+1) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at hsize ⊢
    omega
  apply (serialized_length 8 3 s (D.program_fitsDepth p)).trans
  calc
    _ ≤ (16^4*64^9)*(directoryMassCoefficient A*(M+1)^2)*
          (((10000*(B+2)^3).size+3*j+3)*(n.size+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (D.program_mass_quadratic p h)) hdigits
    _ = _ := by ring

/-- The cubic field scale from local and external loads gives one logarithmic factor
in the global length, uniformly over all cells and all private-wire counts. -/
theorem uniform_program_input_size (A : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n M E p : ℕ, ∀ D : Directory, M ≤ n → E ≤ n →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      (D.program p).mass ≤ C*(M+1)^2 ∧
      (serialized 8 (D.program p)).length ≤ C*(M+1)^2*(n.size+1) := by
  let C := 16^4*64^9 * directoryMassCoefficient A * ((10000*((32:ℕ)+2)^3).size+3*3+3)
  refine ⟨C+directoryMassCoefficient A+1, by omega, ?_⟩
  intro n M E p D hM hE hs hf
  have hn : M+E+1 ≤ 2*(n+2) := by omega
  have hu : 4*(M+E+1)^3 ≤ 32*(n+2)^3 := by
    apply (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn 3)).trans
    rw [mul_pow]; omega
  exact ⟨(D.program_mass_quadratic p hs).trans (Nat.mul_le_mul_right _ (by omega)),
    (D.program_serialized_length_le p hs hf hu).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show C ≤ C+directoryMassCoefficient A+1 by omega)))⟩

end CellSparse

namespace RoutingISA.CompactMachine

open CellSparse CellMacro.Generator CellDispatch

/-- The exact seeded input retains a linear additive charge for external bits. -/
theorem CellInput.serialized_size_le (c : CellInput) {A M U B j n : ℕ}
    (hs : c.directory.StaticBounds A M) (hf : c.directory.CompactFields c.privateWires U)
    (hu : U ≤ B*(n+2)^j) :
    (serialized 8 c.stmt).length ≤ 12*c.external.length +
      (16^4*64^9 * directoryMassCoefficient A * ((10000*(B+2)^3).size+3*j+3)) *
        (M+1)^2 * (n.size+1) := by
  rw [CellInput.stmt,serialized_withExternal,List.length_append,length_externalRecords]
  exact Nat.add_le_add_left (c.directory.program_serialized_length_le _ hs hf hu) _

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryLiteralLoops

/-! # Literal loop trip counts in the full sparse directory

Copy, lane, flag and term multiplicities are stored in the generator as binary
literals. Runtime arithmetic in reads and conditional guards does not affect
the upper bound on visits arising from loop trip counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem loopLit (n : ℕ) {s : Stmt} (h : s.LiteralLoops) :
    (Stmt.loop (.lit n) s).LiteralLoops := ⟨⟨n,rfl⟩,h⟩

private theorem seqMap {α : Type*} (l : List α) (s : α → Stmt) (h : ∀ a, (s a).LiteralLoops) :
    (sequence (l.map s)).LiteralLoops := by
  apply sequence_literalLoops
  intro t ht
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  exact h a

/-- The flag-block machinery contributes only the two literal trip counts. -/
theorem localFlags_literalLoops (n : ℕ) {s : Stmt} (hs : s.LiteralLoops) : (localFlags n s).LiteralLoops :=
  ⟨loopLit n trivial, hs, loopLit n ⟨trivial,trivial,trivial⟩⟩

private theorem initLit (base cap : ℕ) : (Prefix.initGen base cap).LiteralLoops :=
  loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩

private theorem stepLit (base cap : ℕ) (i : NatExpr) (m : Term) : (Prefix.stepGen base cap i m).LiteralLoops :=
  loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩

private theorem generatorLit (base copies cap : ℕ) (m : NatExpr → Term) :
    (Prefix.generator base copies cap m).LiteralLoops :=
  ⟨initLit _ _,loopLit _ (stepLit ..)⟩

/-- All loops in a public profile checker repeat a literal number of times. -/
theorem Profile.profileGen_literalLoops (base off c : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (rs : List Route) :
    (Profile.profileGen base off c s w hist rs).LiteralLoops :=
  ⟨loopLit _ (Term.guard_literalLoops _),
    seqMap _ _ (fun _ => ⟨generatorLit .., Term.guard_literalLoops _⟩),
    seqMap _ _ (fun _ => ⟨Term.guard_literalLoops _,loopLit _ (loopLit _ (loopLit _ (Term.guard_literalLoops _)))⟩)⟩

private theorem recordLit (boxes : List (List Factor)) (r : Record) : (recordGuard boxes r).LiteralLoops := by
  cases r with
  | zero _ _ _ | equal _ _ _ _ => exact loopLit _ (loopLit _ (Term.guard_literalLoops _))
  | profile _ _ _ _ _ => exact localFlags_literalLoops _ (Profile.profileGen_literalLoops ..)
  | box _ _ _ _ => exact Term.guard_literalLoops _

/-- A box traversal adds one literal-bound loop per descriptor and sequences
the repeated one-copy factor actions without any data-dependent trip counts. -/
theorem sweep_literalLoops (body : FactorBody) (bs : List BoxBlock) (start : ℕ)
    (hb : ∀ f j off i, (body f j off i).LiteralLoops) : (sweep body bs start).LiteralLoops := by
  induction bs generalizing start with
  | nil => trivial
  | cons b bs ih => exact ⟨loopLit _ (seqMap _ _ (fun _ => hb ..)), ih _⟩

private theorem gadgetLit (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).LiteralLoops := by
  apply localFlags_literalLoops
  exact ⟨initLit .., sweep_literalLoops _ _ _ (fun _ _ _ _ => stepLit ..),
    loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩⟩

/-- Every loop in the actual sparse generator, including all box scans and
both branches of each count check, has a literal repetition count. -/
theorem Directory.program_literalLoops (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).LiteralLoops :=
  ⟨loopLit _ trivial, seqMap _ _ (recordLit D.boxes),
    sweep_literalLoops _ _ _ (fun _ _ _ _ => ⟨Term.guard_literalLoops _,Term.emit_literalLoops _ _,trivial⟩),
    sweep_literalLoops _ _ _ (fun _ _ _ _ => Term.guard_literalLoops _),
    seqMap _ _ (fun z => gadgetLit D z.2 z.1)⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankProfileFactor

/-! # The sewn physical factors at an origin and a terminal

Each seed reads selectors and feeders on its actual named bank cables.
Its input word is the true concatenation of its clipped hooks in the sewn
assignment. These observations identify the factors of the combining step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)
private noncomputable abbrev J := blocks p.layout bin perm m a
private noncomputable abbrev part := partition p.layout bin perm m
private noncomputable abbrev B := bundle p.layout bin perm m positive a
variable (y : (G e p bin perm positive first q).Assignment)

/-- The actual hook assignment at this seed, in the two-ended cut-port representation. -/
noncomputable def cuts := (part p bin perm (m := m)).inputs (fun z => y (.inl z)) a

/-- The physical selector blocks on a sewn spoke. -/
noncomputable def selectors (t : Fin D × Bool) :
    Fin (J p bin perm (m := m) a) → Fin (Nat.clog 2 e.count) → Fin 2 :=
  Profile.spokeBlocks (y (.inr (.inr ⟨a,.inl t⟩)))

/-- The compacted physical blocks on a feeder for one term at this terminal. -/
def feederBlocks (t : Fin D × Bool) (u : Fin e.count) : Fin ((q a).val u) → Fin m → Bool :=
  Profile.blocks (y (.inr (.inr ⟨a,.inr (.inl (u,t))⟩)))

private theorem parallel_read {D : ℕ} {P A : Type} {bits : P → ℕ} {R : Type*} [Fintype A]
    {N : Network D P bits} (t : AddressPartition N A)
    (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
    (T : ∀ a, (G a).Tables R)
    (z : (t.parallel G).Assignment) (h : Ports (N.cutWidths t.selected)) (a : A) (v : (G a).Site) :
    (t.parallel G).read (t.parallelTables G T) z h ⟨a,v⟩ =
      (G a).read (T a) (fun u => z ⟨a,u⟩) (t.inputs h a) v := by
  apply congrArg (T a v _)
  funext u
  rcases u with ⟨u | u, hu⟩ <;> rfl

private theorem seed_read (x : Ports bits) (v : TemplateSite e) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,v⟩) =
      (e.profile (J p bin perm (m := m) a) (q a).val).read
        (e.profileTables (J p bin perm (m := m) a) (q a).val first)
        (fun z => y (.inr (.inr ⟨a,z⟩))) ((B p bin perm (m := m) positive a).gather
          (cuts e p bin perm positive first q a y)) v := by
  let j := blocks p.layout bin perm m
  let t := partition p.layout bin perm m
  let bundles := bundle p.layout bin perm m positive
  let src := pieces (m := m) p bin perm
  let tables := seedTables e j (p := src) t bundles first q
  let H := seedNetwork e j (p := src) t bundles q
  let z : (t.parallel H).Assignment := fun u => y (.inr (.inr u))
  let h : Ports (src.layout.cutWidths t.selected) := fun u => y (.inl u)
  change (t.parallel H).read (t.parallelTables H tables) z h ⟨a,v⟩ = _
  trans (H a).read (tables a) (fun u => z ⟨a,u⟩) (t.inputs h a) v
  · exact parallel_read t H tables z h a v
  · rfl

/-- The actual sewn table at the origin is exactly its selector/histogram indicator. -/
theorem origin_factor (x : Ports bits) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,.inl ()⟩) =
      if Profile.originTest first (q a).val (selectors e p bin perm positive first q a y) then 1 else 0 := by
  rw [seed_read]
  rfl

/-- The physical terminal factor reads precisely the selector, compact feeder
blocks and gathered actual hook assignment of this terminal. -/
theorem terminal_factor (x : Ports bits) (t : Fin D × Bool) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,.inr (.inl t)⟩) =
      if Profile.terminalTest (q a).val (selectors e p bin perm positive first q a y t)
        (feederBlocks e p bin perm positive first q a y t)
        ((B p bin perm (m := m) positive a).gather (cuts e p bin perm positive first q a y) t) then 1 else 0 := by
  rw [seed_read]
  rfl

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBoxTags

/-! # Exact paid-entry tags at a physical sewn site

The tagged polynomial-ring round carries an occurrence of the gadget label
of each selected one-copy matrix address. This is the same address that the
merged sparse box reports, irrespective of the value after specialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open Diagonal.CellEntries
open scoped Classical

variable {D m : ℕ} [NeZero D] {E : Type*} [Field E] (e : PaidIdentity E D m)
    {P : Type*} {bits : P → ℕ} {Param Gadget : Type*} (src : Pack D P bits (Entry Param Gadget))
    (field : src.layout.Tables E) {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : src.layout.Edge → Bool) (first : Fin D × Bool)
    (q : ProfileCounts e (blocks src.layout bin perm m))

/-- The true factor in the tagged combining step at this paid site is the product of
the gadget events at the actual addresses reported by the sparse-box directory. -/
theorem tagged_read (position : e.Entry → Gadget) (s : A) (a : Fin e.count) (v : (e.net a).Site)
    (y : (roundTags src bin perm e position positive first q).layout.Assignment) (ports : Ports bits) :
    let p : Pack D P bits E := ⟨src.layout,field⟩
    let out := roundTags src bin perm e position positive first q
    out.layout.read out.table y ports (site e p bin perm positive first q s a v) =
      ∏ i : Fin ((q s).val a), gadget (Param := Param) (position (PaidBox.selectedEntry e a v (q s).val
        (profileWires e p bin perm positive first q s y) i)) := rfl

/-- Expanding the paid-site observation list never toggles the assignment sign. -/
theorem observed_sign {n : ℕ} (ids : Fin n → ℕ) :
    ((List.ofFn fun i => (false,some (ids i))).map Prod.fst).foldl Bool.xor false = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.ofFn_succ,List.map_cons,List.foldl_cons,Bool.xor_self] using ih (fun i => ids i.succ)

private theorem observed_ids {n : ℕ} (ids : Fin n → ℕ) :
    (List.ofFn fun i => (false,some (ids i))).filterMap Prod.snd = List.ofFn ids := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ,ih]

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0057 (count_ofFn_sum) in
/-- The natural-ID tally of the actual sparse gadget events is the gadget component
of the tagged product at each original position. An injective numbering permits the
paid entries to be merged with other kinds of gadgets in the shared count namespace. -/
theorem observed_count {Param Gadget : Type*} {n : ℕ} (pos : Fin n → Gadget) (number : Gadget ↪ ℕ)
    (g : Gadget) :
    ((List.ofFn fun i => (false,some (number (pos i)))).filterMap Prod.snd).count (number g) =
      (counters (∏ i, gadget (Param := Param) (pos i))).2 g := by
  classical
  rw [observed_ids, count_ofFn_sum, counters_prod (fun i => gadget (Param := Param) (pos i))
    (fun _ => WithZero.coe_ne_zero), counters_passed, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [gadget,counters_passed,Finsupp.single_apply,number.injective.eq_iff]

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSegmentFrame

/-!
# Boolean circuits for recovering segment tags from ordered site rows

The input gives the two site tags in one-hot form and their canonical product
tile words. The circuit extracts a fixed low window in each coordinate, then
reads a finite table on the two tags and two low residues. No circuit evaluates
a distance or a real-coordinate chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog AddressCircuit StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

/-- One endpoint's normalized site index and product deck address. -/
abbrev FieldBit (Site I : Type*) (l : ℕ) := Site ⊕ I × Slots (width l)

/-- Two public endpoint rows in the stable cable orientation. -/
def pairInput {Site I : Type*} [DecidableEq Site] (l : ℕ) (a b : Site) (x y : I → Deck l) :
    Bool × FieldBit Site I l → Bool := fun z =>
  if z.1 then z.2.elim (fun u => decide (u=a)) (fun i => deckWires l (x i.1) i.2)
  else z.2.elim (fun u => decide (u=b)) (fun i => deckWires l (y i.1) i.2)

private def jointTag {Site I : Type*} (l : ℕ) (u : Site × Site) :
    Expr (Bool × FieldBit Site I l) :=
  .and (.input (true,.inl u.1)) (.input (false,.inl u.2))

/-- A depth-polynomial row circuit reads an arbitrary fixed finite table on
the ordered site tags and their relative low deck displacement. -/
theorem pairLookup_frames {Site I Out : Type*} [Fintype Site] [DecidableEq Site]
    [Fintype I] [Fintype Out] (k : ℕ) :
    ∃ C e, ∀ l (hk : k ≤ l) (read : Site → Site → (I → Deck k) → Out → Bool),
      ∃ f : Frame (Bool × FieldBit Site I l) Out, f.size ≤ C*(l+1)^e ∧ ∀ a b x y,
        f.eval (pairInput l a b x y) = read a b fun i => deckReduction hk ((x i)⁻¹ * y i) := by
  let q := Fintype.card (Bool × I)
  let enum : Fin q ≃ Bool × I := (Fintype.equivFin _).symm
  obtain ⟨P,e,hP⟩ := productMetadataFrames (T := Site × Site) (I := Out) q k
  refine ⟨3*Fintype.card (Site × Site)+P,e,?_⟩
  intro l hk read
  let table (v : Site × Site) (s : Fin q → Deck k) :=
    read v.1 v.2 fun i => (s (enum.symm (true,i)))⁻¹ * s (enum.symm (false,i))
  obtain ⟨get,hsize,heval⟩ := hP l hk table
  let tag : Frame (Bool × FieldBit Site I l) (Site × Site) :=
    (Frame.initial id).step (jointTag l)
  let addr : Frame (Bool × FieldBit Site I l) (Fin q × Slots (width l)) :=
    Frame.initial fun i => ((enum i.1).1,.inr ((enum i.1).2,i.2))
  let joint := Crossing.parallelFrame tag addr
  refine ⟨get.subst joint,?_,?_⟩
  · have ht := Frame.step_size_le (Frame.initial id) (jointTag (I := I) (Site := Site) l) 3 fun _ => le_rfl
    have hs : joint.size ≤ 3*Fintype.card (Site × Site) := by
      simpa [joint,tag,addr,mul_comm] using ht
    rw [Frame.subst_size]
    have one : 1 ≤ (l+1)^e := Nat.one_le_pow _ _ (by omega)
    exact (Nat.add_le_add hs hsize).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (3*Fintype.card (Site × Site)) one) _)
  · intro a b x y
    let s (i : Fin q) := if (enum i).1 then x (enum i).2 else y (enum i).2
    have hj : joint.eval (pairInput l a b x y) = metadataInput l (a,b) s := by
      funext z
      cases z with
      | inl u =>
        simp [joint,tag,Frame.step_eval,jointTag,Expr.eval,pairInput,metadataInput,Prod.ext_iff]
      | inr u =>
        rw [show joint = Crossing.parallelFrame tag addr from rfl,Crossing.parallelFrame_eval_inr]
        change addr.eval (pairInput l a b x y) u = deckWires l (s u.1) u.2
        cases hc : (enum u.1).1 <;> simp [addr,pairInput,s,hc]
    funext j
    rw [Frame.subst_eval,hj,heval]
    simp [table,s]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Physical site row in the finite catalog and deck-wire representation. -/
noncomputable def siteBits {d : ℕ} (x : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S) :
    FieldBit (↥S) (Cube D) (d+1) → Bool :=
  Sum.elim (fun u => decide (u=(⟨relative d x,hx⟩ : ↥S)))
    (fun z => deckWires (d+1) (productAddress d x z.1) z.2)

/-- Exactly the two wiresets obtained by following an old cable's source and destination IDs. -/
noncomputable def endpointBits {d : ℕ} (x y : SurfaceHost (Cube D) (d+1))
    (hx : relative d x ∈ S) (hy : relative d y ∈ S) : Bool × FieldBit (↥S) (Cube D) (d+1) → Bool :=
  pairInput (d+1) (⟨relative d x,hx⟩ : ↥S) ⟨relative d y,hy⟩ (productAddress d x) (productAddress d y)

/-- The output row has no tag for a coincident cable and has precisely one
distance-realizing catalog tag for every positive-length short cable. -/
def TypeRow (d : ℕ) (f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types) : Prop :=
  (∀ (x : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S),
    f.eval (endpointBits x x hx hx) = fun _ => false) ∧
  ∀ (x y : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S) (hy : relative d y ∈ S),
    x ≠ y → dist x y ≤ 2*h → ∃ t : B.types, Realizes x y t.val.ends ∧
      f.eval (endpointBits x y hx hy) = fun u => decide (u=t)

/-- A shared depth-polynomial circuit reads both endpoint records, including
zero-length cables that must contribute zero to the population. -/
theorem totalTypeRow_frames :
    ∃ k C e, ∀ d, k ≤ d+1 → ∃ f, f.size ≤ C*(d+2)^e ∧ TypeRow B d f := by
  obtain ⟨k,valid⟩ := exists_total_lookup_level B
  obtain ⟨C,e,frames⟩ := pairLookup_frames (Site := ↥S) (I := Cube D) (Out := ↥B.types) k
  refine ⟨k,C,e,?_⟩
  intro d hk
  let read (a b : ↥S) (disp : Cube D → Deck k) (t : B.types) := decide (lookup B k (a.val,b.val,disp) = some t)
  obtain ⟨f,hs,hf⟩ := frames (d+1) hk read
  refine ⟨f,hs,?_,?_⟩
  · intro x hx
    rw [endpointBits,hf]
    funext u
    change decide (lookup B k (endpointKey hk x x) = some u) = false
    simp [(valid hk).1 x]
  intro x y hx hy hn hxy
  obtain ⟨t,ht,hr⟩ := (valid hk).2 x y hx hy hn hxy
  refine ⟨t,hr,?_⟩
  rw [endpointBits,hf]
  funext u
  change decide (lookup B k (endpointKey hk x y) = some u) = decide (u=t)
  simp [ht,eq_comm]

/-- The tag recovery circuit supplies a genuine catalog realization of every
active ordered cable from the two words obtained by the public endpoint join. -/
theorem geometricLookup_frames :
    ∃ k C e, ∀ d, k ≤ d+1 → ∃ f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types,
      f.size ≤ C*(d+2)^e ∧ ∀ (x y : SurfaceHost (Cube D) (d+1))
      (hx : relative d x ∈ S) (hy : relative d y ∈ S), x ≠ y → dist x y ≤ 2*h →
      ∃ t : B.types, Realizes x y t.val.ends ∧ f.eval (endpointBits x y hx hy) = fun u => decide (u=t) := by
  obtain ⟨k,C,e,frames⟩ := totalTypeRow_frames B
  refine ⟨k,C,e,?_⟩
  intro d hd
  obtain ⟨f,hf,he⟩ := frames d hd
  exact ⟨f,hf,he.2⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewPhysicalVolume

/-! # Physical partner-rank cables in Proposition 7.2

At one initial site of one team, the ordered intervals for the actual
processor and skipped partner rank use at most four public cable records
and at most one block of bit incidences. After the epochs, each exterior
bit contributes at most one unit of intercell width regardless of which
cells received its two ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical


variable {R r : ℕ} (literal stride link g : ℕ)

/-- Positive intervals add at most four public exterior descriptors per site and copy. -/
theorem physical_ends_per_block (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (u : Fin (R+1)) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (fieldStart (r := r) literal stride link) g link =>
      fieldBlock literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  exact ends_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg small u s

/-- The sum of the widths of all exterior ends at one site fits its real block. -/
theorem physical_width_per_block (fits : R*link ≤ stride) (hg : 0 < g) (u : Fin (R+1)) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (fieldStart (r := r) literal stride link) g link //
      fieldBlock literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  exact width_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg u s

/-- Counting both ends of each physical exterior bit gives exactly the per-team
link incidence summed over the teams. -/
theorem twice_physical_width :
    2 * (∑ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link, pieceWidth _ _ c) =
      (R+1)*(r*R*link) := by
  have h := Fintype.card_congr (endpointEquiv R)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  rw [sum_pieceWidth,Fintype.card_prod,Fintype.card_fin]
  calc
    2 * (Fintype.card (Routing.Block (R+1)) * r * link) =
      (2 * Fintype.card (Routing.Block (R+1))) * r * link := by ring
    _ = _ := by rw [h]; ring

variable {D : ℕ} {P Free : Type} {N : Network D P (fun _ => 1)}
variable (B : Bundle N Free (Pieces (fieldStart (R := R) (r := r) literal stride link) g link)
    (pieceWidth _ _))

/-- Exact bound on the two kinds of exterior cable records at a concrete initial
block, even when the endpoint carrying the corresponding fine input is renamed. -/
theorem Bundle.physical_endRecords (block : N.Site → Fin (R+1) × ℕ)
    (stored : ∀ c a, block (B.endpoint c a) = fieldBlock literal stride link g c a)
    (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link) (u : Fin (R+1)) (s : ℕ)
    (expanded : Bool) :
    B.endRecords expanded (fun v => block v = (u,s)) ≤ 4 + if expanded then g else 0 := by
  let A := Bool × Pieces (fieldStart (R := R) (r := r) literal stride link) g link
  let pred (x : A) := fieldBlock literal stride link g x.2 x.1 = (u,s)
  have he : B.endRecords expanded (fun v => block v = (u,s)) =
      ∑ x : {x : A // pred x}, recordCost expanded (pieceWidth _ _ x.val.2) := by
    unfold Bundle.endRecords testedWidth
    simp only [stored]
    rw [← sum_filter]
    apply sum_subtype (p := pred)
    intro x
    simp only [mem_filter,mem_univ,true_and,pred]
  have hc := physical_ends_per_block (r := r) literal stride link g fits hg small u s
  have hw := physical_width_per_block (r := r) literal stride link g fits hg u s
  rw [he]
  have hn : Fintype.card {x : A // pred x} ≤ 4 := by simpa only [Fintype.card_subtype] using hc
  cases expanded
  · change (∑ _ : {x : A // pred x}, (1 : ℕ)) ≤ 4 + 0
    simpa only [sum_const,card_univ,nsmul_one,Nat.cast_id,Nat.add_zero] using hn
  · change (∑ x : {x : A // pred x}, (1 + pieceWidth _ _ x.val.2)) ≤ 4 + g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_one,Nat.cast_id]
    exact Nat.add_le_add hn hw

/-- When the shortened internal cables fit the normalized budget and each team's
physical exterior incidence fits `X₀`, all intercell cables fit the bound of
Proposition 7.2(i). -/
theorem Bundle.physical_intercell_le {C : Type*} (cell : N.Site → C) (X₀ : ℕ)
    (inside : intercellWidth N cell ≤ (R+1)*X₀) (exterior : r*R*link ≤ X₀) :
    intercellWidth B.layout cell ≤ 2*(R+1)*X₀ := by
  have h := twice_physical_width (R := R) (r := r) literal stride link g
  have hb := Nat.mul_le_mul_left (R+1) exterior
  have hi := B.intercell_le cell
  rw [show 2*(R+1)*X₀ = 2*((R+1)*X₀) by ring]
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueStagedRates

/-!
# One uniform bound on the actual staged residue-entry circuit

The binary power cutoff is the one proved on the nonsingular branch.
The advised circuit is chosen before either live pin, the monomial tally,
the coefficient tally and the guess path. Its cost includes physical input
bits, guess bits, Boolean gates, delivered binary literals and native ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open Branch ResidueBox ResidueEntryInput ResidueEntryBudget ResidueIndex
open DiagonalResidueRAM VPVNP

/-- The staged native reader of Lemma 10.1, with one absolute polynomial
resource bound simultaneously over all finite fields, charts and later inputs.
The same preselected Cartier power is used throughout. -/
theorem uniform_staged_reader :
    ∃ A C : ℕ, ∀ {E J : Type*} [Field E] [Fintype E] [Fintype J]
      (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E] {D h : ℕ}
      (B : Module.Basis (Fin D) (ZMod p) E) (g : Fin h → MvPolynomial (Option (Fin h)) E)
      (gadgets : J → E) (q L size m tally word M : ℕ) (hq : 0 < q),
      let S := ∑ i, (g i).totalDegree
      let H := radius L S
      let width := (q-1)*S
      let pin := M+6
      h ≤ M → L ≤ 2^M → S ≤ 2^M → Fintype.card E ≤ 2^M →
      size ≤ M → Fintype.card J ≤ M → m ≤ M → tally ≤ M → word ≤ M →
      q ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 →
      (∀ i, circuitSize (g i) ≤ size) →
      ∃ (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin), ∃ N ≤ Fintype.card E*(width+1),
      ∃ d ≤ Nat.clog 2 N, ∃ k,
        let x : ReaderSizes := ⟨h,size,Fintype.card J,m,pin,tally,D,d,word,p,q,H,width,N⟩
        x.stagedCharge k ≤ A*(M+1)^C ∧ ∃ circuit,
          StagedEntries (Guess (Fin h) d (Nat.clog 2 p+1) (Nat.clog 2 p))
            B q H hq hβ hH g gadgets m tally (k := k) circuit := by
  obtain ⟨a,c,select⟩ := uniform_reader_charge
  have bound := (PolynomiallyBounded.const a).mul
    ((polynomiallyBounded_gridBits.add (PolynomiallyBounded.const 1)).pow c)
  obtain ⟨A,C,hAC⟩ := bound.exists_global_bound
  refine ⟨A,C,?_⟩
  intro E J _ _ _ p _ _ _ D h B g gadgets q L size m tally word M hq S H width pin
    hh hL hS hE hsize hlabels hm ht hw hpower hg
  have hD := (ResidueEntryField.dimensions_le B hE).1
  obtain ⟨hβ,hH,-⟩ := chart_bit_bounds (N := 0) hh hL hS hE hD hpower (Nat.zero_le _)
  obtain ⟨N,hN,_,d,_,hd,hp,k,hk,circuit,entry⟩ :=
    exists_staged_over_base B q H size m tally hq hβ hH g hg gadgets
  let x : ReaderSizes := ⟨h,size,Fintype.card J,m,pin,tally,D,d,word,p,q,H,width,N⟩
  have hgate : k ≤ x.boardGates := by
    simpa only [ReaderSizes.boardGates, ReaderSizes.namedBits, ReaderSizes.guessBits,
      queryWidth, guessWidth, x, input_card, Fintype.card_option, Fintype.card_fin] using hk
  obtain ⟨_,_,hqbits,hHbits,hwidth,hNbits,_⟩ := chart_bit_bounds hh hL hS hE hD hpower hN
  have hpin : pin ≤ gridBits M := by dsimp only [pin,gridBits]; omega
  have hM : M ≤ gridBits M := (Nat.le_add_right M 6).trans hpin
  have hn {a} (ha : Nat.clog 2 a ≤ gridBits M) : a ≤ 2^gridBits M :=
    (Nat.le_pow_clog (by decide) a).trans (Nat.pow_le_pow_right (by decide) ha)
  have hq' : Nat.clog 2 q ≤ gridBits M := hqbits.trans (by unfold gridBits; omega)
  have hcharge := select x (gridBits M) (hh.trans hM) (hsize.trans hM) (hlabels.trans hM)
    (hm.trans hM) hpin (ht.trans hM) (hD.trans hM) (hd.trans hNbits) (hw.trans hM)
    (hp.trans (hn hNbits)) (hn hq') (hn hHbits) (hn hwidth) (hn hNbits)
  exact ⟨hβ,hH,N,hN,d,hd,k,(stagedCharge_le hgate).trans (hcharge.trans (hAC M)),circuit,entry⟩

end ResidueRates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMPathSum

/-! # The finite signed sum of staged residue traces used by the enclosing evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
variable (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
variable (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
variable (hframe : packFrame pub mem dense start (6+3*k+u))
variable (hbits : DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map BurstRAM.wordBits))
variable (hsrc : ∀ i, mem (src i) = wordBit w (x i))

/-- The witness equivalence on physical staged memory, preserving one path
for each accepting bit assignment. -/
noncomputable def stagedWitnessEquiv :
    {y : Fin v → Bool // c.eval (Sum.elim x y) = true} ≃ StagedPaths pub mac s mem := by
  classical
  let h := prepare_runs pub mac s mem base start dense src c x L hpub hframe hbits hsrc
  let z := h.choose
  let mz := h.choose_spec.choose
  have hr := h.choose_spec.choose_spec
  have prep : Runs pub mac prepare s mem hr.1.choose z mz := hr.1.choose_spec.1
  have hf : (frame base (start+6) c).fits w := ⟨L.valuation.trans (Nat.le_add_right _ _),by
    change start+6+3*k < _; have := L.packed; omega⟩
  exact (witnessEquiv pub mac base (start+6) c x z mz hf hr.2.1 hr.2.2.1 hr.2.2.2).trans (prefixEquiv prep)

include L hpub hframe hbits hsrc in
/-- All native event histories, including the prefix, form a finite type.
This statement applies even when the verifier has no accepting witnesses. -/
theorem staged_finite : Finite (StagedPaths pub mac s mem) := by
  exact Finite.of_equiv {y : Fin v → Bool // c.eval (Sum.elim x y) = true}
    (stagedWitnessEquiv pub mac s mem base start dense src c x L hpub hframe hbits hsrc)

/-- Signed contribution of a chronological trace. -/
def signedWeight (es : List (TeamRAM.Event w)) : ℤ :=
  (es.map fun e => e.sign.value).prod

/-- A checked positive trace contributes one, including for an empty sequence. -/
theorem TraceOK.signedWeight {es : List (TeamRAM.Event w)} {bs : List Bool} {n : ℕ}
    (h : TraceOK es bs n) : signedWeight es = 1 := by
  have he : ∀ e ∈ es, e.sign = .plus := h.2.2
  unfold DiagonalResidueRAM.signedWeight
  clear h
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [List.map_cons,List.prod_cons,he a (by simp)]
    exact (one_mul _).trans (ih (fun e he' => he e (by simp [he'])))

include L hpub hframe hbits hsrc in
/-- The signed sum over all actual staged native paths is their cardinality.
The enclosing team may choose its own equivalent finite enumeration. -/
theorem staged_signed_sum [Fintype (StagedPaths pub mac s mem)] :
    (∑ path : StagedPaths pub mac s mem, signedWeight path.val) = (Nat.card (StagedPaths pub mac s mem) : ℤ) := by
  have one (z : StagedPaths pub mac s mem) : signedWeight z.val = 1 := by
    obtain ⟨_,_,h⟩ := staged_trace pub mac s mem base start dense src c x L hpub hframe hbits hsrc z
    exact h.signedWeight
  simp [one,Nat.card_eq_fintype_card]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySiteOffsets

/-! # Stable source ordinals for the public parts of a sparse cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box boxPart)

variable {C : ℕ} {S Orig : Type}

/-- A source ordinal accompanied by its cell tag and count of preceding local words.
The inverse stable sorting permutation sends this ordinal to the corresponding offset
in the cell's compact word interval. -/
structure Position (raw : List (Fin C × ℕ)) (c : Fin C) (prior : ℕ) where
  /-- Global ordinal in the unsorted public stream. -/
  ordinal : Fin raw.length
  /-- The row is routed to the stated cell. -/
  owner : raw[ordinal.val].1 = c
  /-- Earlier words of this cell count its local offset. -/
  rank : (select c (raw.take ordinal.val)).length = prior

/-- A public chunk, with the first and last word of its local interval selected
by their original source ordinals. -/
structure Span (raw : List (Fin C × ℕ)) (c : Fin C) (prior size : ℕ) where
  /-- First word at local offset `prior`. -/
  first : Position raw c prior
  /-- Last word at local offset `prior+size-1`. -/
  last : Position raw c (prior+size-1)

/-- Index one word of a contiguous raw group. Its local index adds the count of
earlier words with the same cell tag. -/
def position {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post)
    (i : Fin xs.length) : Position raw c ((select c pre).length+i.val) := by
  subst raw
  have ht : (tag c xs).length = xs.length := by simp [tag]
  let k : Fin (pre++tag c xs++post).length := ⟨pre.length+i.val,by simp only [List.length_append,ht]; have := i.isLt; omega⟩
  refine ⟨k,?_,?_⟩
  · have bound : pre.length+i.val < (pre++tag c xs).length := by
      simp only [List.length_append,ht]; have := i.isLt; omega
    change (((pre++tag c xs)++post)[pre.length+i.val]'(by simp only [List.length_append,ht]; have := i.isLt; omega)).1 = c
    simp only [List.getElem_append_left bound,List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    simp [tag]
  · have upper : pre.length+i.val ≤ (pre++tag c xs).length := by simp only [List.length_append,ht]; have := i.isLt; omega
    have eq : (pre++tag c xs++post).take (pre.length+i.val) = pre++tag c (xs.take i.val) := by
      rw [List.take_append_of_le_length upper,List.take_append]
      simp [tag]
    change (select c ((pre++tag c xs++post).take (pre.length+i.val))).length = _
    rw [eq,select_append,select_tag]
    simp

/-- The two stable source ordinals for any nonempty contiguous public group. -/
def span {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post)
    (nonempty : 0 < xs.length) : Span raw c (select c pre).length xs.length := by
  refine ⟨?_,?_⟩
  · simpa only [Nat.add_zero] using position c pre xs post split ⟨0,nonempty⟩
  · have eq : (select c pre).length+(xs.length-1) = (select c pre).length+xs.length-1 := by omega
    simpa only [eq] using position c pre xs post split ⟨xs.length-1,by omega⟩

/-- All site blocks preceding and following a selected original source index. -/
theorem siteRows_split (owner : S → Fin C) (emit : S → List ℕ) (ss : List S) (i : Fin ss.length) :
    siteRows owner emit ss = siteRows owner emit (ss.take i.val) ++
      tag (owner ss[i.val]) (emit ss[i.val]) ++ siteRows owner emit (ss.drop (i.val+1)) := by
  have h := congrArg (siteRows owner emit) (List.take_append_drop i.val ss)
  rw [List.drop_eq_getElem_cons i.isLt] at h
  simpa only [siteRows,List.flatMap_append,List.flatMap_cons,List.append_assoc] using h.symm

private theorem finRange_split (emit : Fin C → List ℕ) (c : Fin C) :
    cellRows emit = siteRows id emit ((List.finRange C).take c.val) ++ tag c (emit c) ++
      siteRows id emit ((List.finRange C).drop (c.val+1)) := by
  simpa [cellRows] using siteRows_split id emit (List.finRange C) ⟨c.val,by simp⟩

/-- Earlier scalar sections of other cells have zero contribution to this cell. -/
theorem cell_prefix_empty (emit : Fin C → List ℕ) (c : Fin C) :
    select c (siteRows id emit ((List.finRange C).take c.val)) = [] := by
  rw [select_sites]
  have eq : owned c id ((List.finRange C).take c.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [id_eq,decide_eq_true_eq]
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem hx
    have less : j < c.val := by simpa [List.length_take,Nat.min_eq_left c.isLt.le] using hj
    have val : x.val = j := by rw [←he]; simp
    exact fun same => less.ne (val.symm.trans (congrArg Fin.val same))
  rw [eq]; rfl

/-- Positions of the two initial words, independent of all original box lengths. -/
def Directory.headerSpan (D : Directory S Orig C) (c : Fin C) : Span D.words c 0 2 := by
  let emit := fun a : Fin C => [D.privateWires a,(D.cellBoxes a).length]
  let pre := siteRows id emit ((List.finRange C).take c.val)
  let post := siteRows id emit ((List.finRange C).drop (c.val+1)) ++ D.boxRows ++ D.counts ++ D.recordRows ++ D.reportRows
  have split : D.words = pre++tag c (emit c)++post := by
    simp only [Directory.words,Directory.headers,finRange_split emit c,pre,post,emit,List.append_assoc]
  have empty : (select c pre).length = 0 := by rw [cell_prefix_empty]; rfl
  exact empty ▸ span c pre (emit c) post split (by simp [emit])

/-- The source ordinal of a known box is obtained by summing only the public words
of earlier source sites and earlier boxes of this site. Original opaque boxes emit zero
public words and are addressed directly at their delivery slot. -/
def Directory.boxSpan (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (publicBox : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    let c := D.owner D.sites[i.val]
    let pre := D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.take i.val) ++
      tag c (boxWords ((D.boxes D.sites[i.val]).take j.val))
    Span D.words c (select c pre).length (fieldList factor fs).length := by
  intro c pre
  let boxes := D.boxes D.sites[i.val]
  let xs := fieldList factor fs
  let post := tag c (boxWords (boxes.drop (j.val+1))) ++
    siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.drop (i.val+1)) ++ D.counts ++ D.recordRows ++ D.reportRows
  have bs : boxWords boxes = boxWords (boxes.take j.val) ++ xs ++ boxWords (boxes.drop (j.val+1)) := by
    conv_lhs => rw [←List.take_append_drop j.val boxes,List.drop_eq_getElem_cons j.isLt]
    rw [show boxes[j.val] = Sum.inl fs from publicBox]
    simp [boxWords,boxPart,CellSparse.Packet.Source.Part.publicBuffer,xs,boxes,List.append_assoc]
  have split : D.words = pre++tag c xs++post := by
    rw [Directory.words,Directory.boxRows,siteRows_split _ _ _ i,bs]
    simp [pre,post,tag,c,boxes,List.append_assoc]
  exact span c pre xs post split (by simp [xs,fieldList])

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end
