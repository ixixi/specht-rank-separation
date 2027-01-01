module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0055
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sigma.Order
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.BorderVNP.PlaneProof.S0038
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import OAI.Computability.BorderVNP.PlaneProof.S0037

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteOutputClock

/-! # Running a fixed field-valued stack validator on its own literal prefix

The universal processor writes the whole field code at each accepting leaf.
That fixed extra cost is reserved once on a path, after the simulated stack
instructions. The named validator still enforces its prescribed fuel bound
on every input, including malformed metadata and padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {k : ℕ} {Q F : Type*} [Fintype Q] [Field F] [Fintype F]

/-- An accepting state in the ready phase supplies its value to the finite-field writer. -/
def phaseWeight (w : Q → F) : Phase k Q → F
  | .ready q => w q
  | _ => 0

/-- Literal tape table for the elementary field-valued stack interpreter. -/
noncomputable abbrev machine (code : StackCode (Fin k) Q) (w : Q → F) (start : Q) : Program :=
  FieldTape.machine (.ready start) (rows code) (phaseWeight w)

private noncomputable abbrev physical (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) : F :=
  FieldTape.value (.ready start) (rows code) (phaseWeight w) ticks (.ready q)
    (tapeList (packed s)) (tapeList [])

private theorem physical_step (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    {t B ticks : ℕ} {q s r s'} (step : StackStep code q s r s') (size : (packed s).length+t+1 ≤ B)
    (clock : (t+1)*(6*B+4)+Fintype.card F ≤ ticks)
    (ih : ∀ left, (packed s').length+t ≤ B → t*(6*B+4)+Fintype.card F ≤ left →
      physical code w start left r s' = paths code w t r s') :
    physical code w start ticks q s = paths code w t r s' := by
  obtain ⟨d, hd, run⟩ := step_run code step
  have grow := step_size code step
  have bound : d ≤ 6*B+4 := by omega
  rw [Nat.succ_mul] at clock
  have he : ticks - d + d = ticks := by omega
  have hr := FieldTape.runs_value run (.ready start) (phaseWeight w) (ticks-d)
  rw [he] at hr
  exact hr.trans (ih _ (by omega) (by omega))

/-- Under the physical clock including the field-code trailer, every accepting stack
path has its prescribed field weight in the literal program. -/
theorem physical_eq (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    (t : ℕ) (q : Q) (s : Stacks (Fin k)) (B ticks : ℕ)
    (stops : StopsWithin code t q s) (size : (packed s).length+t ≤ B)
    (clock : t*(6*B+4)+Fintype.card F ≤ ticks) :
    FieldTape.value (.ready start) (rows code) (phaseWeight w) ticks (.ready q)
      (tapeList (packed s)) (tapeList []) = paths code w t q s := by
  induction t generalizing q s ticks with
  | zero => exact stops.elim
  | succ t ih =>
    cases h : code q with
    | push i b r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.push h) (by omega) clock (fun _ => ih _ _ _ stops)
    | pop i f =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.pop h) (by omega) clock (fun _ => ih _ _ _ stops)
    | goto r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.goto h) (by omega) clock (fun _ => ih _ _ _ stops)
    | choose low high =>
      simp only [StopsWithin, h] at stops
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [FieldTape.value_step _ _ _ _ _ _ _ (by omega)]
      simp only [rows, h, FieldTape.after, update_stay, paths]
      exact congrArg₂ (· + ·) (ih low s ticks stops.1 (by omega) (by omega))
        (ih high s ticks stops.2 (by omega) (by omega))
    | halt b =>
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [FieldTape.value_step _ _ _ _ _ _ _ (by omega)]
      simp only [rows, h, FieldTape.after, phaseWeight, paths]

/-- The one-hot output is evaluated on a machine that includes its own transition table
in the word it reads. -/
theorem prefix_value (code : StackCode (Fin (k+1)) Q) (w : Q → F) (start : Q)
    (payload : Word) (T : ℕ) :
    let raw := programPrefix (machine code w start) ++ payload
    StopsWithin code T start (inputStacks raw) →
    T * (6*(raw.length+(k+1)+T)+4)+Fintype.card F ≤ raw.length^100 →
      FPath.U F raw.get = paths code w T start (inputStacks raw) := by
  intro raw stops clock
  rw [FieldTape.initial_value]
  have ht : tapeList (packed (inputStacks (k := k) raw)) = Turing.Tape.mk₁ (raw.map fun b => if b then 2 else 1) := by
    rw [packed_input]
    exact congrArg (fun r => Turing.Tape.mk' (Turing.ListBlank.mk []) r)
      (show Turing.ListBlank.mk (raw.map bit ++ List.replicate (k+1) 0) = Turing.ListBlank.mk (raw.map bit) from
        Quotient.sound (Or.inr ⟨k+1,rfl⟩))
  change FieldTape.value (.ready start) (rows code) (phaseWeight w) (raw.length^100) (.ready start)
    (Turing.Tape.mk₁ (raw.map fun b => if b then 2 else 1)) (tapeList []) = _
  rw [← ht]
  exact physical_eq code w start T start (inputStacks raw) (raw.length+(k+1)+T)
    (raw.length^100) stops (by simp [packed_input]) clock

variable {K S : Type} [Fintype K] [DecidableEq K] [Fintype S]

/-- The named-port validator embeds into the elementary tape interpreter with the same
input word, path weights and accepting multiplicities. -/
theorem prefix_named (input : K) (code : StackCode K S) (w : S → F) (start : S)
    (payload : Word) (T : ℕ) :
    let raw := programPrefix (machine (labeledCode input code) w start) ++ payload
    StopsWithin code T start (labeledInput input raw) →
    T*(6*(raw.length+(Fintype.card K+1)+T)+4)+Fintype.card F ≤ raw.length^100 →
      FPath.U F raw.get = paths code w T start (labeledInput input raw) := by
  intro raw stops clock
  have h := (stopsWithin_lift (target := labeledCode input code) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) T start _).2 stops
  have hp := paths_lift (target := labeledCode input code) (w := w) (w' := w) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) (fun _ => rfl) T start (labeledInput input raw)
  rw [installedInput] at h hp
  exact (prefix_value (labeledCode input code) w start payload T h clock).trans hp

/-- The fixed program that installs the length-dependent source fuel before the interpreter. -/
noncomputable def clockedMachine (input : K) (u : ℕ) (src : StackCode K S) (w : S → F) (start : S) : Program :=
  machine (labeledCode (TeamClocked.Port.user input) (TeamClocked.code input u src start))
    (clockWeight input u w) (.inl (TeamClocked.startup input u).body.entry)

/-- All sufficiently long physical inputs carrying this one prefix return the field-valued
source path sum with exactly the advertised source clock. The threshold is independent of
the number of processors, links and all payload values. -/
theorem eventually_prefix_value (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K S) (w : S → F) (start : S) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix (clockedMachine input u src w start) ++ payload
      raw.length = n → FPath.U F raw.get = paths src w (n^u) start (labeledInput input raw) := by
  let ports := Fintype.card (TeamClocked.Port K)+1
  filter_upwards [TeamClocked.eventually_tape_clock (ports+Fintype.card F) u hu hexp] with n hclock
  intro payload raw hlen
  let T := 2*raw.length^u+2+TeamClocked.prepSteps u raw.length
  have ⟨hs,_⟩ := TeamClocked.stack_run input u src (fun _ => false) start raw
  have hv := clock_value input u src w start raw
  have h := prefix_named (TeamClocked.Port.user input) (TeamClocked.code input u src start)
    (clockWeight input u w) (.inl (TeamClocked.startup input u).body.entry) payload T hs
  change T*(6*(raw.length+ports+T)+4)+Fintype.card F ≤ raw.length^100 → _ at h
  rw [← hlen] at hclock ⊢
  change T*(6*(raw.length+(ports+Fintype.card F)+T)+4) ≤ raw.length^100 at hclock
  have ht : 1 ≤ T := by dsimp [T]; omega
  have hcard := Nat.mul_le_mul_right (Fintype.card F) ht
  rw [one_mul] at hcard
  exact (h (le_trans (by nlinarith only [hcard]) hclock)).trans hv

end FieldStack

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPaidReplacement

/-!
# Paying for a crossing over the formal parameter ring

The shortening tables have entries in the gadget field. The old network
can have parameter monomials as entries. Replacing a group of its wires
keeps all the old local tables, records the positions selected in the new
gadget tables, and preserves the contracted polynomial after interpreting
the gadget counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D m j : ℕ} {P : Type*} {bits : P → ℕ} {E Param Gadget : Type*} [Field E]

/-- Interpret every local counter record as a parameter-ring polynomial. -/
noncomputable def interpretPack (values : Gadget → E) (p : Pack D P bits (Entry Param Gadget)) :
    Pack D P bits (MvPolynomial Param E) :=
  ⟨p.layout, fun v a x => interpret values (p.table v a x)⟩

/-- Local profile tables retain the *one-copy entry addresses*, even when
many equal entries occur or an entry happens to vanish after specialization. -/
noncomputable def profileTags (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) :
    (e.profile j p).Tables (Entry Param Gadget) :=
  Profile.tables e.net antipodalPosition
    (fun v => by obtain ⟨i,b⟩ := v; cases b <;> simp [antipodalPosition]) j p first
    (fun a v z x => gadget (position ⟨a,v,z,x⟩))

/-- The interpreted tagged profile is the original field-valued profile
extended as constants to the polynomial ring. -/
theorem interpret_profileTags (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) (v : (e.profile j p).Site) (z x) :
    interpret values (profileTags (Param := Param) e position j p first v z x) =
      C (e.profileTables j p first v z x) := by
  let bound (v : Fin D × Bool) : ‖antipodalPosition v‖ ≤ 1 := by
    obtain ⟨i,b⟩ := v; cases b <;> simp [antipodalPosition]
  let tags (a) : (e.net a).Tables (Entry Param Gadget) := fun v z x => gadget (position ⟨a,v,z,x⟩)
  have h₁ := Profile.map_tables e.net antipodalPosition bound j p first tags
    (interpret values) v z x
  have h₂ := Profile.map_tables e.net antipodalPosition bound j p first e.table
    (C : E →+* MvPolynomial Param E).toMonoidWithZeroHom v z x
  refine h₁.trans (?_ : _ = _)
  apply Eq.trans _ h₂.symm
  have he (a) (v : (e.net a).Site) (z x) :
      interpret values (tags a v z x) = C (e.table a v z x) := by
    change interpret values (gadget (position ⟨a,v,z,x⟩)) = _
    rw [interpret_gadget, lookup]; rfl
  simp only [he]
  rfl

/-- All public histogram choices and each corresponding tagged output.
The original site's tagged factor remains at the exterior of the cut. -/
noncomputable def replace (src : Pack D P bits (Entry Param Gadget))
    (S : Finset src.layout.Edge) (bundle : Bundle src.layout S (j*m))
    (e : PaidIdentity E D m) (position : e.Entry → Gadget) (hist : Fin e.count → ℕ)
    (first : Fin D × Bool) : Pack D P bits (Entry Param Gadget) :=
  let O := src.layout.cut S
  let G := bundle.expose (e.profile j hist)
  ⟨O.sew G, O.sewTables G (src.layout.cutTables S src.table)
    (bundle.exposeTables _ (profileTags e position j hist first))⟩

/-- The concrete cable replacement is an ordinary sum over the attained
histograms *in the polynomial ring*. It therefore remains valid for
substituted batches containing original unary powers with poles. -/
theorem value_replacements (src : Pack D P bits (Entry Param Gadget))
    (S : Finset src.layout.Edge) (bundle : Bundle src.layout S (j*m))
    (e : PaidIdentity E D m) (position : e.Entry → Gadget) (first : Fin D × Bool)
    (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i) (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ h ∈ Finset.univ.image (@Profile.histogram e.count j),
        (interpretPack values (replace src S bundle e position h first)).tensor x := by
  let H := Finset.univ.image (@Profile.histogram e.count j)
  let prof (h : ↥H) := bundle.expose (e.profile j h.val)
  let scalar (h : ↥H) := bundle.exposeTables (e.profile j h.val) (e.profileTables j h.val first)
  let inner (h : ↥H) : (prof h).Tables (MvPolynomial Param E) := fun v a z => C (scalar h v a z)
  have fieldJoint (s : Ports (src.layout.cutWidths S)) :
      src.layout.cutEquality (R := E) S s = ∑ h : ↥H, (prof h).value (scalar h) s := by
    rw [bundle.cutEquality_gather]
    simp only [prof, scalar, Bundle.value_expose]
    exact (e.profile_sum j first (bundle.gather s)).symm.trans (Finset.sum_coe_sort H _).symm
  have joint (s : Ports (src.layout.cutWidths S)) :
      src.layout.cutEquality (R := MvPolynomial Param E) S s = ∑ h : ↥H, (prof h).value (inner h) s := by
    have eq := congrArg (C : E →+* MvPolynomial Param E) (fieldJoint s)
    simpa only [Network.cutEquality, apply_ite C, map_one, map_zero, map_sum, map_prod,
      Network.value, Network.read, inner] using eq
  have h := src.layout.value_replace S (interpretPack values src).table prof inner joint x
  rw [← Finset.sum_coe_sort H]
  refine h.trans (Finset.sum_congr rfl fun t _ => ?_)
  let O := src.layout.cut S
  apply congrArg (fun tab : (O.sew (prof t)).Tables (MvPolynomial Param E) =>
    (O.sew (prof t)).value tab x)
  funext v z a
  cases v with
  | inl v => rfl
  | inr v =>
    change C (e.profileTables j t.val first v _ _) = interpret values (profileTags e position j t.val first v _ _)
    exact (interpret_profileTags e position values lookup j t.val first v _ _).symm

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSeedIntervalsNetwork

/-!
# Refining the bit intervals of a placed network

Every bit gets one band label. A parallel cable carries the bits of one band,
in their original order. Reassembly works for arbitrary local tables and
preserves width-weighted length for any inherited charge mask.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J)

/-- Old bit ordinals carried by a particular piece. -/
abbrev BandBits (e : N.Edge) (j : J) := {k : Fin (N.width e) // label e k = j}

/-- Split every old cable into its labelled pieces, retaining its sites. -/
noncomputable def bands : Network D P bits where
  Site := N.Site
  Edge := N.Edge × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := N.src e.1
  dst e := N.dst e.1
  width e := Fintype.card (N.BandBits label e.1 e.2)
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- Increasing numbering of the bits on one new cable. -/
noncomputable def bandOrder (e : N.Edge) (j : J) :
    Fin ((N.bands label).width (e,j)) ≃o N.BandBits label e j :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- A band's name and its local ordinal identify an old bit uniquely. -/
noncomputable def bandIndex (e : N.Edge) :
    (Σ j, Fin ((N.bands label).width (e,j))) ≃ Fin (N.width e) :=
  (Equiv.sigmaCongrRight fun j => (N.bandOrder label e j).toEquiv).trans
    (Equiv.sigmaFiberEquiv (label e))

/-- The pieces of a cable have its original total width. -/
theorem sum_bands_width (e : N.Edge) : ∑ j, (N.bands label).width (e,j) = N.width e := by
  simpa using Fintype.card_congr (N.bandIndex label e)

/-- Bijective reassembly of the parallel bands, with both ends using the same bit map. -/
noncomputable def bandAssignments : (N.bands label).Assignment ≃ N.Assignment where
  toFun a e k := let q := (N.bandIndex label e).symm k; a (e,q.1) q.2
  invFun a := fun ⟨e,j⟩ k => a e (N.bandIndex label e ⟨j,k⟩)
  left_inv a := by
    funext ⟨e,j⟩ k
    exact congrArg (fun q : Σ i, Fin ((N.bands label).width (e,i)) => a (e,q.1) q.2)
      ((N.bandIndex label e).symm_apply_apply ⟨j,k⟩)
  right_inv a := by
    funext e k
    exact congrArg (a e) ((N.bandIndex label e).apply_symm_apply k)

/-- An old tensor reads the original bits at its own incident cables. -/
noncomputable def bandTables {R : Type*} (table : N.Tables R) : (N.bands label).Tables R :=
  fun v a x => table v (fun e k => let q := (N.bandIndex label e.val).symm k
    a ⟨(e.val,q.1), e.property⟩ q.2) x

/-- Splitting the bands preserves contraction against every external assignment. -/
theorem value_bands {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports bits) :
    (N.bands label).value (N.bandTables label table) x = N.value table x := by
  unfold value
  exact Fintype.sum_equiv (N.bandAssignments label) _ _ fun _ => rfl

/-- Every weight depending only on the old cable charges the same total after splitting. -/
theorem weighted_bands (weight : N.Edge → ℝ) :
    ∑ c : (N.bands label).Edge, ((N.bands label).width c : ℝ) * weight c.1 =
      ∑ e, (N.width e : ℝ) * weight e := by
  change (∑ c : N.Edge × J, _) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ j, ((N.bands label).width (e,j) : ℝ) * weight e) = _
  exact (Finset.sum_mul _ _ _).symm.trans (congrArg (· * weight e) (by exact_mod_cast N.sum_bands_width label e))

/-- The inherited old charge mask preserves charged length in any metric placement. -/
theorem chargedLength_bands {H : Type*} [PseudoMetricSpace H] (place : N.Site → H)
    (charged : N.Edge → Bool) :
    Epoch.chargedLength (N.bands label) place (fun c => charged c.1) =
      Epoch.chargedLength N place charged := by
  unfold Epoch.chargedLength
  simpa only [bands, mul_ite, mul_zero] using N.weighted_bands label
    (fun e => if charged e then dist (place (N.src e)) (place (N.dst e)) else 0)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenBundleCost

/-!
# The saving of the physical histogram network after insertion

A bundle can be assembled from any finite set of intervals with the
required width in each direction. Sorting the public cable names and
then the within-cable indices gives the common order used at both ends.
After placement, the saving includes each interval's individual hooks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Bundle

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {S : Finset N.Edge} {w : ℕ}

/-- Sort matched intervals by cable name, then by the bit index within a cable.
Matching the width in each axis suffices to construct a bundle. -/
noncomputable def sorted [LinearOrder N.Edge] (axis : ↥S → Fin D) (positive : ↥S → Bool)
    (hw : ∀ d, (∑ e : {e : ↥S // axis e = d}, N.width e.val.val) = w) : Bundle N S w where
  axis := axis
  positive := positive
  order d :=
    let W := Σₗ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)
    (Fintype.orderIsoFinOfCardEq W (by
      change Fintype.card (Σ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)) = w
      simpa using hw d)).symm.toEquiv

/-- Width in each matched direction is the common terminal width. -/
theorem axisWidth (b : Bundle N S w) (d : Fin D) :
    (∑ e : {e : ↥S // b.axis e = d}, N.width e.val.val) = w := by
  simpa using Fintype.card_congr (b.order d)

/-- Matched bit width, with one copy per old cable. -/
theorem totalWidth (b : Bundle N S w) : (∑ e : ↥S, N.width e.val) = D * w := by
  rw [← Fintype.sum_fiberwise b.axis (fun e : ↥S => N.width e.val)]
  simp [b.axisWidth]

/-- Width delivered to the replacement, counting both endpoint hooks. -/
theorem hookWidth (b : Bundle N S w) :
    (∑ p : N.CutPorts S, (N.cutWidths S p : ℝ)) = 2 * (D : ℝ) * w := by
  rw [Fintype.sum_sum_type]
  have h : (∑ e : ↥S, (N.width e.val : ℝ)) = (D : ℝ) * w := by exact_mod_cast b.totalWidth
  change (∑ e : ↥S, (N.width e.val : ℝ)) + (∑ e : ↥S, (N.width e.val : ℝ)) = _
  linarith only [h]

/-- For equal-length old segments the matched length is exactly half the
segment length times the sum of the widths of the individual endpoint hooks. -/
theorem selectedLength_eq {H : Type*} [PseudoMetricSpace H] (b : Bundle N S w) (place : N.Site → H) (s : ℝ)
    (hlen : ∀ e : ↥S, dist (place (N.src e.val)) (place (N.dst e.val)) = 2*s) :
    selectedLength N place S = s * ∑ p : N.CutPorts S, (N.cutWidths S p : ℝ) := by
  unfold selectedLength
  simp_rw [hlen]
  rw [← Finset.sum_mul, b.hookWidth]
  have h : (∑ e : ↥S, (N.width e.val : ℝ)) = (D : ℝ) * w := by exact_mod_cast b.totalWidth
  rw [h]; ring

variable {I : Type*} [Fintype I]

/-- Each paid identity admits a single strictly positive saving and radius
for every group of matched intervals and every attained histogram. The charged
output is the sewn network on the original external ports. -/
theorem paid_host_saving {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ s ∈ Set.Icc (0 : ℝ) h,
      ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits)
        (place : N.Site → HyperbolicHost I) (charged : N.Edge → Bool) (S : Finset N.Edge),
      (∀ c ∈ S, charged c = true) → ∀ j (b : Bundle N S (j*m))
        (hist : Fin e.count → ℕ), (∑ a, hist a) = j →
      ∀ (axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))
        (center : HyperbolicHost I),
      (∀ c : ↥S, dist (place (N.src c.val)) (place (N.dst c.val)) = 2*s) →
      (∀ q : N.CutPorts S, dist (oldEndpoint N S place q)
        (shiftTo center (productLine (axes (antipodalPosition (b.terminal q))) s)) ≤ ν/4*s) →
      let G := b.expose (e.profile j hist)
      let sites := fun v => shiftTo center (productChart (s • axes (G.position v)))
      chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) ≤
        chargedLength N place charged - (ν/2) * selectedLength N place S := by
  obtain ⟨ν, hν, hbudget⟩ := e.profile_uniform_saving hD hm
  obtain ⟨h, hh, hscale⟩ := place_profile_saving (I := I) hν
  refine ⟨ν, hν, h, hh, ?_⟩
  intro s hs P bits N place charged S hc j b hist hj axes center hlen hnear G sites
  apply chargedLength_replace_le N place charged S hc G sites
  have hcost : G.cost ≤ (1-ν) * ∑ q : N.CutPorts S, (N.cutWidths S q : ℝ) := by
    rw [b.hookWidth, Nat.cast_mul]
    change (e.profile j hist).cost ≤ _
    convert hbudget j hist hj using 1
    ring
  have hnear' (q : N.CutPorts S) : dist (oldEndpoint N S place q)
      (shiftTo center (productLine (axes (G.position (G.attach q))) s)) ≤ ν/4*s := by
    change dist _ (shiftTo center (productLine
      (axes ((e.profile j hist).position ((e.profile j hist).attach (b.terminal q)))) s)) ≤ _
    rw [e.profile_placedAt j hist (b.terminal q)]
    exact hnear q
  have hactual := hscale s hs G axes center (oldEndpoint N S place) hcost hnear'
  rw [b.selectedLength_eq place s hlen]
  simpa only [mul_assoc] using hactual

end Shortening.Bundle

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenAddressPartition

/-!
# Simultaneous replacements at disjoint seed addresses

A seed partition tags each matched interval at both its old endpoints. The
tensor of a disjoint union of profile networks is their ordinary product,
including when their widths and port sets differ from seed to seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A]

/-- Selected cables grouped by seed address. -/
structure AddressPartition (N : Network D P bits) (A : Type) where
  /-- Matched intervals for each seed. -/
  part : A → Finset N.Edge
  /-- A matched interval belongs to just one seed. -/
  unique : ∀ {a b c}, c ∈ part a → c ∈ part b → a = b

namespace AddressPartition

variable (t : AddressPartition N A)

/-- All matched intervals in a combining step. -/
noncomputable def selected : Finset N.Edge := Finset.univ.biUnion t.part

/-- Regard one seed's selected interval as a globally selected interval. -/
def includeEdge (a : A) (e : ↥(t.part a)) : ↥t.selected :=
  ⟨e.val, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, e.property⟩⟩

/-- Including all tagged interval names gives a bijection onto the global names. -/
noncomputable def edgeIndex : (Σ a, ↥(t.part a)) ≃ ↥t.selected :=
  Equiv.ofBijective (fun e => t.includeEdge e.1 e.2) <| by
    constructor
    · rintro ⟨a,e⟩ ⟨b,f⟩ h
      have hval : e.val = f.val := congrArg Subtype.val h
      obtain rfl := t.unique e.property (hval ▸ f.property)
      congr 1; exact Subtype.ext hval
    · rintro ⟨e, he⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp he
      exact ⟨⟨a, e, ha⟩, rfl⟩

/-- A port at one seed retains its old source/destination slot. -/
def includePort (a : A) : N.CutPorts (t.part a) → N.CutPorts t.selected :=
  Sum.map (t.includeEdge a) (t.includeEdge a)

/-- The union of local slot names gives a bijection onto all the cut ends. -/
noncomputable def portIndex : (Σ a, N.CutPorts (t.part a)) ≃ N.CutPorts t.selected :=
  Equiv.ofBijective (fun q => t.includePort q.1 q.2) <| by
    constructor
    · rintro ⟨a, u | u⟩ ⟨b, v | v⟩ h
      · have he : (⟨a,u⟩ : Σ a, ↥(t.part a)) = ⟨b,v⟩ :=
          t.edgeIndex.injective (Sum.inl.inj h)
        cases he
        rfl
      · cases h
      · cases h
      · have he : (⟨a,u⟩ : Σ a, ↥(t.part a)) = ⟨b,v⟩ :=
          t.edgeIndex.injective (Sum.inr.inj h)
        cases he
        rfl
    · rintro (e | e) <;> obtain ⟨⟨a,u⟩, he⟩ := t.edgeIndex.surjective e
      · exact ⟨⟨a,.inl u⟩, congrArg Sum.inl he⟩
      · exact ⟨⟨a,.inr u⟩, congrArg Sum.inr he⟩

/-- Read a seed's interval words from the joint vector of cut slots. -/
def inputs (s : Ports (N.cutWidths t.selected)) (a : A) : Ports (N.cutWidths (t.part a))
  | .inl e => s (.inl (t.includeEdge a e))
  | .inr e => s (.inr (t.includeEdge a e))

/-- The joint wire tensor is exactly the product of the wire equalities at the seeds. -/
theorem equality_product {R : Type*} [CommSemiring R] (s : Ports (N.cutWidths t.selected)) :
    N.cutEquality t.selected s = ∏ a, (N.cutEquality (t.part a) (t.inputs s a) : R) := by
  unfold Network.cutEquality
  rw [Fintype.prod_boole]
  have he : ((fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)) ↔
      ∀ a, (fun e : ↥(t.part a) => t.inputs s a (.inl e)) = fun e => t.inputs s a (.inr e) := by
    constructor
    · intro h a; funext e; exact congrFun h (t.includeEdge a e)
    · intro h; funext e
      obtain ⟨⟨a,u⟩, rfl⟩ := t.edgeIndex.surjective e
      exact congrFun (h a) u
  by_cases h : (fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))

/-- Disjoint union of the seed gadgets, exposing ports indexed by the global cut. -/
noncomputable def parallel : Network D (N.CutPorts t.selected) (N.cutWidths t.selected) where
  Site := Σ a, (G a).Site
  Edge := Σ a, (G a).Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨e.1, (G e.1).src e.2⟩
  dst e := ⟨e.1, (G e.1).dst e.2⟩
  width e := (G e.1).width e.2
  attach q := let z := t.portIndex.symm q; ⟨z.1, (G z.1).attach z.2⟩
  position v := (G v.1).position v.2
  in_ball v := (G v.1).in_ball v.2

/-- The global port for a local endpoint still attaches at that endpoint's chosen site. -/
theorem attach_include (a : A) (q : N.CutPorts (t.part a)) :
    (t.parallel G).attach (t.includePort a q) = ⟨a, (G a).attach q⟩ := by
  let attach := fun z : Σ a, N.CutPorts (t.part a) => (⟨z.1, (G z.1).attach z.2⟩ : Σ a, (G a).Site)
  exact congrArg attach (t.portIndex.symm_apply_apply ⟨a,q⟩)

variable {R : Type*} [CommSemiring R]

/-- Tables on the disjoint union read only the tagged local cables and old endpoint slots. -/
noncomputable def parallelTables (table : ∀ a, (G a).Tables R) : (t.parallel G).Tables R := by
  intro v z x
  rcases v with ⟨a,v⟩
  apply table a v
  · intro e; exact z ⟨⟨a,e.val⟩, e.property.imp (congrArg (Sigma.mk a)) (congrArg (Sigma.mk a))⟩
  · rintro ⟨q | q, h⟩
    · exact x ⟨t.includePort a (.inl q), (t.attach_include G a _).trans (congrArg (Sigma.mk a) h)⟩
    · exact x ⟨t.includePort a (.inr q), (t.attach_include G a _).trans (congrArg (Sigma.mk a) h)⟩

/-- Actual independent assignments at each seed factor the tensor of their parallel union. -/
theorem parallel_value (table : ∀ a, (G a).Tables R) (s : Ports (N.cutWidths t.selected)) :
    (t.parallel G).value (t.parallelTables G table) s =
      ∏ a, (G a).value (table a) (t.inputs s a) := by
  let e : (t.parallel G).Assignment ≃ ∀ a, (G a).Assignment :=
    Equiv.piCurry fun a (c : (G a).Edge) => Fin ((G a).width c) → Bool
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro z
  refine (Fintype.prod_sigma (fun v : Σ a, (G a).Site =>
    (t.parallel G).read (t.parallelTables G table) z s v)).trans ?_
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (table a v _)
  funext q
  rcases q with ⟨q | q, h⟩ <;> rfl

end AddressPartition
end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzFrames

/-!
# Compact quaternion frame quotients

Every frame orbit has a bounded representative, and only finitely many integral
quaternion matrices lie in any fixed compact matrix set. In particular, deeply
enough in the congruence tower a compact set contains only the identity among
the subgroup matrices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set

/-- The level group, as a subgroup of the real determinant-one matrices. -/
noncomputable abbrev frameGroup (l : ℕ) := (gammaSL l).range

/-- Compactness of the frame quotient, with the congruence group acting on the left. -/
instance compactFrameQuotient (l : ℕ) : CompactSpace (BorderVNP.Hecke.Cosets (frameGroup l)) := by
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  let q := BorderVNP.Hecke.coset (frameGroup l)
  have himg : q '' K = univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    induction z using Quotient.inductionOn with
    | _ g =>
      obtain ⟨u,hu⟩ := hmeet g
      refine ⟨gammaSL l u * g,hu,Quotient.sound ?_⟩
      apply QuotientGroup.rightRel_apply.mpr
      simp
  exact ⟨himg ▸ hK.image (show Continuous q from continuous_quot_mk)⟩

/-- Linear reconstruction of the four quaternion coordinates from a real matrix. -/
noncomputable def extract (A : Mat) : Fin 4 → ℝ :=
  ![(A 0 0 + A 1 1)/2, (A 0 0 - A 1 1)/(2*Real.sqrt 2),
    (A 0 1 / 3 + A 1 0)/2, (A 0 1 / 3 - A 1 0)/(2*Real.sqrt 2)]

private theorem extract_continuous : Continuous extract := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [extract] <;> fun_prop

private theorem extract_split (x : Order) :
    extract (split x) = fun i => (↑(QuaternionAlgebra.equivTuple 2 0 3 x i) : ℝ) := by
  funext i
  have ht : Real.sqrt 2 ≠ 0 := by positivity
  fin_cases i <;> simp [split,extract,QuaternionAlgebra.equivTuple_apply] <;>
    field_simp <;> ring

/-- Only finitely many integral quaternions are represented in a compact set of matrices. -/
theorem split_preimage_compact_finite {K : Set Mat} (hK : IsCompact K) :
    (split ⁻¹' K).Finite := by
  let c (a : Fin 4 → ℤ) := fun i => (a i : ℝ)
  have hce : Topology.IsClosedEmbedding c :=
    Topology.IsClosedEmbedding.piMap (fun _ : Fin 4 => Int.isClosedEmbedding_coe_real)
  have hc := (hce.isCompact_preimage (hK.image extract_continuous)).finite_of_discrete
  apply (hc.preimage (QuaternionAlgebra.equivTuple 2 0 3).injective.injOn).subset
  intro x hx
  exact ⟨split x,hx,extract_split x⟩

/-- Each compact matrix region eventually avoids every nonidentity member of a level group. -/
theorem eventually_identity_on_compact {K : Set Mat} (hK : IsCompact K) :
    ∃ l, ∀ d ≥ l, ∀ u : gamma d, split u.val.val ∈ K → u.val = 1 := by
  classical
  let E := {u : Orderˣ | split u.val ∈ K ∧ u ≠ 1}
  have hf : E.Finite := (split_preimage_compact_finite hK).preimage Units.val_injective.injOn
    |>.subset (fun _ hx => hx.1)
  have h (u : E) : ∃ d, u.val ∉ gamma (d+1) := by
    by_contra! hn
    exact u.property.2 (eq_one_of_mem_all hn)
  choose d hd using h
  let := hf.fintype
  let l := (Finset.univ.image d).sup id + 1
  refine ⟨l,?_⟩
  intro n hn u hu
  by_contra hne
  let v : E := ⟨u.val,hu,hne⟩
  have hi : d v ≤ (Finset.univ.image d).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem d (Finset.mem_univ v))
  exact hd v (gamma_antitone (show d v + 1 ≤ n by dsimp [l] at hn; omega) u.2)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckEnumerationCost

/-!
# Operation count for listing quaternion tile addresses

We count the multiplications used by the digit enumeration of Lemma 5.1.
A seventh power takes four products, using the square and cube as shared
values. Quaternion coordinates are residues with at most three bits per level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Compute successive seventh powers, recording the four multiplications in
each iteration. -/
def countedSeventh {M : Type*} [Monoid M] : ℕ → M → ℕ × M
  | 0, x => (0,x)
  | d+1, x =>
    let prior := countedSeventh d x
    let y := prior.2
    let square := y*y
    let cube := square*y
    (prior.1+4, (cube*cube)*y)

private theorem countedSeventh_spec {M : Type*} [Monoid M] (d : ℕ) (x : M) :
    countedSeventh d x = (4*d, seventhIterate d x) := by
  induction d with
  | zero => rfl
  | succ d h =>
    rw [countedSeventh,h,seventhIterate]
    refine Prod.ext (by dsimp; omega) ?_
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- The digit enumeration with an exact multiplication counter. Each prefix
is multiplied by each precomputed digit at the current level. -/
def countedExpansion {M : Type*} [Monoid M] (first digits : List M) : ℕ → ℕ × List M
  | 0 => (0,first)
  | d+1 =>
    let prior := countedExpansion first digits d
    let powers := digits.map (countedSeventh d)
    let layer := powers.map Prod.snd
    let result := prior.2.flatMap (fun x => layer.map (x * ·))
    (prior.1 + (powers.map Prod.fst).sum + result.length, result)

/-- Removing the counters yields precisely the listed products. -/
theorem countedExpansion_values {M : Type*} [Monoid M] (a b : List M) (d : ℕ) :
    (countedExpansion a b d).2 = expandDigits a b d := by
  induction d with
  | zero => rfl
  | succ d h =>
    simp only [countedExpansion, expandDigits, h, List.map_map, Function.comp_def,
      countedSeventh_spec]

private theorem countedExpansion_step {M : Type*} [Monoid M] (a b : List M) (d : ℕ) :
    (countedExpansion a b (d+1)).1 = (countedExpansion a b d).1 +
      b.length*(4*d) + (expandDigits a b (d+1)).length := by
  simp only [countedExpansion, countedExpansion_values, List.map_map, Function.comp_def,
    countedSeventh_spec, expandDigits]
  change _ + (b.map (Function.const M (4*d))).sum + _ = _
  rw [List.map_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]

/-- An output-sensitive bound on the number of modular products. The digit
table has 343 entries in the quaternion tower. -/
theorem countedExpansion_le {M : Type*} [Monoid M] (a b : List M)
    (ha : 0 < a.length) (hb : 0 < b.length) (d : ℕ) :
    (countedExpansion a b d).1 ≤ (4*b.length+1)*d^2*(expandDigits a b d).length := by
  induction d with
  | zero => simp [countedExpansion]
  | succ d ih =>
    let k := 4*b.length+1
    let n := (expandDigits a b (d+1)).length
    have hn : 0 < n := by dsimp [n]; rw [expand_length]; positivity
    have hlen : (expandDigits a b d).length ≤ n := by
      dsimp [n]
      rw [expand_length,expand_length,pow_succ,← mul_assoc]
      exact Nat.le_mul_of_pos_right _ hb
    have hcost : b.length*(4*d) ≤ k*d*n := calc
      _ = (4*b.length)*d := by ring
      _ ≤ k*d := Nat.mul_le_mul_right _ (by dsimp [k]; omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hn
    have hk : 0 < k := by dsimp [k]; omega
    rw [countedExpansion_step]
    calc
      _ ≤ k*d^2*n + k*d*n + k*n :=
        Nat.add_le_add (Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ hlen)) hcost)
          (Nat.le_mul_of_pos_left n hk)
      _ = k*(d^2+d+1)*n := by ring
      _ ≤ k*(d+1)^2*n := by gcongr; nlinarith

/-- The concrete listing of all tiles at depth `d+2` with its modular
quaternion multiplication count. -/
noncomputable def countedAddresses (d : ℕ) : ℕ × List (Address (d+2)) :=
  countedExpansion (firstTable.map (coordinates (d+2))) (digitTable.map (coordinates (d+2))) d

/-- The concrete enumerator outputs the complete tile list using at most
`1373 * d²` modular quaternion multiplications per output tile. -/
theorem countedAddresses_spec (d : ℕ) :
    (countedAddresses d).2 = listAddresses d ∧
      (countedAddresses d).1 ≤ 1373*d^2*tileCount (d+2) := by
  refine ⟨countedExpansion_values .., ?_⟩
  have h := countedExpansion_le (firstTable.map (coordinates (d+2)))
    (digitTable.map (coordinates (d+2)))
    (by simpa only [List.length_map,first_length] using tileCount_two_bounds.1)
    (by simp [digit_length]) d
  change _ ≤ _ * d^2 * (listAddresses d).length at h
  simpa only [countedAddresses,List.length_map,digit_length,listAddresses_length,
    show 4*7^3+1 = 1373 by decide] using h

/-- Every modular quaternion coordinate fits into `3*l` bits at level `l`. -/
theorem residue_lt_bit_bound (l : ℕ) (r : ZMod (7^l)) : r.val < 2^(3*l) := by
  have h : (7:ℕ)^l ≤ (2^3)^l := Nat.pow_le_pow_left (by decide) _
  rw [← pow_mul] at h
  exact (ZMod.val_lt r).trans_le h

/-- Every tile occurs once in the list. The proof uses the faithful four-residue
representation, surjectivity onto the actual tiles, and the exact output length. -/
theorem listAddresses_nodup (d : ℕ) : (listAddresses d).Nodup := by
  classical
  have hcard : 0 < Nat.card (Deck (d+2)) := by
    rw [deck_card,tileCount_eq]
    exact Nat.mul_pos (by positivity) tileCount_two_bounds.1
  let := Nat.finite_of_card_ne_zero hcard.ne'
  let := Fintype.ofFinite (Deck (d+2))
  let L := (listAddresses d).toFinset
  let f : Deck (d+2) → L := fun t => ⟨_, List.mem_toFinset.mpr (listAddresses_complete d t)⟩
  have hi : Function.Injective f := fun _ _ h =>
    deckAddress_injective d.succ.succ (Units.ext (congrArg Subtype.val h))
  have he := Fintype.card_le_of_injective f hi
  rw [← Nat.card_eq_fintype_card,deck_card,← listAddresses_length,Fintype.card_coe] at he
  exact List.nodup_iff_le_length_dedup.mpr (by simpa only [L,List.card_toFinset] using he)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridDeck

/-! # Simple private paths in the actual product of congruence covers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open BorderVNP.Cover

/-- The public channel alphabet is fixed by the number of surface factors and the finite
symmetric list of quaternion routing generators, independently of the cover level. -/
abbrev Direction (q : ℕ) := Fin q × {a : Orderˣ // a ∈ routingGenerators}

/-- Right multiplication by one fixed letter in one coordinate of the product host. -/
noncomputable def step (q l : ℕ) (a : Direction q) : Fin q → Deck l :=
  productStep q l (a.1, ⟨a.2.val,routingGenerators_mem _ a.2.property⟩)

/-- The same public alphabet supplies the reverse of every step. -/
theorem inverse_letter (q l : ℕ) (j : Direction q) :
    ∃ k, step q l k = (step q l j)⁻¹ := by
  refine ⟨(j.1,⟨j.2.val⁻¹,routingGenerators_inv _ j.2.property⟩),?_⟩
  funext i
  by_cases hi : i = j.1 <;> simp [step,productStep,hi]
  exact QuotientGroup.mk_inv ((gamma l).subgroupOf (gamma 1)) (⟨j.2.val,routingGenerators_mem _ j.2.property⟩ : gamma 1)

/-- The actual cubic diameter bound holds over the public finite alphabet. -/
theorem short_words (q d : ℕ) (u : Fin q → Deck (d+2)) :
    ∃ w : List (Direction q), w.length ≤ q*(1+3*d^3) ∧ (w.map (step q (d+2))).prod = u := by
  obtain ⟨w,hg,hl,hp⟩ := product_deck_diameter q d 1 u
  let encode (x : {a // a ∈ w}) : Direction q := (x.val.1,⟨x.val.2.val,hg _ x.property⟩)
  refine ⟨w.attach.map encode,by simpa using hl,?_⟩
  have he : (w.attach.map encode).map (step q (d+2)) = w.map (productStep q (d+2)) := by
    rw [List.map_map]
    change w.attach.map (fun x => productStep q (d+2) x.val) = _
    exact List.attach_map_val
  simpa [he] using hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchTwoReads

/-! # Two simultaneous child reads per preorder row

Each physical slot carries a table entry or one of the two proposed child
records. Inactive and padding slots repeat a table entry, introducing no
additional choices. A single Batcher sort and adjacent scan checks all reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TwoReads

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort BorderVNP.ParseBatchLookup
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {ι : Type*} {J a p : ℕ}

/-- Live fields for the table value and two requested address/value pairs per row. -/
structure Columns (ι : Type*) (J a p : ℕ) where
  /-- Table row payload. -/
  table : Fin J → Fin p → Expr ι
  /-- Only binary productions issue child reads. -/
  active : Fin J → Expr ι
  /-- The two child addresses, encoded most significant bit first. -/
  address : Fin J → Bool → Fin a → Expr ι
  /-- The depth and state requested at each child. -/
  payload : Fin J → Bool → Fin p → Expr ι

/-- The payload returned by a simultaneous read must equal the proposed payload.
An out-of-range address has no row that could satisfy this condition. -/
def Checks (c : Columns ι J a p) (z : ι → Bool) : Prop :=
  ∀ u side, (c.active u).eval z = true → ∃ v : Fin J,
    v.val = value (fun k => (c.address u side k).eval z) ∧
      (fun k => (c.table v k).eval z) = fun k => (c.payload u side k).eval z

/-- Number of Batcher address bits needed for the table and both reads. -/
def sortBits (J : ℕ) := Nat.clog 2 (3*J)

private def index (hJ : 0 < J) (lane : Fin (2^(sortBits J))) : Fin J :=
  ⟨lane.val % J, Nat.mod_lt _ hJ⟩

private def side (J : ℕ) (lane : Fin (2^(sortBits J))) : Option Bool :=
  if lane.val / J = 1 then some false else if lane.val / J = 2 then some true else none

private def position (u : Fin J) (t : Fin 3) : Fin (2^(sortBits J)) :=
  ⟨t.val*J+u.val, lt_of_lt_of_le (by have := t.isLt; have := u.isLt; nlinarith) (Nat.le_pow_clog (by decide) _)⟩

private theorem index_position (hJ : 0 < J) (u : Fin J) (t : Fin 3) : index hJ (position u t) = u := by
  apply Fin.ext
  simp only [index, position, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]

private theorem side_position (hJ : 0 < J) (u : Fin J) (t : Fin 3) :
    side J (position u t) = if t.val = 1 then some false else if t.val = 2 then some true else none := by
  simp [side, position, Nat.mul_comm t.val J, Nat.mul_add_div hJ, Nat.div_eq_of_lt u.isLt]

private def tableAt (c : Columns ι J a p) (z : ι → Bool) (k : ℕ) : Option (Fin p → Bool) :=
  if h : k < J then some (fun j => (c.table ⟨k,h⟩ j).eval z) else none

private theorem tableAt_iff (c : Columns ι J a p) (z : ι → Bool) (k : ℕ) (out : Fin p → Bool) :
    tableAt c z k = some out ↔ ∃ v : Fin J, v.val = k ∧ (fun j => (c.table v j).eval z) = out := by
  constructor
  · unfold tableAt
    split
    · intro he; exact ⟨_,rfl,Option.some.inj he⟩
    · simp
  · rintro ⟨v,rfl,rfl⟩
    simp [tableAt, v.isLt]

private def tableRow (c : Columns ι J a p) (z : ι → Bool) (u : Fin J) : Row (Fin p → Bool) :=
  ⟨u.val, false, fun k => (c.table u k).eval z⟩

private def childRow (c : Columns ι J a p) (z : ι → Bool) (u : Fin J) (s : Bool) : Row (Fin p → Bool) :=
  ⟨value (fun k => (c.address u s k).eval z), true, fun k => (c.payload u s k).eval z⟩

private def row (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) (lane : Fin (2^(sortBits J))) :
    Row (Fin p → Bool) :=
  let u := index hJ lane
  match side J lane with
  | none => tableRow c z u
  | some s => if (c.active u).eval z then childRow c z u s else tableRow c z u

private theorem spec (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) :
    TableSpec (tableAt c z) (row hJ c z) := by
  constructor
  · intro lane
    cases hs : side J lane with
    | none => simp [row, hs, tableAt, tableRow, (index hJ lane).isLt]
    | some s =>
      cases ha : (c.active (index hJ lane)).eval z <;>
        simp [row, hs, ha, tableAt, tableRow, childRow, (index hJ lane).isLt]
  · intro k val hv
    obtain ⟨u,hu,_⟩ := (tableAt_iff c z k val).mp hv
    refine ⟨position u 0, ?_⟩
    simpa [row, index_position, side_position hJ, tableRow] using hu

private theorem rows_check_iff (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) :
    (∀ lane, tableAt c z (row hJ c z lane).address = some (row hJ c z lane).payload) ↔ Checks c z := by
  constructor
  · intro h u s ha
    let t : Fin 3 := if s then 2 else 1
    have hh := h (position u t)
    cases s <;> simpa [row, index_position, side_position hJ, t, ha, childRow, tableAt_iff] using hh
  · intro h lane
    cases hs : side J lane with
    | none => simp [row, hs, tableRow, tableAt, (index hJ lane).isLt]
    | some s =>
      cases ha : (c.active (index hJ lane)).eval z with
      | false => simp [row, hs, ha, tableRow, tableAt, (index hJ lane).isLt]
      | true =>
        simpa [row, hs, ha, childRow, tableAt_iff] using h (index hJ lane) s ha

private def tableKey (c : Columns ι J a p) (u : Fin J) :=
  bits (ParseRecords.constWord a u.val) (.const false) (c.table u)

private def requestKey (c : Columns ι J a p) (u : Fin J) (s : Bool) :=
  bits (c.address u s) (.const true) (c.payload u s)

/-- Pack the table and both conditional read requests into a power-of-two block. -/
def expr (hJ : 0 < J) (c : Columns ι J a p) (lane : Fin (2^(sortBits J))) (k : Fin ((p+1)+a)) :
    Expr ι :=
  let u := index hJ lane
  match side J lane with
  | none => tableKey c u k
  | some s => mux (c.active u) (requestKey c u s k) (tableKey c u k)

private theorem decoded (hJ : 0 < J) (hwidth : J ≤ 2^a) (c : Columns ι J a p) (z : ι → Bool)
    (lane : Fin (2^(sortBits J))) :
    fromWord p (selectedPayload a id) (fun k => (expr hJ c lane k).eval z) = row hJ c z lane := by
  let E := fun e : Expr ι => e.eval z
  have tableDecoded (u : Fin J) : fromWord p (selectedPayload a id) (E ∘ tableKey c u) = tableRow c z u := by
    simp only [tableKey, map_bits, fromWord_bits, selectedPayload_bits]
    have h := ParseRecords.constWord_value z a u.val (u.isLt.trans_le hwidth)
    exact congrArg (fun v => Row.mk v false (E ∘ c.table u)) h
  have requestDecoded (u : Fin J) (s : Bool) :
      fromWord p (selectedPayload a id) (E ∘ requestKey c u s) = childRow c z u s := by
    simp only [requestKey, map_bits, fromWord_bits, selectedPayload_bits]
    rfl
  cases hs : side J lane with
  | none => simpa [expr, row, hs, E, Function.comp_def] using tableDecoded (index hJ lane)
  | some s =>
    cases ha : (c.active (index hJ lane)).eval z with
    | false => simpa [expr, row, hs, ha, mux_eval, E, Function.comp_def] using tableDecoded (index hJ lane)
    | true => simpa [expr, row, hs, ha, mux_eval, E, Function.comp_def] using requestDecoded (index hJ lane) s

/-- Compile simultaneous child lookups into a Boolean frame after any preceding shared gates. -/
noncomputable def frame {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι)
    (hJ : 0 < J) (c : Columns ι J a p) : Frame σ Unit :=
  lookupFrame (f.step fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2) id

/-- The emitted gates check both child requests at every active row. -/
theorem frame_eval {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι) (hJ : 0 < J)
    (hwidth : J ≤ 2^a) (c : Columns ι J a p) (x : σ → Bool) :
    (frame f hJ c).eval x () = true ↔ Checks c (f.eval x) := by
  let g := f.step fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2
  let z := f.eval x
  have dec (i) : fromWord p (selectedPayload a id) (fun k => g.eval x (i,k)) = row hJ c z i := by
    simpa only [g, z, Frame.step_eval] using decoded hJ hwidth c z i
  have htable : TableSpec (tableAt c z) (fun i => fromWord p (selectedPayload a id) (fun k => g.eval x (i,k))) := by
    simpa only [dec] using spec hJ c z
  change (lookupFrame g id).eval x () = true ↔ _
  rw [lookupFrame_eval g id x (tableAt c z) htable, ← rows_check_iff hJ c z]
  apply forall_congr'
  intro i
  rw [← dec i, row_from_pins]
  rfl

/-- Each primitive field bit is a wire selection or constant in a packed child lookup. -/
def UnitFields (c : Columns ι J a p) : Prop :=
  (∀ u j, (c.table u j).size ≤ 1) ∧ (∀ u, (c.active u).size ≤ 1) ∧
  (∀ u s j, (c.address u s j).size ≤ 1) ∧ (∀ u s j, (c.payload u s j).size ≤ 1)

private theorem expr_size (c : Columns ι J a p) (h : UnitFields c) (hJ : 0 < J)
    (lane : Fin (2^(sortBits J))) (k : Fin ((p+1)+a)) : (expr hJ c lane k).size ≤ 8 := by
  have hh (u : Fin J) : ∀ k, (tableKey c u k).size ≤ 1 :=
    forall_prepend (fun e : Expr ι => e.size ≤ 1) (ParseRecords.constWord a u.val)
      (Fin.cons (.const false) (c.table u)) (fun _ => le_rfl) (fun j => by
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h.1 u j)
  have hq (u : Fin J) (s : Bool) : ∀ k, (requestKey c u s k).size ≤ 1 :=
    forall_prepend (fun e : Expr ι => e.size ≤ 1) (c.address u s)
      (Fin.cons (.const true) (c.payload u s)) (h.2.2.1 u s) (fun j => by
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h.2.2.2 u s j)
  cases hs : side J lane with
  | none => simpa only [expr, hs] using (hh (index hJ lane) k).trans (by decide : 1 ≤ 8)
  | some s =>
    simp only [expr, hs, mux, StatementCircuit.Expr.size]
    have ha := h.2.1 (index hJ lane)
    have ht := hh (index hJ lane) k
    have hr := hq (index hJ lane) s k
    omega

/-- Gate cost including table packing, both reads, sorting, and the adjacent checks. -/
theorem frame_size {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι) (hJ : 0 < J)
    (c : Columns ι J a p) (h : UnitFields c) :
    let b := sortBits J
    (frame f hJ c).size ≤ f.size + 2^b*((p+1)+a)*8 +
      b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11)+2 := by
  have hs := Frame.step_size_le f (fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2) 8
    (fun i => expr_size c h hJ i.1 i.2)
  simp only [Pins, Fintype.card_prod, Fintype.card_fin] at hs
  exact (lookupFrame_size _ _).trans (by gcongr)

end TwoReads

end BorderVNP
end Computability
end OAI

end
