module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import Lean
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryAdapters

/-! # Wiring subdivision and final placement around the checked inner history

The input preparation, the full shortening tree, and the returned site layout
are each computed once. The final layout frame can also use the original
child descriptors. The history guard is passed through on its own output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Crossing VPVNP.VerifierNetwork

variable {k b : ℕ} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {X V : Type} [Fintype X] [Fintype V]
variable (pre : Frame X (Fin (k^b) × W 0)) (step : Steps k b W G) (post : Frame (X ⊕ W b) V)

private noncomputable def inputStage : Frame (X ⊕ Slot k G b) (LocalPins (k^b) (W 0) (Slot k G b)) :=
  (pre.subst (Frame.initial Sum.inl)).withInput.select (Sum.elim Sum.inr (fun j => .inl (.inr j)))

private theorem inputStage_eval (x : X → Bool) (g : Slot k G b → Bool) :
    (inputStage (G := G) pre).eval (Sum.elim x g) = Sum.elim (pre.eval x) g := by
  have hx : (Frame.initial (Sum.inl : X → X ⊕ Slot k G b)).eval (Sum.elim x g) = x :=
    funext fun i => Frame.initial_eval _ _ _
  funext j
  cases j <;> simp [inputStage,hx]

private noncomputable def outputStage :
    Frame ((X ⊕ Slot k G b) ⊕ Result (W b)) (Result V) :=
  parallelFrame
    (post.subst (Frame.initial (Sum.elim (fun i => .inl (.inl i)) (fun j => .inr (.inl j)))))
    (Frame.initial (fun _ : Unit => .inr (.inr ())))

/-- Actual public Boolean epoch with input subdivisions and output site placement. -/
noncomputable def wrappedEpoch : Frame (X ⊕ Slot k G b) (Result V) :=
  (outputStage (G := G) post).subst (((flatEpoch step).subst (inputStage pre)).withInput)

/-- The surrounding frames add exactly their individual gate counts. -/
theorem wrappedEpoch_size :
    (wrappedEpoch pre step post).size = pre.size + (flatEpoch step).size + post.size := by
  simp [wrappedEpoch,outputStage,inputStage,parallelFrame_size]

/-- The returned validity bit is exactly the inner tree's validity bit. -/
theorem wrappedEpoch_flag (x : X → Bool) (g : Slot k G b → Bool) :
    (wrappedEpoch pre step post).eval (Sum.elim x g) (.inr ()) =
      (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inr ()) := by
  simp [wrappedEpoch,outputStage,inputStage_eval]

/-- The public placement procedure sees the computed root state and the original child pins. -/
theorem wrappedEpoch_state (x : X → Bool) (g : Slot k G b → Bool) :
    (fun j => (wrappedEpoch pre step post).eval (Sum.elim x g) (.inl j)) =
      post.eval (Sum.elim x (fun j => (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inl j))) := by
  funext j
  simp only [wrappedEpoch,outputStage,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext i
  cases i <;> simp [inputStage_eval]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeTransport

/-! # Numeric port-arity transport of a finite history circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open VPVNP.VerifierNetwork

/-- Transport a public state family to an equal numeric port arity. The original
circuit still reads its native guess pins and produces the same acceptance flag. -/
def resizeSteps {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G) : Steps k b (W c) G :=
  h ▸ f

/-- A change of arity along numerical equality adds no Boolean gates. -/
theorem resizeSteps_size {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G) (i : Fin b) :
    (resizeSteps h W G f i.val i.isLt).size = (f i.val i.isLt).size := by subst c; rfl

/-- Read a transported flat history on the original native port and guess pins.
The two casts only rename the physical state wires at the leaves and root. -/
theorem resizeSteps_flat_read {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G)
    (x : Fin (k^b) → W c 0 → Bool) (g : Slot k G b → Bool) (o : Result (W a b)) :
    (flatEpoch (resizeSteps h W G f)).eval (Sum.elim (fun z => x z.1 z.2) g)
        (Sum.map (cast (congrArg (fun p => W p b) h)) id o) =
      (flatEpoch f).eval (Sum.elim (fun z => x z.1 (cast (congrArg (fun p => W p 0) h) z.2)) g) o := by
  subst c
  cases o <;> rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalDeclaredPaths

/-! # Broadcast length declarations on the actual cube contraction paths

The public declaration is guessed before the team-private choices. A passing
guess is forced by the path's own packet selectors. Interchanging the finite
sums therefore preserves the contraction and each individual formal coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Read the tuple of selected ordinary cube summands from a physical path. -/
abbrev pathSelectors (a : Path N cell n d blocks b h K s) : Packet n d blocks → Selector n K h :=
  a.2.2.2.1

omit [Fintype Cell] [DecidableEq Cell] in
/-- Exactly one raw length broadcast passes for this physical path, even if
other paths carry the same tuple of selectors. -/
theorem unique_path_broadcast (a : Path N cell n d blocks b h K s) :
    ∃! raw : Broadcast n d (declarationCap n d blocks b h s),
      passesBroadcast b s (pathSelectors N cell a) raw :=
  unique_passing_broadcast ..

variable {Param Gadget E : Type*} [CommRing E]

/-- The actual network value equals the sum with the public binary broadcast
guessed first, followed by the team-private path choices and their checks. -/
theorem value_eq_declared_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ raw : Broadcast n d (declarationCap n d blocks b h s),
        ∑ a : Path N cell n d blocks b h K s,
          if passesBroadcast b s (pathSelectors N cell a) raw then
            interpret values (pathTag N cell slot tags x pos a) else 0 := by
  rw [value_eq_physical_paths N cell slot tags x pos values ht, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (sum_passing_broadcast b s (pathSelectors N cell a) _).symm

/-- Equation (11.2) retains its passing-tag, exponent and gadget counts after
the guessed broadcast is included in the path enumeration. -/
theorem coefficient_eq_declared_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) (μ : Param →₀ ℕ) :
    let record := pathTag N cell slot tags x pos
    (N.value (fun v r p => interpret values (tags v r p)) x).coeff μ =
      ∑ raw : Broadcast n d (declarationCap n d blocks b h s),
        ∑ a ∈ Finset.univ.filter (fun a : Path N cell n d blocks b h K s =>
          record a ≠ 0 ∧ (counters (record a)).1 = μ),
          if passesBroadcast b s (pathSelectors N cell a) raw then
            (counters (record a)).2.prod fun g k => values g ^ k else 0 := by
  dsimp only
  rw [coefficient_eq_passing_paths N cell slot tags x pos values ht, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (sum_passing_broadcast b s (pathSelectors N cell a) _).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeHostGeometryTerm

/-! # Applying a returned writer to its recorded circuit geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

/-- Apply the writer's geometry continuation with the widths and alphabet stored in its
field rectangle. The remaining operands include the placement and capacity of that writer. -/
elab (name := exactHostGeometry) "exactHostGeometry%" install:ident "hostFields%" rectangle:term:max
    "hostArguments%" "[" operands:term,* "]" : term => do
  let continuation ← elabTerm (← `(@$install)) none
  let fields ← elabTerm rectangle none
  let some shape ← whnfUntil (← inferType fields) ``Packing.CellAddressCircuit.Fields
    | throwError "expected the writer's circuit field rectangle"
  let indices := shape.getAppArgs
  unless indices.size == 8 do throwError "expected eight circuit field indices"
  let alphabet := indices[7]!
  let finite ← synthInstance (← mkAppM ``Fintype #[alphabet])
  let geometry := mkAppN continuation #[indices[4]!, indices[5]!, indices[6]!, alphabet, finite, fields]
  return mkAppN geometry (← operands.getElems.mapM fun term => elabTerm term none)

end Diagonal

end BorderVNP
end Computability
end OAI

end
