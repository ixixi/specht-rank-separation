module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0276
public import OAI.Computability.BorderVNP.PlaneProof.S0151
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0283
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0278
public import OAI.Computability.BorderVNP.PlaneProof.S0210
public import OAI.Computability.BorderVNP.PlaneProof.S0240
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0225
public import OAI.Computability.BorderVNP.PlaneProof.S0284

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalNativeAssignments

/-! # Reconstructing one physical cube path from routed payloads and staged private cell bits

A cell's flat private vector consists of internal cable lanes followed by the site's
staging slabs. Once the delivered exterior data and internal cables are known, the
passing staging checks fix each of the latter words. Combining this bijection with the
selector-dependent division of cube payloads leaves exactly one full assignment per path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Cube.Scatter.Assignment
open scoped BigOperators Classical

variable {D m vMax : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} (N : Network D P bits)
    (cell : N.Site → Cell) (edgeID : N.Edge ↪ Fin m) (siteID : N.Site ↪ Fin vMax) (aux : N.Site → ℕ)

/-- The internal-wire part of the actual flat choice vector of a cell. -/
noncomputable def privateWires (c : Cell) (raw : Fin (externalBase N cell c aux) → Bool) :
    Fin (guessedSize N cell c) → Bool := fun i => raw (Fin.castAdd (siteSize N cell c aux) i)

/-- The site-staging part of the same choice vector. -/
noncomputable def privateStaging (c : Cell) (raw : Fin (externalBase N cell c aux) → Bool) :
    Fin (siteSize N cell c aux) → Bool := fun i => raw (Fin.natAdd (guessedSize N cell c) i)

@[simp] private theorem privateWires_append (c : Cell) (g : Fin (guessedSize N cell c) → Bool)
    (st : Fin (siteSize N cell c aux) → Bool) : privateWires N cell aux c (Fin.append g st) = g := by
  funext i
  exact Fin.append_left ..

@[simp] private theorem privateStaging_append (c : Cell) (g : Fin (guessedSize N cell c) → Bool)
    (st : Fin (siteSize N cell c aux) → Bool) : privateStaging N cell aux c (Fin.append g st) = st := by
  funext i
  exact Fin.append_right ..

/-- Site staging words required for this fixed outside data and choice of internal wires. -/
abbrev Expected := (c : Cell) → (Fin (guessedSize N cell c) → Bool) →
  ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool

/-- The flat native private wires accepted by the site staging checks, before filtering
by the actual arithmetic and Boolean local table entries. -/
abbrev Staged (expected : Expected N cell aux) :=
  {raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool // ∀ c,
    siteWords N cell c siteID aux (privateStaging N cell aux c (raw c)) =
      expected c (privateWires N cell aux c (raw c))}

/-- The staged physical private vectors and the internal edge assignments are in
bijection for this outside data. Both directions use the actual slab index maps. -/
noncomputable def insideEquiv (expected : Expected N cell aux) :
    Staged N cell siteID aux expected ≃ ((c : Cell) → N.InsideAssignment cell c) where
  toFun z c := guessedWords N cell c edgeID (privateWires N cell aux c (z.val c))
  invFun inside := ⟨fun c => let wire := (guessedWords N cell c edgeID).symm (inside c)
    Fin.append wire ((siteWords N cell c siteID aux).symm (expected c wire)),by
      intro c
      simp⟩
  left_inv z := by
    apply Subtype.ext
    funext c i
    simp only [Equiv.symm_apply_apply]
    have he := (siteWords N cell c siteID aux).symm_apply_eq.mpr (z.property c).symm
    cases i using Fin.addCases with
    | left i => simp [privateWires,Fin.append_left]
    | right i => rw [Fin.append_right,he]; rfl
  right_inv inside := by
    funext c
    simp

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Cell]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- The public cube selectors followed by the actual shared and team-private payload
indices. The assignment of symbols to teams can depend on the entire selector tuple. -/
abbrev Routed := (u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) (owners u)

/-- Physical chronological assignment space after fixing the outer epoch and bottom-grid
choices: routed packet data first, then one flat, correctly staged private vector per cell. -/
abbrev ChoicesWithCells (expected : Routed (b := b) (s := s) owners → Expected N cell aux) :=
  (q : Routed (b := b) (s := s) owners) × Staged N cell siteID aux (expected q)

/-- Every reconstructed physical path has exactly one set of routed choices and correctly
staged private cell bits, and conversely. The exterior term and team owners are read from
its own selectors. -/
noncomputable def pathEquiv (expected : Routed (b := b) (s := s) owners → Expected N cell aux) :
    ChoicesWithCells N cell siteID aux owners expected ≃ Path N cell n d blocks b h K s := by
  let e : ChoicesWithCells N cell siteID aux owners expected ≃
      AdaptiveDistributedPath N cell n d blocks b h K s owners :=
    { toFun z := (insideEquiv N cell edgeID siteID aux (expected z.1) z.2,z.1)
      invFun z := ⟨z.2,(insideEquiv N cell edgeID siteID aux (expected z.2)).symm z.1⟩
      left_inv := fun ⟨q,z⟩ => by simp
      right_inv := fun ⟨inside,q⟩ => by simp }
  exact e.trans (adaptivePathEquiv N cell n d blocks b h K s owners).symm

omit [DecidableEq Cell] in
/-- Reindex the signed sum on the actual staged-wire choice space by all physical
paths, carrying arbitrary further path-dependent tally or residue factors along. -/
theorem sum_paths {A : Type*} [AddCommMonoid A] (expected : Routed (b := b) (s := s) owners → Expected N cell aux)
    [Fintype (ChoicesWithCells N cell siteID aux owners expected)]
    [Fintype (Path N cell n d blocks b h K s)] (f : Path N cell n d blocks b h K s → A) :
    (∑ z : ChoicesWithCells N cell siteID aux owners expected,
      f (pathEquiv N cell edgeID siteID aux owners expected z)) = ∑ a, f a :=
  (pathEquiv N cell edgeID siteID aux owners expected).sum_comp f

variable {Hidden : Type*}

/-- The original bottom-grid choices are read from actual flat private vectors before
the remaining staging words are checked against the appropriate completion. -/
abbrev CheckedCells (expected : Hidden → Routed (b := b) (s := s) owners → Expected N cell aux)
    (extract : Routed (b := b) (s := s) owners → ((c : Cell) → Fin (externalBase N cell c aux) → Bool) → Hidden) :=
  (q : Routed (b := b) (s := s) owners) × {raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool //
    ∀ c, siteWords N cell c siteID aux (privateStaging N cell aux c (raw c)) =
      expected (extract q raw) q c (privateWires N cell aux c (raw c))}

/-- Factoring out the independent bottom-grid witnesses is a bijection whenever their
bits can be recovered from the actual completed private slabs. Thus the native ordering
of selector, routed bits and private cell guesses yields one bottom witness and one
physical path, with no duplicate completions. -/
noncomputable def checkedPathEquiv
    (expected : Hidden → Routed (b := b) (s := s) owners → Expected N cell aux)
    (extract : Routed (b := b) (s := s) owners → ((c : Cell) → Fin (externalBase N cell c aux) → Bool) → Hidden)
    (recovered : ∀ q z (raw : Staged N cell siteID aux (expected z q)), extract q raw.val = z) :
    CheckedCells N cell siteID aux owners expected extract ≃ (Hidden × Path N cell n d blocks b h K s) := by
  let recover : CheckedCells N cell siteID aux owners expected extract ≃
      (Σ z, ChoicesWithCells N cell siteID aux owners (expected z)) :=
    { toFun := fun ⟨q,raw⟩ => ⟨extract q raw.val,q,raw.val,raw.property⟩
      invFun := fun ⟨z,q,raw⟩ => ⟨q,raw.val,by
        rw [recovered q z raw]
        exact raw.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨z,q,⟨raw,stage⟩⟩
        have eq : extract q raw = z := recovered q z ⟨raw,stage⟩
        subst z
        rfl }
  exact (recover.trans (Equiv.sigmaCongrRight fun z => pathEquiv N cell edgeID siteID aux owners (expected z))).trans
    (Equiv.sigmaEquivProd Hidden (Path N cell n d blocks b h K s))

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FinitePrewireAssigned

/-! # Assigned terms after the interior-wired finite-field substitution

Only the exterior bits are independent of the packed history. All original
within-team variables already occur inside the private cells. The remaining
indices of a shortened term are its actual history and its internal wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing Packing Shortening ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
    (T : Wiring R r t d link inner n Edge) {F : Type*} [Field F] [Fintype F]
    (e : PackPorts Unit b K h ≃ Fin (R+1))

/-- The visible inputs of each assigned term are supplied by the shared
exterior assignment and the processor fields at the fixed pin. -/
def historyPorts (pin : Fin d → Bool) (ext : Exterior R r link → Bool) :
    Ports (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h) :=
  packInputs b K h (fun u p _ => publicBits T (e u) pin ext p)

/-- The public exterior assignment, the selected actual packed history and its
internal cables. The initial private edge assignments have already been summed. -/
abbrev GridAssignedTerm (R r link : ℕ) {P : Type} {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (H.term i).1.Assignment

variable (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h)))

/-- The product of the actual local tables at the selected private assignment. -/
noncomputable def gridAssignedWeight (pin : Fin d → Bool) (a : GridAssignedTerm R r link H) : F :=
  let p := H.term a.2.1
  ∏ v, p.1.read p.2 a.2.2 (historyPorts T e pin a.1) v

/-- The full live field contraction equals the sum of the assigned adaptive
terms of the prewired grid. Exterior links are counted once and no separate
interior assignment appears outside the contracted team tables. -/
theorem field_contraction_eq_grid_assignments
    (M : ValuedPack F D (fun _ : Fin r × Fin (publicWidth T) => 1))
    (pin : Fin d → Bool)
    (computes : ∀ ext team, M.tensor (fun p _ => publicBits T team pin ext p) = fieldValue T F pin ext team)
    (expand : ∀ ports, (unshortened M b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction T F pin = ∑ a : GridAssignedTerm R r link H, gridAssignedWeight T e H pin a := by
  rw [fieldContraction_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  trans (unshortened M b K h).tensor (historyPorts T e pin ext)
  · rw [unshortened_copies,historyPorts]
    simp only [copyPorts_packInputs, computes]
    exact (e.prod_comp (fieldValue T F pin ext)).symm
  · rw [expand,Fintype.sum_sigma]
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro i _
    unfold Pack.tensor Network.value gridAssignedWeight
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro a _
    exact Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsState

/-! # Register and memory specification for the three sparse input passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Each pass visits its source once, retaining the public order. -/
inductive Pass where
  | cable (side : Bool)
  | data

/-- Instruction sequence for processing one entry of the selected pass. -/
def Pass.step : Pass → Code
  | .cable side => cableStep side
  | .data => dataStep

/-- Register containing the upper bound of the selected traversal. -/
def Pass.boundReg : Pass → Reg
  | .cable _ => 7
  | .data => 9

/-- Number of source entries examined by this pass. -/
def Pass.count (l : Layout) : Pass → ℕ
  | .cable _ => l.host.count
  | .data => l.count

/-- Read a cable row on the selected side or a live data row at the given index. -/
def Pass.row (l : Layout) (m : ℕ → ℕ) : Pass → ℕ → Option Quad
  | .cable side => Diagonal.ExternalSew.Fragments.cable l.host m side
  | .data => l.liveRow m

/-- Stable configuration of the three loops. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7
  | 6 => l.host.cables | 7 => l.host.count | 8 => l.deliveries | 9 => l.count
  | 10 => l.host.relative | 11 => l.host.cells | 12 => l.control | 13 => l.quads
  | 16 => l.supplied | _ => 0

/-- The registers used by the three passes hold their layout-specified initial values. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 13 ∨ j.val = 16 → z.reg j = l.regValue j.val

/-- Each input word used in later iterations retains its original value. -/
def Layout.Frozen (l : Layout) (before m : ℕ → ℕ) : Prop := ∀ a, l.Input a → m a = before a

/-- Exact register and full memory result of emitting an optional quadruple. -/
def StepResult (l : Layout) (m : ℕ → ℕ) (i used : ℕ) (o : Option Quad) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 15 = i+1 ∧ z.reg 14 = used+o.toList.length ∧
    z.mem = Packing.BottomReports.Writer.write m (l.quads+4*used) (o.toList.flatMap Quad.words)

set_option maxHeartbeats 2000000 in
/-- The fixed entry initializes its registers directly from the same memory
whose cable and data words the passes subsequently use. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout)
    (layout : l = Layout.fromFrame (readings pub 0) (readings m)) (fit : l.Fits w (readings m)) :
    BoundedRun pub mac setup r m setup.slots (fun z => l.Ready z ∧ z.reg 14 = 0 ∧ z.mem = readings m) := by
  subst l
  let l := Layout.fromFrame (readings pub 0) (readings m)
  have head : readings pub 0 + 92 < 2^w := fit.head
  have ctl : readings m (readings pub 0+92)+29 < 2^w := fit.control
  have rel : readings m (readings pub 0+87)+2*readings m (readings pub 0+7) < 2^w :=
    (Nat.le_add_right l.supplied l.cells).trans_lt fit.relativeEnd
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z := readFrame_fixedSafe d f _ z w (by omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at head
  have safe : setup.fixedSafe w (readings pub) (.ofWords r m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,addressOpFits,addressOp,fs,hw]
    omega
  apply (setup.runFixed pub mac r m safe).mono le_rfl
  rintro z rfl
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 13 ∨ j = 16 at hj
    rcases hj with h|rfl
    · interval_cases j <;> simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        readFrame_fixedEval,Layout.regValue,Layout.fromFrame,Cube.HostScatter.Layout.fromFrame,
        NatState.ofWords,addressOp]
    · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,
        Layout.regValue,Layout.fromFrame,Layout.supplied,Cube.HostScatter.Layout.fromFrame,NatState.ofWords,addressOp]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,NatState.ofWords]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveFiber

/-! # Summing the true positive-mode exterior fibers and the independent pin guess -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open TeamContraction Routing
open scoped BigOperators Classical

variable {I A : Type*} [Fintype I] [AddCommMonoid A] {d : ℕ}

/-- The actual assigned-path type can depend on all raw guessed pin bits.
Rejected binary pins have zero residue contribution, while every encoded
index keeps precisely its own assigned paths. -/
theorem PinCodec.sum_decode_paths (codec : PinCodec I d) (Path : (Fin d → Bool) → Type*)
    [∀ b, Fintype (Path b)] (value : ∀ b, Path b → I → A) :
    (∑ b, ∑ a : Path b, (codec.decode b).elim 0 (value b a)) =
      ∑ i, ∑ a : Path (codec.encode i), value (codec.encode i) a i := by
  let f := fun i => ∑ a : Path (codec.encode i), value (codec.encode i) a i
  refine Eq.trans ?_ (codec.sum_decode f)
  apply Finset.sum_congr rfl
  intro b _
  cases h : codec.decode b with
  | none => simp
  | some i =>
    have eq := (codec.decode_eq_some b i).mp h
    subst b
    rfl

namespace PositiveFiber

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (live : Fin d → Bool) (codec : PinCodec I d)
    (Path : (Fin d → Bool) → Type*) [∀ b, Fintype (Path b)]
    (layout : ∀ b, Path b → WireLayout (R+1) r link)
    (banks : ∀ b a ext, WireSnapshots G live ext (layout b a) w)
    (fixed : ∀ b, Path b → Block (R+1))
    (header : ∀ b a, Fin (layout b a).header → Bool)
    (high payload : ∀ b, Path b → Fin (R+1) → Fin (R+1) → ℕ → Bool)

/-- The actual passing predicate for a completely assigned term, in the
prefix, source, relay and padding snapshots of each processor. -/
abbrev Passes (ext : Exterior R r link → Bool) (b : Fin d → Bool) (a : Path b) :=
  (banks b a ext).Passes (fixed b a) (header b a) (high b a) (payload b a)

/-- Even though every assignment chooses its own wire layout, program
snapshots and reader source memory, it contributes once, at its checked
shared exterior. Reduction modulo the prime may reject padded pin codes
after the native count is taken. -/
theorem sum {A : Type*} [AddCommMonoid A] (hw : 0 < w)
    (v : (Exterior R r link → Bool) → ∀ b, Path b → A) (amount : ∀ b, Path b → I → A)
    (read : ∀ ext b a, Passes G live Path layout banks fixed header high payload ext b a →
      v ext b a = (codec.decode b).elim 0 (amount b a)) :
    (∑ ext : Exterior R r link → Bool, ∑ b : Fin d → Bool, ∑ a : Path b,
      if Passes G live Path layout banks fixed header high payload ext b a then v ext b a else 0) =
    ∑ i, ∑ a : Path (codec.encode i), amount (codec.encode i) a i := by
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (codec.sum_decode_paths Path amount)
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  refine Eq.trans ?_ (sum_physical_snapshots hw (banks b a) (fixed b a) (header b a) (high b a)
    (payload b a) ((codec.decode b).elim 0 (amount b a)))
  apply Finset.sum_congr rfl
  intro ext _
  split <;> first | rfl | exact read ext b a ‹_›

end PositiveFiber
end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnTileOrdinal

/-! # The actual grouped field lane at a team, tile, and copy offset

An occupied field slot is read exactly at the grouped lane recorded by
the grid. The same statement detects every missing lane of the padded
last tile. All team and port coordinates use their genuine enumerations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical

variable {R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)

local notation "g" => blockWidth (r*n) V
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "teams" => teamBlocks groups copies count

/-- The inverse grouped lane lookup uses the same team and team-local
ordinal as the native physical tile run. -/
theorem groupedLane_iff (hg : 0 < g) (a : Fin groups × Fin V) (i : Fin copies) (j : Fin g)
    (p : PublicPort R r (G.program.length+t) link) :
    groupLane p = ⟨a,finProdFinEquiv (i,j)⟩ ↔
      p.1 = (teams).symm (a.1,i) ∧ (teamOrdinal p).val = a.2.val*g+j.val := by
  let u := teams p.1
  let slot := wiredLane G V hV p.2
  have physical : groupLane p = ⟨(u.1,slot.1),finProdFinEquiv (u.2,slot.2)⟩ := rfl
  have c := wiredLane_coordinates G hV p.2
  change slot.1.val = (teamOrdinal p).val/g ∧ slot.2.val = (teamOrdinal p).val%g at c
  constructor
  · intro eqn
    rw [physical] at eqn
    have hgroup := congrArg Sigma.fst eqn
    have hbit := finProdFinEquiv.injective (congrArg (fun k : Σ _ : Fin groups × Fin V, Fin (copies*g) => k.2) eqn)
    have team : u = (a.1,i) := Prod.ext (congrArg (fun z : Fin groups × Fin V => z.1) hgroup)
      (congrArg (fun z : Fin copies × Fin g => z.1) hbit)
    have tile : slot.1 = a.2 := congrArg Prod.snd hgroup
    have lane : slot.2 = j := congrArg Prod.snd hbit
    refine ⟨(teams).eq_symm_apply.mpr team,?_⟩
    calc
      (teamOrdinal p).val = (teamOrdinal p).val/g*g+(teamOrdinal p).val%g := (Nat.div_add_mod' ..).symm
      _ = a.2.val*g+j.val := by rw [← c.1,← c.2,tile,lane]
  · rintro ⟨ht,ho⟩
    have team : u = (a.1,i) := (teams).eq_symm_apply.mp ht
    have tile : slot.1 = a.2 := Fin.ext (c.1.trans ((Nat.div_eq_iff hg).mpr (by rw [ho]; have := j.isLt; omega)))
    have lane : slot.2 = j := Fin.ext (c.2.trans (by rw [ho]; simp [Nat.mod_eq_of_lt j.isLt]))
    rw [physical,team,tile,lane]

/-- The actual finite lookup classifies exactly the unique linked/free
slot that occupies a named old grouped incidence lane. -/
theorem lookup_grouped_iff (hg : 0 < g) (a : Fin groups × Fin V) (i : Fin copies) (j : Fin g)
    (s : TileRuns.Slot R r (G.program.length+t) link g) :
    TileRuns.lookup ((teams).symm (a.1,i)) a.2.val j = some s ↔
      groupLane (TileRuns.port R r (G.program.length+t) link g s) = ⟨a,finProdFinEquiv (i,j)⟩ :=
  (TileRuns.lookup_some ..).trans (groupedLane_iff G hV count hg a i j _).symm

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnFieldPortCover

/-! # Combining retained cable and free-word interval rows at a sewn site

Each unchanged physical cable has one affine interval. Each old grouped
port contributes its genuine local list of free, linked and zero intervals.
The source directory converts these word offsets to absolute old input
ordinals, including loop edges and zero-width words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped BigOperators Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (v : N.Site)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port v

/-- The actual old physical wire occupies one interval at its new named sparse row. -/
noncomputable def wireInterval (e : Incident N v) : Interval :=
  ⟨wireStart N oldEdge oldPort v e,N.width e.val,
    some (wireStart out edge port v ⟨.inl e.val,e.property⟩)⟩

/-- Relocate an individual port's within-word interval to the actual old incidence ordinal. -/
def atOffset (start : ℕ) (p : Interval) : Interval := ⟨start+p.oldStart,p.width,p.source⟩

local notation "wr" => wireInterval N lane B gw owner oldEdge oldPort edge port v
local notation "pr" => portStart N oldEdge oldPort v

/-- A true per-port interval cover and the one-to-one old wire rows together
cover the entire source map of the exterior-sewn private program. -/
theorem covers_port_words (chunks : Attached N v → List Interval)
    (cover : ∀ p, Covers (chunks p) (fun k : Fin (width p.val) => read₀ (ord (.inr ⟨p,k⟩)))) :
    Covers ((Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun p => (chunks p).map (atOffset (pr p)))) read₀ := by
  let list := (Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun p => (chunks p).map (atOffset (pr p)))
  have mem (p : Interval) (hp : p ∈ list) : (∃ e, wr e = p) ∨
      ∃ a q, q ∈ chunks a ∧ atOffset (pr a) q = p := by
    simpa [list,List.mem_flatMap,List.mem_map] using hp
  have wire (e : Incident N v) (k : Fin (N.width e.val)) :
      (read₀ (ord (.inl ⟨e,k⟩))).map Fin.val = some ((wireStart out edge port v ⟨.inl e.val,e.property⟩)+k.val) := by
    simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v ⟨.inl e.val,e.property⟩ k)
  constructor
  · intro p hp
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · exact wireEnd_le N oldEdge oldPort v e
    · exact (Nat.add_assoc _ _ _).trans_le ((Nat.add_le_add_left ((cover a).oldFit q hq) _).trans
        (portEnd_le N oldEdge oldPort v a))
  · intro p hp j hj
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · cases hj
      exact wireEnd_le out edge port v ⟨.inl e.val,e.property⟩
    · exact (cover a).newFit q hq j hj
  · intro p hp i hi k hk
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · let j : Fin (N.width e.val) := ⟨i,hi⟩
      have eqn : k = ord (.inl ⟨e,j⟩) := Fin.ext (hk.trans (wireOrdinal N oldEdge oldPort v e j).symm)
      exact eqn ▸ wire e j
    · let j : Fin (width a.val) := ⟨q.oldStart+i,(Nat.add_lt_add_left hi _).trans_le ((cover a).oldFit q hq)⟩
      have eqn : k = ord (.inr ⟨a,j⟩) := Fin.ext
        (hk.trans ((Nat.add_assoc _ _ _).trans (portOrdinal N oldEdge oldPort v a j).symm))
      rw [eqn]
      exact (cover a).agrees q hq i hi j rfl
  · intro k
    obtain ⟨word,rfl⟩ := (ord).surjective k
    rcases word with ⟨e,j⟩ | ⟨a,j⟩
    · exact ⟨wr e,List.mem_append_left _ (List.mem_map.mpr ⟨e,by simp,rfl⟩),j.val,j.isLt,wireOrdinal N oldEdge oldPort v e j⟩
    · obtain ⟨q,hq,i,hi,eqn⟩ := (cover a).covers j
      refine ⟨atOffset (pr a) q,List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,by simp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩),i,hi,?_⟩
      exact (portOrdinal N oldEdge oldPort v a j).trans ((congrArg (pr a+·) eqn).trans (Nat.add_assoc ..).symm)

/-- The actual emitted canonical row count is bounded by one row per old
incident edge plus the exact sum of the old port interval counts. -/
theorem port_words_count (chunks : Attached N v → List Interval)
    (cover : ∀ p, Covers (chunks p) (fun k : Fin (width p.val) => read₀ (ord (.inr ⟨p,k⟩)))) :
    (intervals read₀).length ≤ Fintype.card (Incident N v) + ∑ p, (chunks p).length := by
  have h := intervals_length_le read₀ _ (covers_port_words N lane B gw freeLane owner aligned oldEdge oldPort edge port v chunks cover)
  simpa [List.length_flatMap,List.map_map,Function.comp_def,Finset.sum_toList] using h

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalTileFree

/-! # Convexity of the free literal and pin lanes within one initial block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

variable {R r w link g : ℕ}
local notation "stride" => 2*w+R*link

private theorem free_outside (f : FreePort R r w) (p : Fin r) :
    (teamOrdinal (port R r w link g (.inl f))).val < p.val*stride+w ∨
    p.val*stride+w+R*link ≤ (teamOrdinal (port R r w link g (.inl f))).val := by
  obtain ⟨u,t,z⟩ := f
  have before (h : t < p) : (t.val+1)*stride ≤ p.val*stride :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  have after (h : p < t) : (p.val+1)*stride ≤ t.val*stride :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  rcases z with z | z
  · change (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inl z)))).val < _ ∨ _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inl z)))).val
    rw [publicPortEquiv_literal,teamOrdinal_val]
    dsimp only
    have hz := z.isLt
    rcases lt_trichotomy t p with h | rfl | h
    · have hb := before h; rw [Nat.succ_mul] at hb; omega
    · omega
    · have hb := after h; rw [Nat.succ_mul] at hb; omega
  · change (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inr z)))).val < _ ∨ _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inr z)))).val
    rw [publicPortEquiv_pin,teamOrdinal_val]
    dsimp only
    have hz := z.isLt
    rcases lt_trichotomy t p with h | rfl | h
    · have hb := before h; rw [Nat.succ_mul] at hb; omega
    · omega
    · have hb := after h; rw [Nat.succ_mul] at hb; omega

private theorem cable_inside (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    let a := (teamOrdinal (port R r w link g (.inr (s,⟨c,j⟩)))).val
    c.1.2.val*stride+w ≤ a ∧ a < c.1.2.val*stride+w+R*link := by
  change _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val ∧
    (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val < _
  rw [publicPortEquiv_exterior,teamOrdinal_val]
  have rank := Nat.mul_le_mul_right link (Nat.succ_le_of_lt (fieldRank c.1.1 s).isLt)
  rw [Nat.succ_mul] at rank
  have hj := (pieceOffset _ _ c j).isLt
  dsimp only
  omega

/-- Literal and pin ranges form at most one free run inside a tile no wider than a partner field.
The pin suffix of one processor and the literal prefix of the next use consecutive free lanes. -/
theorem free_between (small : g ≤ link) (u : Fin (R+1)) (tile : ℕ) {i j k : Fin g} (hi : i ≤ j) (hk : j ≤ k)
    (a b : FreePort R r w)
    (ha : lookup (link := link) u tile i = some (.inl a)) (hb : lookup (link := link) u tile k = some (.inl b)) :
    ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f) := by
  obtain ⟨_,eA⟩ := (lookup_some ..).mp ha
  obtain ⟨_,eB⟩ := (lookup_some ..).mp hb
  have hi' : i.val ≤ j.val := hi
  have hk' : j.val ≤ k.val := hk
  cases H : lookup (r := r) (w := w) (link := link) u tile j with
  | none =>
    have h := (lookup_none ..).mp H
    have hB := (teamOrdinal (port R r w link g (.inl b))).isLt
    omega
  | some f =>
    rcases f with f | ⟨s,c,t⟩
    · exact ⟨f,rfl⟩
    obtain ⟨_,eT⟩ := (lookup_some ..).mp H
    obtain ⟨t₁,t₂⟩ := cable_inside s c t
    obtain left | left := free_outside (link := link) (g := g) a c.1.2 <;>
      obtain right | right := free_outside (link := link) (g := g) b c.1.2
    all_goals
      have hR := (fieldRank c.1.1 s).isLt
      have cap := Nat.mul_le_mul_right link (show 1 ≤ R by omega)
      rw [Nat.one_mul] at cap
      have fit := k.isLt
      omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentNormalize

/-! # Coalescing compatible fragments in one physical site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open scoped Classical

/-- Site-local action of one sparse predecessor record on the already compacted suffix. -/
def prependRun (p : Interval) : List Interval → List Interval
  | [] => [p]
  | q::qs => if p.oldStart+p.width = q.oldStart ∧ p.source.map (·+p.width) = q.source then
      ⟨p.oldStart,p.width+q.width,p.source⟩ :: qs else p::q::qs

/-- Chronological interval list obtained by merging only adjacent continuing words. -/
def localRuns (xs : List Interval) := xs.foldr prependRun []

variable {old next : ℕ} (read : Fin old → Option (Fin next))

/-- Joining two continuing descriptors retains their entire partial lane map. -/
private theorem join_good {p q : Interval} (pg : Good read p) (qg : Good read q)
    (atNext : p.oldStart+p.width = q.oldStart) (src : p.source.map (·+p.width) = q.source) :
    Good read ⟨p.oldStart,p.width+q.width,p.source⟩ := by
  intro i hi k hval
  change i < p.width+q.width at hi
  change k.val = p.oldStart+i at hval
  by_cases pre : i < p.width
  · exact pg i pre k hval
  · have h := qg (i-p.width) (by omega) k (by omega)
    change (read k).map Fin.val = p.source.map (·+i)
    rw [←src] at h
    cases a : p.source <;> simp only [a,Option.map_none,Option.map_some] at h ⊢
    · exact h
    · exact h.trans (congrArg some (by omega))

private structure Maximal (k : ℕ) (runs : List Interval) : Prop where
  tiles : Partition old k runs
  positive : ∀ p ∈ runs, 0 < p.width
  good : ∀ p ∈ runs, Good read p
  separate : runs.IsChain (fun p q => label p ≠ label q)

private theorem prepend_maximal (p : Interval) (tail : List Interval)
    (room : p.oldStart+p.width ≤ old) (positive : 0 < p.width) (pg : Good read p)
    (h : Maximal read (p.oldStart+p.width) tail) :
    Maximal read p.oldStart (prependRun p tail) := by
  cases tail with
  | nil =>
    exact ⟨⟨rfl,room,h.tiles⟩,by simpa [prependRun] using positive,by simpa [prependRun] using pg,List.isChain_singleton _⟩
  | cons q qs =>
    obtain ⟨loc,qroom,tiled⟩ := h.tiles
    have qw := h.positive q List.mem_cons_self
    have qg := h.good q List.mem_cons_self
    by_cases comp : p.oldStart+p.width=q.oldStart ∧ p.source.map (·+p.width)=q.source
    · rw [prependRun,ite_eq_left comp]
      let r := (⟨p.oldStart,p.width+q.width,p.source⟩ : Interval)
      have endEq : r.oldStart+r.width = q.oldStart+q.width := by dsimp [r]; omega
      have rg := join_good read pg qg comp.1 comp.2
      have labelEq : label r = label q := (label_eq_iff p q loc).2 comp.2
      refine ⟨⟨rfl,endEq ▸ qroom,endEq ▸ tiled⟩,?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · change 0 < p.width+q.width; omega
        · exact h.positive z (List.mem_cons_of_mem q hz)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact rg
        · exact h.good z (List.mem_cons_of_mem q hz)
      · cases qs with
        | nil => exact List.isChain_singleton _
        | cons a rest =>
          have chain := List.isChain_cons_cons.mp h.separate
          exact List.isChain_cons_cons.mpr ⟨labelEq ▸ chain.1,chain.2⟩
    · rw [prependRun,ite_eq_right comp]
      refine ⟨⟨rfl,room,h.tiles⟩,?_,?_,List.isChain_cons_cons.mpr ⟨?_,h.separate⟩⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact positive
        · exact h.positive z hz
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact pg
        · exact h.good z hz
      · exact fun eqn => comp ⟨loc.symm,(label_eq_iff p q loc).mp eqn⟩

private theorem normalize_maximal (xs : List Interval) (k : ℕ) (tiles : Partition old k xs)
    (positive : ∀ p ∈ xs, 0<p.width) (good : ∀ p ∈ xs, Good read p) :
    Maximal read k (localRuns xs) := by
  induction xs generalizing k with
  | nil => exact ⟨tiles,by simp [localRuns],by simp [localRuns],List.isChain_nil⟩
  | cons p ps ih =>
    obtain ⟨loc,room,rest⟩ := tiles
    subst k
    exact prepend_maximal read p (localRuns ps) room (positive p List.mem_cons_self) (good p List.mem_cons_self)
      (ih _ rest (fun q hq => positive q (List.mem_cons_of_mem p hq)) (fun q hq => good q (List.mem_cons_of_mem p hq)))

/-- The site-local sparse merge returns exactly the canonical ordered zero and equality intervals. -/
theorem localRuns_eq (xs : List Interval) (tiles : Partition old 0 xs)
    (positive : ∀ p ∈ xs, 0 < p.width) (good : ∀ p ∈ xs, Good read p) :
    localRuns xs = intervals read := by
  have h := normalize_maximal read xs 0 tiles positive good
  exact canonical_of_partition read _ h.tiles h.positive h.good h.separate

/-- Dropping width-zero reservations preserves the exact starting positions and coverage.
This includes a zero-size predecessor and any number of consecutive empty slots. -/
theorem Partition.filter_positive (xs : List Interval) (k : ℕ) (h : Partition old k xs) :
    Partition old k (xs.filter fun p => decide (0<p.width)) := by
  induction xs generalizing k with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨loc,room,rest⟩ := h
    by_cases pos : 0<p.width
    · simp only [List.filter_cons,decide_eq_true pos,ite_true]
      exact ⟨loc,room,ih _ rest⟩
    · have eqn : p.oldStart+p.width=k := by omega
      simp only [List.filter_cons,decide_eq_false pos,Bool.false_eq_true,ite_false]
      exact eqn ▸ ih _ rest

/-- For an unfiltered physical directory, first remove the empty slots. The positive
fragments then merge to the canonical rows even if two continuations surrounded empty slots. -/
theorem filter_localRuns_eq (xs : List Interval) (tiles : Partition old 0 xs)
    (good : ∀ p ∈ xs, Good read p) : localRuns (xs.filter (fun p => decide (0<p.width))) = intervals read :=
  localRuns_eq read _ (Partition.filter_positive _ _ tiles)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    (fun p h => good p (List.mem_filter.mp h).1)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentPairGate

/-! # Gate circuit joining two exterior partial translations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord)

namespace PairGate

/-- Two physical fragment slots. -/
abbrev Raw (w : ℕ) := Bool × Column w

/-- The two slots together with the three sums for the old end, merged width and source end. -/
abbrev Mid (w : ℕ) := Raw w ⊕ (Fin 3 × Fin w)

variable {w : ℕ}

/-- An operand of the address adder. -/
def inputWord (b : Bool) (k : Fin 4) (j : Fin w) : Expr (Raw w) := .input (b,.inr (k,j))

/-- Offset fields advance by the left width. The width field adds the two widths. -/
def sumBit (k : Fin 3) (j : Fin w) : Expr (Raw w) :=
  addWord (inputWord false k.succ) (inputWord (decide (k = 1)) 2) j

/-- Preserve each original pin beside the sums. -/
def loadBit : Mid w → Expr (Raw w)
  | .inl p => .input p
  | .inr (k,j) => sumBit k j

/-- Stage the address sums before comparing their binary values. -/
noncomputable def loaded (w : ℕ) : Frame (Raw w) (Mid w) := (Frame.initial id).step loadBit

/-- A live or source-presence flag on the comparison bus. -/
def flag (b t : Bool) : Expr (Mid w) := .input (.inl (b,.inl t))

/-- One original binary field on the comparison bus. -/
def rawWord (b : Bool) (k : Fin 4) (j : Fin w) : Expr (Mid w) := .input (.inl (b,.inr (k,j)))

/-- An address sum on the comparison bus. -/
def sumWord (k : Fin 3) (j : Fin w) : Expr (Mid w) := .input (.inr (k,j))

/-- Both intervals are clamps, or the right translation starts where the left one ends. -/
def sameSource : Expr (Mid w) :=
  .or (.and (.not (flag false true)) (.not (flag true true)))
    (.and (flag false true) (.and (flag true true) (eqWord (sumWord 2) (rawWord true 3))))

/-- Live adjacent intervals of a single site continuing the same partial translation. -/
def merge : Expr (Mid w) :=
  .and (flag false false) (.and (flag true false)
    (.and (eqWord (rawWord false 0) (rawWord true 0))
      (.and (eqWord (sumWord 0) (rawWord true 1)) sameSource)))

/-- The merged width goes into the left slot and the absorbed right slot is disabled. -/
def outputBit : Raw w → Expr (Mid w)
  | (true,.inl false) => .and (flag true false) (.not merge)
  | (false,.inr (k,j)) =>
    if k = 2 then mux merge (sumWord 1 j) (rawWord false k j) else rawWord false k j
  | p => .input (.inl p)

end PairGate

/-- One physical two-slot coalescing circuit. -/
noncomputable def pair (w : ℕ) : Frame (Bool × Column w) (Bool × Column w) :=
  (PairGate.loaded w).step PairGate.outputBit

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentCanonical

/-! # Canonical zero source word for a clamped physical interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

private def zeroClamp (z : Pin n w) : Expr (Pin n w) :=
  match z.2 with
  | .inr (k,j) => if k = 3 then .and (.input (z.1,.inl true)) (.input (z.1,.inr (k,j))) else .input z
  | .inl _ => .input z

/-- A clamp writes a physical zero operand into its unused source position. -/
noncomputable def canonical (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (Frame.initial id).step zeroClamp

/-- Only the existing source bits need one gate each to clear clamped words. -/
theorem canonical_size : (canonical n w).size ≤ n*(2+4*w)*3 := by
  have h (z : Pin n w) : (zeroClamp z).size ≤ 3 := by
    rcases z with ⟨i,c|⟨k,j⟩⟩
    · change 1 ≤ 3; decide
    · by_cases h : k=3 <;> simp [zeroClamp,h,StatementCircuit.Expr.size]
  simpa only [canonical,Frame.initial_size,Nat.zero_add,Pin,Column,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] using Frame.step_size_le (Frame.initial (id : Pin n w → _)) zeroClamp 3 h

private theorem flags (x : Pin n w → Bool) (i : Fin n) (b : Bool) :
    (canonical n w).eval x (i,.inl b) = x (i,.inl b) := by
  simp [canonical,zeroClamp,StatementCircuit.Expr.eval]

private theorem values (x : Pin n w → Bool) (i : Fin n) (k : Fin 4) :
    word (fun j => (canonical n w).eval x (i,j)) k =
      if k=3 ∧ x (i,.inl true)=false then 0 else word (fun j => x (i,j)) k := by
  have zero : ∀ w, value (fun _ : Fin w => false) = 0 := by
    intro w
    induction w with
    | zero => rfl
    | succ w ih => simpa [value] using ih
  by_cases hk : k=3 <;> cases hb : x (i,.inl true) <;>
    simp [word,canonical,zeroClamp,StatementCircuit.Expr.eval,hk,hb,zero]

/-- Every nonsourced output has a literal numerical zero in its source column. -/
theorem canonical_clamp (x : Pin n w → Bool) (i : Fin n) (clamp : (canonical n w).eval x (i,.inl true)=false) :
    word (fun j => (canonical n w).eval x (i,j)) 3 = 0 := by
  rw [flags] at clamp
  simp [values,clamp]

/-- Clearing the ignored physical operand preserves the entire decoded chronology. -/
theorem canonical_list (x : Pin n w → Bool) : list ((canonical n w).eval x) = list x := by
  apply List.filterMap_congr
  intro i _
  simp only [active,parse,parseRow,flags,values]
  have h₀ : (0 : Fin 4) ≠ 3 := by decide
  have h₁ : (1 : Fin 4) ≠ 3 := by decide
  have h₂ : (2 : Fin 4) ≠ 3 := by decide
  by_cases h : x (i,.inl true) = true <;> simp [h,h₀,h₁,h₂]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentScan

/-! # Sparse right-to-left coalescing of adjacent physical intervals

Only the first two slots of a suffix are updated. The whole older suffix
passes through on its existing wires, so each new position charges one
two-fragment circuit regardless of the number of physical lanes it spans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))
local notation3 "Joint" => Pin (n+2) w ⊕ Pin (n+1) w

private def pairInput (z : Bool × Column w) : Joint :=
  if z.1 then .inr (0,z.2) else .inl (0,z.2)

private def deliver (z : Pin (n+2) w) : Joint ⊕ (Bool × Column w) :=
  Fin.cases (.inr (false,z.2))
    (fun i => Fin.cases (.inr (true,z.2)) (fun k => .inl (.inr (k.succ,z.2))) i) z.1

/-- Add one raw fragment at the left of a previously coalesced physical suffix. -/
noncomputable def advance (prior : Frame (Pin (n+1) w) (Pin (n+1) w)) :
    Frame (Pin (n+2) w) (Pin (n+2) w) :=
  let past := prior.subst (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2)))
  let edge := p.subst (Frame.initial (pairInput (n := n)))
  (edge.withInput.select deliver).subst past.withInput

/-- Each physical sparse position charges one pair of interval headers. -/
noncomputable def scan : (n : ℕ) → Frame (Pin n w) (Pin n w)
  | 0 => Frame.initial id
  | 1 => Frame.initial id
  | n+2 => advance p (scan (n+1))

/-- The coalescing pass uses at most one local pair circuit per reserved fragment. -/
theorem scan_size (n : ℕ) : (scan p n).size ≤ n*p.size := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    cases n with
    | zero => simp [scan]
    | succ n =>
      calc
        _ = (scan p (n+1)).size+p.size := by simp only [scan,advance,Frame.subst_size,Frame.initial_size,
          Frame.select_size,Frame.withInput_size,Nat.zero_add]
        _ ≤ (n+1)*p.size+p.size := Nat.add_le_add_right ih _
        _ = _ := (Nat.succ_mul (n+1) p.size).symm

/-- Remove the leftmost physical slot by fixed input wiring. -/
def tail (x : Pin (n+1) w → Bool) : Pin n w → Bool := fun z => x (z.1.succ,z.2)

/-- The decoded chronological input splits at the first reserved slot. -/
theorem list_cons (x : Pin (n+1) w → Bool) :
    list x = (read (fun j => x (0,j))).toList ++ list (tail x) := by
  simp only [list,List.finRange_succ,List.filterMap_cons,List.filterMap_map,Function.comp_def]
  cases h : x (0,.inl false) <;> simp [active,read,h,tail,parse] <;> rfl

private def input (x : Pin (n+2) w → Bool) (y : Pin (n+1) w → Bool) : Bool × Column w → Bool :=
  fun z => if z.1 then y (0,z.2) else x (0,z.2)

private theorem advance_bit (prior : Frame (Pin (n+1) w) (Pin (n+1) w)) (x : Pin (n+2) w → Bool) :
    let y := prior.eval (tail x)
    let joined := p.eval (input x y)
    ∀ i : Fin (n+2), ∀ j, (advance p prior).eval x (i,j) =
      Fin.cases (joined (false,j)) (fun k => Fin.cases (joined (true,j)) (fun r => y (r.succ,j)) k) i := by
  intro y joined i j
  let f := prior.subst (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2)))
  have prev (r : Pin (n+1) w) : f.eval x r = y r := by
    have eqn : (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2))).eval x = tail x :=
      funext (Frame.initial_eval _ _)
    exact (Frame.subst_eval ..).trans (congrArg (fun a => prior.eval a r) eqn)
  have dat : (Frame.initial (pairInput (w := w) (n := n))).eval (f.withInput.eval x) = input x y := by
    funext z
    rcases z with ⟨b,j⟩
    cases b <;> simp [pairInput,input,Frame.initial_eval,prev]
  have bit (b : Bool) : (p.subst (Frame.initial (pairInput (n := n)))).eval (f.withInput.eval x) (b,j) =
      joined (b,j) := by rw [Frame.subst_eval,dat]
  rw [advance,Frame.subst_eval]
  change ((p.subst (Frame.initial (pairInput (n := n)))).withInput.select deliver).eval (f.withInput.eval x) (i,j) = _
  induction i using Fin.cases with
  | zero => simpa only [deliver,Fin.cases_zero,Frame.select_eval,Frame.withInput_eval_inr] using bit false
  | succ i =>
    induction i using Fin.cases with
    | zero => simpa only [deliver,Fin.cases_succ,Fin.cases_zero,Frame.select_eval,Frame.withInput_eval_inr] using bit true
    | succ r => simpa only [deliver,Fin.cases_succ,Frame.select_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr] using prev (r.succ,j)

/-- True sparse rows occupy a prefix of the sorted physical array. -/
def Compact {n w : ℕ} (x : Pin n w → Bool) : Prop :=
  ∀ i j : Fin n, i ≤ j → active x j = true → active x i = true

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceTuple

/-! # The unit tag indexes exactly the accepted physical unit tuple

The unit summand has no private guesses. The product of the local trace indices
therefore tests the all-zero exterior assignment and the true reference column,
and every such tuple carries field weight one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator ProcessorSlots
open scoped BigOperators Classical

variable {F : Type*} [Field F] {R r d w link : ℕ}

/-- Assemble local trace bijections before summing. Only the reference column on
team zero matters, even if the other teams' literal packets have different reference columns. -/
theorem unitTuple_decode {ι S : Type*} (M : Fin (R+1) → MachineInput w S)
    (bnd : ∀ u, Bounds r (M u).inputSize)
    (weight : ∀ u, NativePath (M u) (bnd u).ticks (bnd u).burst (bnd u).privateClock → F)
    (pin : Fin d → Bool) (ref : Fin (R+1) → Fin d → Bool) (ext : Exterior R r link → Bool)
    (localData : ∀ u, Nonempty (NativePath (M u) (bnd u).ticks (bnd u).burst
      (bnd u).privateClock ≃ PLift (LocalUnit u pin (ref u) ext)) ∧ ∀ p, weight u p = 1) :
    ∃ E : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0} ≃
      {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref 0},
      ∀ p, (E p).val = none ∧ tuplePathWeight (M := M) (b := bnd) weight p.val = 1 := by
  have equiv (u) := Classical.choice (localData u).1
  have unitValue (p : NativeTuple M bnd) : tuplePathWeight (M := M) (b := bnd) weight p = 1 := by
    simp [tuplePathWeight, fun u => (localData u).2 (p u)]
  have common : (∀ u, LocalUnit u pin (ref u) ext) ↔ ext = (fun _ => false) ∧ pin = ref 0 := by
    rw [← forall_localUnit pin (ref 0) ext]
    constructor <;> intro h u <;> exact ⟨(h u).1,fun hu => by subst u; exact (h 0).2 rfl⟩
  let encode (p : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0}) :
      {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref 0} :=
    ⟨none,rfl,common.mp fun u => (equiv u (p.val u)).down⟩
  refine ⟨Equiv.ofBijective encode ⟨?_,?_⟩, fun p => ⟨rfl,unitValue p.val⟩⟩
  · intro x y _
    apply Subtype.ext
    funext u
    exact (equiv u).injective (Subsingleton.elim ..)
  · rintro ⟨tag,htag,hOK⟩
    subst tag
    let p : NativeTuple M bnd := fun u => (equiv u).symm ⟨common.mpr hOK u⟩
    exact ⟨⟨p,(unitValue p).trans_ne one_ne_zero⟩,Subtype.ext rfl⟩

/-- Numeric and address placement conditions for a single actual zero-tag packet.
All local trace bijections are derived from these physical frame checks. -/
structure UnitPacketPlacement (pkt : ReferencePacket w d) (f : BroadcastFrame) (L : Layout)
    (fields : ProcessorFields L) (pub : Arg → Word w) (A : AdviceLayout) (offset ticks : ℕ) : Prop where
  /-- The true public operands encode the fixed boot layout. -/
  scalar : PacketFrame L f A pkt.entry.length w (fun _ => 0) (operand pub)
  /-- The broadcast region is in word-address range. -/
  broadcast : f.Fits w (pub 0).val
  /-- The literal-advice region and its source are disjoint and in range. -/
  advice : A.Fits f w (pub 0).val
  /-- The extended boot frame fits the allocated words. -/
  extension : ExtendedFrame.Fits w (pub 0).val A.dst pkt.entry.length
  /-- The advised data start at the actual compiled site offset. -/
  location : A.offset = offset
  /-- All packet bits fit in the literal-advice region. -/
  capacity : pkt.bits.length ≤ A.count
  /-- The reference column is read from the decoded packet. -/
  reference : L.starbase = A.dst+pkt.offset
  /-- The physical reference branch bit is zero. -/
  zeroTag : readings (processorMemory fields w) (f.addr f.partner 0) = 0
  /-- Stride and count fit the architectural register width. -/
  stride : L.stride < 2^w
  /-- The flattened pin slots fit a single register. -/
  count : L.count < 2^w
  /-- The live column fits the flattened processor slots. -/
  room : L.width ≤ L.count
  /-- The broadcast preserves the advised column. -/
  separate : L.starbase+d ≤ f.dst ∨ f.dst+f.header ≤ L.starbase
  /-- The owner can address every bit of both columns. -/
  pins : L.team = 0 → IdentityFits L w
  /-- All three boot phases and the zero-tag check fit the charged clock. -/
  time : packetUnitBudget A.count w f L ≤ ticks

variable {pc reg k routines m g a n e m' g' : ℕ} {Q Γ Q' Γ' : Type} [Fintype Q]

/-- Direct unit summand of the finite diagonal: the accepted bounded native tuples
of the actual assembled processors on a zero tag are indexed by the single unit tag
exactly on the zero exterior and matching column. -/
theorem jointPacket_unitTuple {ι : Type*} (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → TeamSite.Macro Q Γ m g) (S : SiteData R r reg k w a)
    (pack : Fin (R+1) → ReferencePacket w d) (fit : Fits P lib r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : Fin (R+1) → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (bank : Fin (R+1) → Bank w)
    (A : Fin (R+1) → AdviceLayout) (eval : Code) (fallsThrough : eval.withoutAccept = true)
    (nativeLib : Fin 8 → TeamSite.Macro Q' Γ' m' g') (ret : FieldProcessor.Returns Q' Γ' F m' 8)
    (fuel : ℕ) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L (u) := G.pinLayout u (ibase u) (hbase u) (starbase u)
    let f (u) := G.transferFrame u (header u) (dst u)
    let fields (u) := G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
    let mac := TeamSiteEvents.macros nativeLib fuel
    let M (u) := processorMachine (withStartup eval) (pub u) mac (bank u) (fields u)
    ∀ bnd : ∀ u, Bounds r (M u).inputSize,
      (∀ u, UnitPacketPlacement (pack u) (f u) (L u) (fields u) (pub u) (A u)
        (adviceOffset P lib r w n) (bnd u).ticks) →
      let weight (u) (p : NativePath (M u) (bnd u).ticks (bnd u).burst (bnd u).privateClock) :=
        FieldProcessor.pathProduct (withStartup eval).program (pub u) nativeLib ret fuel ⟨0,bank u⟩ p.val
      ∃ E : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0} ≃
        {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = (pack 0).reference},
        ∀ p, (E p).val = none ∧ tuplePathWeight (M := M) (b := bnd) weight p.val = 1 := by
  intro G L f fields mac M bnd place weight
  apply unitTuple_decode M bnd weight pin (fun u => (pack u).reference) ext
  intro u
  let h := place u
  exact jointPacket_unit_trace P lib S pack link n e fit u pin ext (header u) (dst u) (ibase u)
    (hbase u) (starbase u) (pub u) nativeLib ret fuel (bank u) (A u) eval fallsThrough
    (bnd u).ticks (bnd u).burst (bnd u).privateClock h.scalar h.broadcast h.advice h.extension
    h.location h.capacity h.reference h.zeroTag h.stride h.count h.room h.separate
    (fun eq => h.pins (congrArg Fin.val eq)) h.time

/-- Identify the decoded unit fiber with the `none` summand in the finite
branch count. The selected data pin equals the reference on its owner. -/
def unitTagsEquiv {ι : Type*} {Edge : Type} {t inner : ℕ} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} (ref : Fin d → Bool) (same : pin = ref)
    (layout : ι → Routing.WireLayout (R+1) r link)
    (banks : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (fixed : ι → Routing.Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F)
    (ext : Exterior R r link → Bool) :
    {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref} ≃
    {tag : Option ι // tag = none ∧ branchPasses layout banks fixed header high payload ext tag ∧
      branchWeight value tag ≠ 0} :=
  Equiv.subtypeEquivRight fun tag => by
    cases tag with
    | none =>
      change (_ ∧ ext = _ ∧ pin = ref) ↔ (_ ∧ (∀ u, LocalUnit u pin pin ext) ∧ (1:F) ≠ 0)
      simp [forall_localUnit, same]
    | some => simp

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end
