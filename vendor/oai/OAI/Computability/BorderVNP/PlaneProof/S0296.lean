module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0286
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0138
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0275
public import OAI.Computability.BorderVNP.PlaneProof.S0287

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorRegions

/-! # Neutral raw-input and final-sorting phases of the finite-field processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open FieldStack (AllNext allNext_rename)
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

private theorem allNext_map {K L S T : Type} (op : StackOp K S) (ports : K → L) (labels : S → T) (A : T → Prop) :
    AllNext A (op.rename ports labels) ↔ AllNext (A ∘ labels) op := by cases op <;> rfl

private def startupRegion {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.startup ..) => True
  | .block _ | .close .. | .sort .. | .reject => False
  | _ => True

private theorem startup_closed (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (q : Processor.Label P Q m g) (h : ¬ startupRegion q) :
    AllNext (fun z => ¬startupRegion z) (Processor.code P lib q) := by
  cases q with
  | block q =>
    cases q with
    | startup _ _ => exact (h trivial).elim
    | loop last q =>
      simp only [Processor.code,allNext_map]
      cases q <;> simp only [Endpoint.code] <;> first
        | exact allNext_rename _ _ _ _ (fun _ => id)
        | exact id
    | finish sg q =>
      simp only [Processor.code,allNext_map]
      cases q <;> simp only [Endpoint.code] <;> first
        | exact allNext_rename _ _ _ _ (fun _ => id)
        | (rename_i ok; cases ok <;> exact id)
    | done _ => exact id
    | invalid => trivial
  | close _ _ => apply allNext_rename; intro z; cases z <;> exact id
  | sort _ _ => exact allNext_rename _ _ _ _ (fun _ => id)
  | reject => trivial
  | _ => exact (h trivial).elim

/-- The raw-input prelude cannot visit a private call before reaching the
startup decoder. Its original concrete run has the very same accumulator. -/
theorem prelude_lift (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) {last s out n}
    (h : StackRuns (Processor.code P lib) n Processor.start s (Processor.beginBlock last) out) (bits : List Bool) :
    StackRuns (replay (code P lib weights)) n ((Processor.start,Fintype.equivFin F acc),bits) s
      ((Processor.beginBlock last,Fintype.equivFin F acc),bits) out := by
  apply FieldStack.neutral_backward _ _ startupRegion acc _ (startup_closed P lib) (replay_segment h bits) trivial
  intro q hq
  cases q with
  | block q => cases q <;> first | rfl | exact hq.elim
  | _ => rfl

private def sortRegion {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.done _) | .close .. | .sort .. | .reject => True
  | _ => False

/-- Once the endpoint has returned, the complete physical record closure and both
sorting lanes keep their actual elapsed time, checks and field element. -/
theorem sorter_lift (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) {sg s q out bits rest n}
    (h : StackRuns (replay (Processor.code P lib)) n (.block (.done sg),bits) s (q,rest) out) :
    StackRuns (replay (code P lib weights)) n ((.block (.done sg),Fintype.equivFin F acc),bits) s
      ((q,Fintype.equivFin F acc),rest) out := by
  apply FieldStack.neutral_forward _ _ sortRegion acc _ _ h trivial
  · intro z hz
    cases z with
    | block z => cases z <;> first | rfl | exact hz.elim
    | _ => rfl
  · intro z hz
    cases z with
    | block z => cases z <;> first | exact hz.elim | trivial
    | close _ _ => apply allNext_rename; intro b; cases b <;> trivial
    | sort _ _ => exact allNext_rename _ _ _ _ (fun _ => trivial)
    | reject => trivial
    | _ => exact hz.elim

/-- Install the field-weighted endpoint at the real frame and site ports, preserving
the field product through its physical ingress and egress. -/
theorem endpoint_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    {t q acc bits localBank q' acc' rest out}
    (h : StackRuns (replay (endpointCode P lib weights)) t ((q,acc),bits) localBank ((q',acc'),rest) out)
    (s : Stacks (TeamSite.Layout.Port r k (m*g))) (ready : s ∘ Processor.endpoint = localBank) :
    StackRuns (replay (code P lib weights)) t ((.block q,acc),bits) s ((.block q',acc'),rest)
      (installStacks Processor.endpoint s out) := by
  let label := fun z : FieldStack.ProductState (Endpoint.Label P Q m g) F => (Processor.Label.block z.1,z.2)
  have lift := TeamLink.replay_lift h (code P lib weights) Processor.endpoint Processor.endpoint_injective label s (by
    rintro ⟨z,i⟩ hz
    have eq : Processor.code P lib (.block z) = (Endpoint.code P lib z).rename Processor.endpoint .block := by
      cases z <;> first | rfl | simp [endpointCode,FieldStack.productCode,Endpoint.code,StackOp.returns] at hz
    have hf : factor lib weights (Processor.Label.block z) = endpointFactor lib weights z := by
      cases z with
      | loop _ z => cases z <;> rfl
      | _ => rfl
    simp only [label,code,endpointCode,FieldStack.productCode,hf,eq]
    cases Endpoint.code P lib z <;> rfl)
  rwa [installStacks_eq Processor.endpoint_injective s localBank (congrFun ready)] at lift

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyOperandWriter

/-! # Writing native operand and reference arrays for each compact report block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Read the actual marked count for a unary bundle or the two fixed count dimensions,
and install the first of the two array loops. -/
def start (k : Kind) : Code := .seq (match k with
  | .count => .block [.copy 14 10,.binary .mul 13 10 11]
  | .unary => .block [.load 14 20,.binary .mul 14 14 21,.copy 13 14])
  (.block [.constant 40 0,.copy 41 13,.copy 42 31,.constant 43 1])

/-- Each row occupies five words in the operand array. -/
def next : Code := .block [.constant 40 0,.constant 46 5,.binary .mul 41 46 14,.copy 42 30,.constant 43 1]

/-- Advance the four cursors for the following cell or bundle. -/
def finish : Code := .block [.constant 46 5,.binary .mul 46 46 14,.binary .add 30 30 46,
  .binary .add 31 31 13,.binary .add 32 32 14,.binary .add 22 22 13]

/-- The two arrays are generated through scalar stores at the owner's current cursors. -/
def writer (k : Kind) : Code := .block [start k,array (refExpr k),next,array (fieldExpr k),finish]

/-- Physical state after the reference words followed by all five-word descriptors. -/
def Frame.image (f : Frame) (k : Kind) (m : ℕ → ℕ) : ℕ → ℕ :=
  written f.descriptors (f.field k) (written f.refs (f.refValue k) m (f.nrefs k)) (5*f.nrows k)

/-- Only a unary block consumes the dynamically decoded mark count. -/
def Frame.countAt (f : Frame) (k : Kind) (m : ℕ → ℕ) : Prop :=
  match k with | .count => True | .unary => m f.side=f.marked

/-- Native upper bound, including every expression and all loop guard ticks. -/
def Frame.cost (f : Frame) (k : Kind) : ℕ := (start k).slots+
  (f.nrefs k*((refExpr k).slots+save.slots+1)+1)+next.slots+
  (5*f.nrows k*((fieldExpr k).slots+save.slots+1)+1)+finish.slots

private theorem loaded_congr (f : Frame) (r t : Reg → ℕ) (h : f.Loaded r)
    (eq : ∀ j : Reg, j.val<40 → j≠13 → j≠14 → t j=r j) : f.Loaded t := by
  obtain ⟨a,b,c,d,e,g,i,l,n,p⟩ := h
  constructor <;> first | exact (eq _ (by decide) (by decide) (by decide)).trans a
                        | exact (eq _ (by decide) (by decide) (by decide)).trans b
                        | exact (eq _ (by decide) (by decide) (by decide)).trans c
                        | exact (eq _ (by decide) (by decide) (by decide)).trans d
                        | exact (eq _ (by decide) (by decide) (by decide)).trans e
                        | exact (eq _ (by decide) (by decide) (by decide)).trans g
                        | exact (eq _ (by decide) (by decide) (by decide)).trans i
                        | exact (eq _ (by decide) (by decide) (by decide)).trans l
                        | exact (eq _ (by decide) (by decide) (by decide)).trans n
                        | exact (eq _ (by decide) (by decide) (by decide)).trans p

private def ready (r : Reg → ℕ) (dst len : ℕ) : Prop := r 40=0 ∧ r 41=len ∧ r 42=dst ∧ r 43=1

private theorem start_ok (f : Frame) (k : Kind) (w : ℕ) (fit : f.Fits k w)
    (pub : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (h : f.Loaded r) (header : f.countAt k m) :
    (start k).safeReadOnly w pub m r ∧
      let t := (start k).evalNat pub m r
      ready t f.refs (f.nrefs k) ∧ t 13=f.nrefs k ∧ t 14=f.nrows k := by
  obtain ⟨_,g,width,_,side,b,_,_,refs,_⟩ := h
  have small := fit.small
  have hw : w≠0 := by rintro rfl; simp at small
  have re := fit.refsEnd
  cases k <;> simp_all [start,ready,Frame.nrefs,Frame.nrows,Frame.countAt,Code.block,Code.safeReadOnly,
    Code.evalNat,Function.update,addressOpFits,addressOp] <;> omega

/-- Both count and unary loops operate on the actual dynamic marked count and write
the exact numerical pointer tables subsequently consumed by materialization. -/
theorem writer_runs {w : ℕ} (f : Frame) (k : Kind) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h : f.Loaded (readings s)) (fit : f.Fits k w)
    (header : f.countAt k (readings m)) :
    ∃ es t mt, Runs pub mac (writer k) s m es t mt ∧ traceCost es ≤ f.cost k ∧
      readings mt=f.image k (readings m) ∧
      (t 22).val=f.external+f.nrefs k ∧ (t 30).val=f.descriptors+5*f.nrows k ∧
      (t 31).val=f.refs+f.nrefs k ∧ (t 32).val=f.prior+f.nrows k := by
  obtain ⟨safe,st⟩ := start_ok f k w fit (readings pub) (readings m) (readings s) h header
  obtain ⟨a,t₁,r₁,c₁,e₁⟩ := (start k).runReadOnly pub mac m s safe
  rw [← e₁] at st
  obtain ⟨⟨i₁,n₁,d₁,u₁⟩,x₁,y₁⟩ := st
  have l₁ := loaded_congr f _ _ h (fun j hj hn ho => congrArg Fin.val (r₁.keepsReg (by
    have keep : ∀ mode : Kind, ∀ q : Reg, q.val<40 → q≠13 → q≠14 → (start mode).keeps q=true := by intro mode; cases mode <;> decide
    exact keep k j hj hn ho)))
  obtain ⟨b,t₂,m₂,r₂,c₂,e₂,low₂⟩ := array_runs pub mac t₁ m (refExpr k) (f.refValue k)
    f.refs (f.nrefs k) (by cases k <;> decide) i₁ n₁ d₁ u₁ fit.refsEnd (fun i hi z lo idx unit =>
      refExpr_correct f k fit _ z i hi (loaded_congr f _ _ l₁ fun j hj _ _ => lo j hj) idx unit)
  have l₂ := loaded_congr f _ _ l₁ (fun j hj _ _ => congrArg Fin.val (low₂ j hj))
  have x₂ := (congrArg Fin.val (low₂ 13 (by decide))).trans x₁
  have y₂ := (congrArg Fin.val (low₂ 14 (by decide))).trans y₁
  have hsmall := fit.small
  have hw : w≠0 := by rintro rfl; simp at hsmall
  have dr := fit.descEnd
  have safe₃ : next.safeReadOnly w (readings pub) (readings m₂) (readings t₂) := by
    simp [next,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,readings,hw,y₂]
    omega
  obtain ⟨c,t₃,r₃,c₃,e₃⟩ := next.runReadOnly pub mac m₂ t₂ safe₃
  have d₂ := l₂.descriptors
  have st₃ : ready (readings t₃) f.descriptors (5*f.nrows k) := by
    rw [e₃]
    simp [next,ready,Code.block,Code.evalNat,Function.update,addressOp,d₂,y₂,readings] at *
  have l₃ := loaded_congr f _ _ l₂ (fun j hj _ _ => congrArg Fin.val (r₃.keepsReg (by
    have keep : ∀ q : Reg, q.val<40 → next.keeps q=true := by decide
    exact keep j hj)))
  obtain ⟨i₃,n₃,d₃,u₃⟩ := st₃
  obtain ⟨e,t₄,m₄,r₄,c₄,e₄,low₄⟩ := array_runs pub mac t₃ m₂ (fieldExpr k) (f.field k)
    f.descriptors (5*f.nrows k) (by cases k <;> decide) i₃ n₃ d₃ u₃ fit.descEnd (fun i hi z lo idx unit =>
      fieldExpr_correct f k fit _ z i hi (loaded_congr f _ _ l₃ fun j hj _ _ => lo j hj) idx unit)
  have l₄ := loaded_congr f _ _ l₃ (fun j hj _ _ => congrArg Fin.val (low₄ j hj))
  have x₄ : (t₄ 13).val=f.nrefs k := (congrArg Fin.val ((low₄ 13 (by decide)).trans
    (r₃.keepsReg (by decide)))).trans x₂
  have y₄ : (t₄ 14).val=f.nrows k := (congrArg Fin.val ((low₄ 14 (by decide)).trans
    (r₃.keepsReg (by decide)))).trans y₂
  obtain ⟨_,_,_,_,_,_,ext₄,desc₄,refs₄,prior₄⟩ := l₄
  change (t₄ 22).val=f.external at ext₄
  change (t₄ 30).val=f.descriptors at desc₄
  change (t₄ 31).val=f.refs at refs₄
  change (t₄ 32).val=f.prior at prior₄
  have safe₅ : finish.safeReadOnly w (readings pub) (readings m₄) (readings t₄) := by
    have ext := fit.externalEnd
    have ref := fit.refsEnd
    have count := fit.countEnd
    simp [finish,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,x₄,y₄,ext₄,desc₄,refs₄,prior₄]
    omega
  obtain ⟨g,t,r₅,c₅,e₅⟩ := finish.runReadOnly pub mac m₄ t₄ safe₅
  refine ⟨_,t,m₄,r₁.seq (r₂.seq (r₃.seq (r₄.seq r₅))),?_,?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+(traceCost c+(traceCost e+traceCost g))) ≤ _
    unfold Frame.cost
    omega
  · rw [e₄,e₂,Frame.image]
  · change readings t 22=_ ∧ readings t 30=_ ∧ readings t 31=_ ∧ readings t 32=_
    rw [e₅]
    simp [finish,Code.block,Code.evalNat,Function.update,addressOp,readings,x₄,y₄,ext₄,desc₄,refs₄,prior₄]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeConstants

/-! # The cube recipe and table-position literals used by the signed evaluator

The finite identity fixes the order of summands, vertices and input digits.
The two arrays below contain only relative addresses and integer position
numbers. Their contents can be synthesized by a finite sequence of ordinary
word instructions independently of the input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Tally
open DiagonalTallyPacketEmit

variable {n b h K s : ℕ}

/-- Number of words in the flattened selector, vertex and digit recipe table. -/
noncomputable def recipeCount (n b h K s : ℕ) : ℕ :=
  Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))*argumentWidth n b h K s

/-- The row-major address of a fixed recipe digit. -/
noncomputable def recipeIndex (u : Selector n K h) (v : Vertex (n+1))
    (i : Fin (argumentWidth n b h K s)) : Fin (recipeCount n b h K s) :=
  finProdFinEquiv (finProdFinEquiv (selectorOrder n K h u,vertexOrder (n+1) v),i)

/-- The numeric address agrees with the addressing of the native recipe emitter. -/
theorem recipeIndex_val (u : Selector n K h) (v : Vertex (n+1)) (i : Fin (argumentWidth n b h K s)) :
    (recipeIndex u v i).val =
      ((selectorOrder n K h u).val * Fintype.card (Vertex (n+1))+(vertexOrder _ v).val)*
        argumentWidth n b h K s+i.val := by
  change i.val+argumentWidth n b h K s*((vertexOrder _ v).val+
    Fintype.card (Vertex (n+1))*(selectorOrder n K h u).val) = _
  ring

/-- Decode the static row number and emit the relative reference used in this digit. -/
noncomputable def recipeWord (n b h K s : ℕ) (i : Fin (recipeCount n b h K s)) : ℕ :=
  let (uv,j) := (finProdFinEquiv : _ × Fin (argumentWidth n b h K s) ≃ _).symm i
  let (a,c) := (finProdFinEquiv : Fin (Fintype.card (Selector n K h)) × Fin (Fintype.card (Vertex (n+1))) ≃ _).symm uv
  let u := (selectorOrder n K h).symm a
  let v := (vertexOrder (n+1)).symm c
  ((recipe u v b s)[j.val]'(by rw [recipe_length]; exact j.isLt)).code

/-- The full fixed address recipes, in the exact packed order of the ISA. -/
noncomputable def recipes (n b h K s : ℕ) : List ℕ := List.ofFn (recipeWord n b h K s)

/-- Each fixed native lookup retrieves the specified relative address code. -/
theorem recipeWord_at (u : Selector n K h) (v : Vertex (n+1))
    (i : Fin (argumentWidth n b h K s)) :
    recipeWord n b h K s (recipeIndex u v i) =
      ((recipe u v b s)[i.val]'(by rw [recipe_length]; exact i.isLt)).code := by
  simp [recipeWord,recipeIndex]

/-- Integer table-position number at every possible encoded Boolean input. -/
noncomputable def ids (id : TableEntry n b h K s → ℕ) : List ℕ :=
  List.ofFn fun k : Fin (2^argumentWidth n b h K s) ↦
    idTable (selectorOrder n K h) (vertexOrder (n+1)) id k.val

/-- The fixed code installs the literal zero and one and both complete finite
cube tables into the arrays addressed by the true primary frame. -/
noncomputable def install (id : TableEntry n b h K s → ℕ) : Code := .block [
  Constants.atField 81 [0],Constants.atField 82 [1],
  Constants.atField 79 (recipes n b h K s),Constants.atField 47 (ids id)]

/-- Memory following the four finite tables, without any preloaded value assumptions. -/
noncomputable def image (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) : ℕ → ℕ :=
  Constants.image idBase (ids id) (Constants.image f.recipes (recipes n b h K s)
    (Constants.image f.oneAddr [1] (Constants.image f.zeroAddr [0] old)))

/-- Consecutive disjoint placement after all primary frame words. -/
structure Fits (f : Frame) (w base idBase : ℕ) (id : TableEntry n b h K s → ℕ) : Prop where
  /-- The immutable frame precedes both literal words. -/
  frame : base+112 ≤ f.zeroAddr
  /-- Separate Boolean constants. -/
  zero : f.zeroAddr < f.oneAddr
  /-- Recipes begin after the literal one. -/
  one : f.oneAddr < f.recipes
  /-- Table numbers begin after the fixed recipes. -/
  recipesRoom : f.recipes+(recipes n b h K s).length ≤ idBase
  /-- Last cursor fits. -/
  idsRoom : idBase+(ids id).length < 2^w
  /-- Each fixed recipe code is representable at this word width. -/
  recipeWords : ∀ x ∈ recipes n b h K s, x < 2^w
  /-- Each fixed scalar position number is representable. -/
  idWords : ∀ x ∈ ids id, x < 2^w

/-- The four fixed data arrays satisfy exactly the requirements of the native
lookup on a cube vertex. -/
theorem image_values (f : Frame) {w base idBase : ℕ} (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) (fit : Fits f w base idBase id)
    (width : f.width=argumentWidth n b h K s) (verts : f.vertices=Fintype.card (Vertex (n+1))) :
    f.recipeAt (image f idBase id old) n b h K s ∧
    (∀ j<2^argumentWidth n b h K s, image f idBase id old (idBase+j) =
      idTable (selectorOrder n K h) (vertexOrder (n+1)) id j) ∧
    image f idBase id old f.zeroAddr=0 ∧ image f idBase id old f.oneAddr=1 := by
  let m₀ := Constants.image f.zeroAddr [0] old
  let m₁ := Constants.image f.oneAddr [1] m₀
  let mr := Constants.image f.recipes (recipes n b h K s) m₁
  have before (a : ℕ) (ha : a < f.recipes) : image f idBase id old a = m₁ a := by
    have hr := fit.recipesRoom
    exact (Constants.image_outside _ _ mr _ (Or.inl (by omega))).trans
      (Constants.image_outside _ _ m₁ _ (Or.inl ha))
  refine ⟨⟨width,verts,?_⟩,?_,?_,?_⟩
  · intro u v j hj
    let k := recipeIndex u v (b := b) (s := s) ⟨j,(recipe_length u v b s) ▸ hj⟩
    have hi : k.val < (recipes n b h K s).length := by simpa only [recipes,List.length_ofFn] using k.isLt
    have eq := Constants.image_at f.recipes (recipes n b h K s) m₁ ⟨k.val,hi⟩
    change mr (f.recipes+k.val) = _ at eq
    have keep := Constants.image_outside idBase (ids id) mr (f.recipes+k.val)
      (Or.inl (by have := fit.recipesRoom; omega))
    rw [verts,width,Nat.add_assoc f.recipes _ j,← recipeIndex_val u v (b := b) (s := s) ⟨j,(recipe_length u v b s) ▸ hj⟩]
    exact keep.trans (eq.trans (by simpa only [recipes,List.getElem_ofFn] using recipeWord_at u v ⟨j,_⟩))
  · intro j hj
    have hi : j < (ids id).length := by simpa only [ids,List.length_ofFn] using hj
    exact (Constants.image_at idBase (ids id) mr ⟨j,hi⟩).trans (by simp only [ids,List.getElem_ofFn])
  · rw [before _ (fit.zero.trans fit.one),show m₁ f.zeroAddr=m₀ f.zeroAddr from
      Constants.image_outside _ _ _ _ (.inl fit.zero)]
    exact Function.update_self ..
  · rw [before _ fit.one]
    exact Function.update_self ..

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketResult

/-! # Producing the actual cube gadget IDs from the physical packet assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA Cube Cube.Tally DiagonalTallyPacket

variable {w n b h K s D : ℕ}

/-- The two linked finite programs first generate local physical references and then
read each vertex's selected gadget ID. -/
def producePacketIDs : Code := .seq emitReferences packetLookup

private theorem supplied_ofFn {N : ℕ} (m : Memory w) (table limit p : ℕ) (r : Fin N → Request)
    (hf : ∀ i, p+2*i.val+2 ≤ limit ∧ (r i).start+(r i).digits.length ≤ limit ∧
      (∀ d ∈ (r i).digits, d.1<limit) ∧ table+(r i).index<limit ∧ (r i).resident m (p+2*i.val)) :
    supplied m table limit p (List.ofFn r) := by
  induction N generalizing p with
  | zero => simp [supplied]
  | succ N ih =>
    rw [List.ofFn_succ]
    have h0 := hf 0
    simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero] at h0
    refine ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,h0.2.2.2.2,ih (p+2) (fun i => r i.succ) ?_⟩
    intro i
    have hh := hf i.succ
    simpa only [Fin.val_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

private theorem selectedWords_after (m : Memory w) (dst a : ℕ) (xs : List (Word w))
    (ha : dst+xs.length ≤ a) : selectedWords m dst xs a=m a := by
  induction xs generalizing m dst with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at ha
    rw [selectedWords,ih _ _ (by omega),Function.update_of_ne (by omega)]

private theorem written_after (base : ℕ) (val orig : ℕ → ℕ) (len a : ℕ) (h : base+len ≤ a) :
    written base val orig len a=orig a := by
  rw [written,ite_eq_right (by omega)]

/-- End-to-end register-level execution with the full writable address interval bounded on the current team's triples. Each output ID
is the lookup on the actual selector, vertex, attached ends and incident supply words.
The constant finite tables are common to all packets. -/
theorem producePacketIDs_runs_separated (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (m : Memory w) (f : Frame) (visits : Fin f.count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (table dst D : ℕ)
    (hr : f.resident (readings pub) (readings m)) (fit : f.Fits (readings m) w (pub 0).val)
    (hRecipe : f.recipeAt (readings m) n b h K s)
    (hTriples : ∀ i, (visits i).tripleAt (readings m) (f.triples+3*i.val))
    (hBanks : ∀ i, VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (below : ∀ i, ∀ r ∈ recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base f.zeroAddr f.oneAddr<f.descriptors)
    (h47 : (m ((pub 0).val+47)).val=table) (h71 : (m ((pub 0).val+71)).val=dst)
    (hTable : ∀ k < 2^argumentWidth n b h K s,
      (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (tableFit : table+2^argumentWidth n b h K s ≤ f.descriptors)
    (separate : f.refs+f.count*f.width ≤ dst) (room : dst+f.count < 2^w) :
    ∃ es t m', Runs pub mac producePacketIDs bank m es t m' ∧
      traceCost es ≤ DiagonalTallyPacketEmit.setup.slots + DiagonalTallyPacket.setup.slots + 4 +
        f.count*(2*(descStep.slots+1)+11) + (f.count*f.width)*(refStep.slots+1+8) ∧
      (∀ i : Fin f.count, (m' (dst+i.val)).val = id ((visits i).entry D)) ∧
      (∀ a, a<f.descriptors ∨ dst+f.count ≤ a → m' a = m a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨a,t,mt,ra,ha,image,_⟩ := emitReferences_runs pub mac bank m f hr fit
  let rq (i : Fin f.count) := (visits i).request f (readings m) i.val
  let rs := List.ofFn rq
  have hlen : rs.length=f.count := List.length_ofFn
  have widths (i : Fin f.count) : (rq i).digits.length=f.width := by
    simp [rq,Visit.request,recipe_length,← hRecipe.1]
  have total : (rs.map fun r => r.digits.length).sum=f.count*f.width := by
    simp [rs,List.map_ofFn,Function.comp_def,widths,List.ofFn_const]
  have hd := fit.outputs
  have hFrame := fit.frameBefore
  have hpre (i : ℕ) (hi : i<f.descriptors) : mt i=m i := by
    apply Fin.ext
    change readings mt i = readings m i
    rw [image,f.image_before _ (by omega) _ hi]
  obtain ⟨hcount,_,_,_,hdesc,_,_,_,_⟩ := hr
  have frame : DiagonalTallyPacket.frameAt pub mt f.descriptors dst table rs.length := by
    rw [hlen]
    refine ⟨?_,?_,?_,?_⟩
    all_goals rwa [hpre _ (by omega)]
  have allRows := supplied_ofFn mt table dst f.descriptors rq (by
    intro i
    have hblock := Nat.mul_le_mul_right f.width i.isLt
    rw [Nat.succ_mul] at hblock
    have hidx := (visits i).request_index f m i.val (hBanks i) hz ho D
    have bound := lookupIndex_lt ((visits i).entry D)
    refine ⟨by have := i.isLt; omega,?_,?_,?_,?_⟩
    · rw [widths]; change f.refs+i.val*f.width+f.width ≤ dst; omega
    · intro d hm
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      exact (below i r hr).trans_le (by omega)
    · change table+((visits i).request f (readings m) i.val).index < dst
      rw [hidx]; omega
    · exact (visits i).resident_after_emit f m mt i.val i.isLt hRecipe (hTriples i) (hBanks i)
        hz ho (below i) hd image)
  obtain ⟨btrace,z,rb,hb,_⟩ := packetLookup_runs pub mac t mt rs f.descriptors dst table dst frame allRows
    le_rfl (by omega) (by rw [hlen]; omega) (by rwa [hlen])
  have run := ra.seq rb
  refine ⟨_,_,_,run,?_,?_,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary producePacketIDs = true by decide) run⟩
  · rw [show traceCost (a++btrace) = traceCost a+traceCost btrace from VPVNP.RAMBuckets.cost_append ..]
    rw [hlen,total] at hb
    nlinarith only [ha,hb]
  · intro i
    have hi : i.val < (rs.map fun r => mt (table+r.index)).length := by simp [hlen]
    rw [selectedWords_at _ _ _ _ hi,List.getElem_map]
    have he : rs[i.val] = rq i := List.getElem_ofFn ..
    rw [he]
    have hidx := (visits i).request_index f m i.val (hBanks i) hz ho D
    change (mt (table+((visits i).request f (readings m) i.val).index)).val=_
    rw [hidx,hpre _ (by have := lookupIndex_lt ((visits i).entry D); omega),
      hTable _ (lookupIndex_lt ((visits i).entry D)),← lookupDigits_index,idTable_lookup]
  · intro p hp
    rcases hp with before | after
    · rw [selectedWords_before _ _ _ _ (by omega),hpre p before]
    · rw [selectedWords_after _ _ _ _ (by simpa [hlen] using after)]
      apply Fin.ext
      change readings mt p=readings m p
      rw [image,Frame.image,written_after _ _ _ _ _ (by omega),written_after _ _ _ _ _ (by omega)]


/-- End-to-end register-level execution on the current team's triples. Each output ID
is the lookup on the actual selector, vertex, attached ends and incident supply words.
The constant finite tables are common to all packets. -/
theorem producePacketIDs_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (m : Memory w) (f : Frame) (visits : Fin f.count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (table dst D : ℕ)
    (hr : f.resident (readings pub) (readings m)) (fit : f.Fits (readings m) w (pub 0).val)
    (hRecipe : f.recipeAt (readings m) n b h K s)
    (hTriples : ∀ i, (visits i).tripleAt (readings m) (f.triples+3*i.val))
    (hBanks : ∀ i, VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (below : ∀ i, ∀ r ∈ recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base f.zeroAddr f.oneAddr<f.descriptors)
    (h47 : (m ((pub 0).val+47)).val=table) (h71 : (m ((pub 0).val+71)).val=dst)
    (hTable : ∀ k < 2^argumentWidth n b h K s,
      (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (tableFit : table+2^argumentWidth n b h K s ≤ f.descriptors)
    (separate : f.refs+f.count*f.width ≤ dst) (room : dst+f.count < 2^w) :
    ∃ es t m', Runs pub mac producePacketIDs bank m es t m' ∧
      traceCost es ≤ DiagonalTallyPacketEmit.setup.slots + DiagonalTallyPacket.setup.slots + 4 +
        f.count*(2*(descStep.slots+1)+11) + (f.count*f.width)*(refStep.slots+1+8) ∧
      (∀ i : Fin f.count, (m' (dst+i.val)).val = id ((visits i).entry D)) ∧
      (∀ a < f.descriptors, m' a = m a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨es,t,m',run,cost,vals,keep,trace⟩ := producePacketIDs_runs_separated pub mac bank m f visits
    id table dst D hr fit hRecipe hTriples hBanks hz ho below h47 h71 hTable tableFit separate room
  exact ⟨es,t,m',run,cost,vals,fun a ha => keep a (.inl ha),trace⟩

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedScatterRealization

/-! # Recovering demand and supply words from a native scatter realization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ}

/-- The body contains only private bits, crossing bits and unused reservations. -/
theorem body_selector_nil (u : Selector n K h) (i : Fin (n+1)) (owner : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i owner x z).filterMap Position.selectorBit = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
  cases (bodyOrder n b h s).symm k with
  | inl e => simp only [ownedPosition]; split_ifs <;> rfl
  | inr e => simp only [ownedPosition]; split_ifs <;> rfl

/-- The packet consumes its fixed selector prefix and exactly the declared crossing payload.
The destination reaches the end of its full reservation. -/
theorem ownedPacket_advance (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (c : Cursor)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    advance (bodyPositions u i owner x z) (advance (selectorPositions u) c) =
      ⟨c.selector + selectorWidth n K h,c.crossing + ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i),
        c.dest + bankWidth n b h K s⟩ := by
  rw [selectors_advance,advance_counts,body_selector_nil,body_cross_length]
  simp [bodyPositions,bankWidth,supplyBase,bodyWidth,Nat.add_assoc]

/-- Erase the value of a locally chosen bit, retaining precisely the routed source requirements. -/
def Position.routed : Position → Position
  | .localBit _ => .unused
  | p => p

private theorem ready_routed {src : Set ℕ} {p q : Position} {c : Cursor} {m : Memory w}
    (eqn : p.routed = q.routed) : p.ready src c m ↔ q.ready src c m := by
  cases p <;> cases q <;> simp_all [Position.routed,Position.ready]

private theorem next_routed {p q : Position} {c : Cursor}
    (eqn : p.routed = q.routed) : c.next p = c.next q := by
  cases p <;> cases q <;> simp_all [Position.routed,Cursor.next]

/-- Altering the private choices does not change any routed input or destination address check. -/
theorem Prepared.of_routed {src : Set ℕ} {ps qs : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src ps c m) (eqn : ps.map Position.routed = qs.map Position.routed) : Prepared src qs c m := by
  induction ps generalizing qs c with
  | nil =>
    obtain rfl : qs = [] := by simpa using eqn.symm
    trivial
  | cons p ps ih =>
    cases qs with
    | nil => simp at eqn
    | cons q qs =>
      obtain ⟨head,tail⟩ := List.cons.inj eqn
      exact ⟨(ready_routed head).mp hp.1,next_routed (c := c) head ▸ ih hp.2 tail⟩

/-- Recover a private bit when present, using the prior field value at routed or unused slots. -/
def Digit.merge (prior : Bool) : Digit → Bool
  | .privateBit bit => bit
  | _ => prior

private theorem localDigit {d : Digit} (prior : Bool) (hm : d.mode = .privateBit) :
    Position.digit (.localBit (d.merge prior)) = d := by
  cases d <;> simp_all [Digit.mode,Digit.merge,Position.digit]

private theorem merge_keep {d : Digit} (prior : Bool) (hm : d.mode ≠ .privateBit) :
    d.merge prior = prior := by cases d <;> simp_all [Digit.mode,Digit.merge]

private theorem same_digit {p : Position} {d : Digit} (hm : d.mode = p.digit.mode) (hn : d.mode ≠ .privateBit) :
    p.digit = d := by cases p <;> cases d <;> simp_all [Digit.mode,Position.digit]

/-- Every realizable digit list specifies actual demand and supply functions, extending prior
values on all non-owned demands, crossing supplies and non-owned internal supplies. -/
theorem bodyDigits_recover (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (ds : List Digit)
    (modes : ds.map Digit.mode = bodyModes b s u i owner)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ∃ x' z', (bodyPositions u i owner x' z').map Position.digit = ds ∧
      (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner → x' e j = x e j) ∧
      (∀ e j, e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner → z' e j = z e j) ∧
      (bodyPositions u i owner x z).map Position.routed = (bodyPositions u i owner x' z').map Position.routed := by
  have known := bodyModes_eq u i owner x z
  have md := modes.trans known.symm
  have len : ds.length = bodyWidth n b h s := by simpa [bodyPositions] using congrArg List.length md
  let field (q : BodySlot n b h s) := ds[(bodyOrder n b h s q).val]'(by rw [len]; exact (bodyOrder n b h s q).isLt)
  have mode (q : BodySlot n b h s) : (field q).mode = (ownedPosition u i owner x z q).digit.mode := by
    have hit := List.ext_getElem_iff.mp md
    let k := bodyOrder n b h s q
    have h1 : k.val < (ds.map Digit.mode).length := by simpa only [List.length_map,len] using k.isLt
    have h2 : k.val < ((bodyPositions u i owner x z).map (fun p => p.digit.mode)).length := by
      simpa only [bodyPositions,List.length_map,List.length_ofFn] using k.isLt
    simpa [field,k,bodyPositions] using hit.2 k.val h1 h2
  let x' (e : Ends n) (j : Fin (h*b)) := (field (.inl (e,j))).merge (x e j)
  let pos (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) : Fin (h*s) :=
    ⟨j.val,j.isLt.trans_le (supplyWidth_le u e s)⟩
  let z' (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) := (field (.inr (e,pos e j))).merge (z e j)
  have xd (e : Ends n) (j : Fin (h*b)) (hn : finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner) :
      x' e j = x e j := by
    apply merge_keep
    rw [mode]
    simp [ownedPosition,hn,Position.digit,Digit.mode]
  have zd (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e))
      (hn : e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner) : z' e j = z e j := by
    apply merge_keep
    rw [mode]
    rcases hn with h | h
    · simp [ownedPosition,pos,j.isLt,h,Position.digit,Digit.mode]
    · by_cases eqn : e.2 = i <;> simp [ownedPosition,pos,j.isLt,eqn,h,Position.digit,Digit.mode]
  have digit (q : BodySlot n b h s) : (ownedPosition u i owner x' z' q).digit = field q := by
    have hm := mode q
    cases q with
    | inl a =>
      rcases a with ⟨e,j⟩
      by_cases side : finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) = owner
      · simp only [ownedPosition,side,ite_true,Position.digit,Digit.mode] at hm
        simpa only [ownedPosition,side,ite_true,x'] using localDigit (x e j) hm
      · simp only [ownedPosition,side,ite_false] at hm ⊢
        exact same_digit hm (by rw [hm]; decide)
    | inr a =>
      rcases a with ⟨e,j⟩
      by_cases hj : j.val < payload (onEdge s) u.2 e
      · simp only [ownedPosition,hj,dite_true] at hm ⊢
        by_cases hi : e.2 = i
        · simp only [hi,ite_true,zd e ⟨j.val,hj⟩ (Or.inl hi)] at hm ⊢
          exact same_digit hm (by rw [hm]; simp [Position.digit,Digit.mode])
        · simp only [hi,ite_false] at hm ⊢
          by_cases side : finTwoEquiv (e.1 i) = owner
          · simp only [side,ite_true,Position.digit,Digit.mode] at hm
            simpa only [side,ite_true,z',pos] using localDigit (z e ⟨j.val,hj⟩) hm
          · simp only [side,ite_false] at hm ⊢
            exact same_digit hm (by rw [hm]; decide)
      · simp only [ownedPosition,hj,dite_false] at hm ⊢
        exact same_digit hm (by rw [hm]; decide)
  refine ⟨x',z',?_,xd,zd,?_⟩
  · apply List.ext_getElem (by simp [bodyPositions,len])
    intro j hj _
    let k : Fin (bodyWidth n b h s) := ⟨j,by simpa [bodyPositions] using hj⟩
    simpa only [field,Equiv.apply_symm_apply,bodyPositions,List.getElem_map,List.getElem_ofFn] using
      digit ((bodyOrder n b h s).symm k)
  · simp only [bodyPositions,List.map_ofFn,Function.comp_def]
    congr 1
    funext k
    cases (bodyOrder n b h s).symm k with
    | inl q => simp only [ownedPosition]; split_ifs <;> rfl
    | inr q =>
      rcases q with ⟨e,j⟩
      by_cases hj : j.val < payload (onEdge s) u.2 e
      · by_cases hi : e.2 = i
        · simp [ownedPosition,hj,hi,zd e ⟨j.val,hj⟩ (.inl hi)]
        · simp only [ownedPosition,hj,dite_true,hi,ite_false]; split_ifs <;> rfl
      · simp [ownedPosition,hj]


variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- All returning packet traces from the same entry bank with the same local choices are identical. -/
theorem ownedPacket_unique {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r a : Bank w}
    {m ma : Memory w} {pre} (preRun : Runs pub mac (ownedPrefix n K h) r m pre a ma)
    (one : a 59 = 1) (key : a 43 = word w (selectorOrder n K h u).val)
    (place : a 44 = word w (2^i.val)) (side : a 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es fs t t' mt mt'}
    (run : Runs pub mac (ownedPacket n b h K s) r m es t mt)
    (run' : Runs pub mac (ownedPacket n b h K s) r m fs t' mt')
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨d₁,m₁,rfl,rfl,rfl⟩ := (ownedPacket_iff preRun one key place side fit).mp run
  obtain ⟨d₂,m₂,rfl,rfl,rfl⟩ := (ownedPacket_iff preRun one key place side fit).mp run'
  have h₁ := (result_trace d₁ (Function.update a (58 : Reg) 0) ma).1.2.1
  have h₂ := (result_trace d₂ (Function.update a (58 : Reg) 0) ma).1.2.1
  simp only [List.flatMap_append,List.append_cancel_left_eq,h₁,h₂] at eqn
  obtain rfl := choices_injective (m₁.trans m₂.symm) eqn
  exact ⟨rfl,rfl,rfl⟩

/-- Invert an arbitrary returning native packet into concrete physical demands and supplies.
The exact trace, memory, cursors, cost, positive signs and non-owned values are all retained. -/
theorem ownedPacket_recover (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (input : Prepared src (selectorPositions u ++ bodyPositions u i (ownerBit i p.1.2 high) x z) c m)
    {es t mt} (run : Runs pub mac (ownedPacket n b h K s) r m es t mt) :
    ∃ x' z', let owner := ownerBit i p.1.2 high
             let ps := bodyPositions u i owner x' z'
             let mid := advance (selectorPositions u) c
             (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner → x' e j = x e j) ∧
             (∀ e j, e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner → z' e j = z e j) ∧
             TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
             traceCost es ≤ ownedPacketCost n b h K s ∧ mt = image ps mid.dest (image (selectorPositions u) c.dest m) ∧
             (advance ps mid).loaded t ∧ ∀ j : Reg, j.val < 36 → t j = r j := by
  let owner := ownerBit i p.1.2 high
  obtain ⟨preIn,bodyIn⟩ := input.split
  obtain ⟨a,pre,preRun,preOK,_,loaded,key,place,side,_⟩ :=
    ownedPrefix_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room preIn
  obtain ⟨ds,modes,real,_,_⟩ := (ownedPacket_iff preRun loaded.2.2.2 key place side fit).mp run
  obtain ⟨x',z',digits,hx,hz,routed⟩ := bodyDigits_recover u i owner ds modes x z
  have bits : es.flatMap TeamRAM.Event.choices = ds.flatMap Digit.choices := by
    rw [real]
    simp only [List.flatMap_append,preOK.2.1,List.nil_append,(result_trace ds _ _).1.2.1]
    simp [tick]
  obtain ⟨t',fs,path,tr,cost,final,keep⟩ :=
    ownedPacket_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room preIn x' z'
      (bodyIn.of_routed routed)
  have eqn := ownedPacket_unique preRun loaded.2.2.2 key place side fit run path
    (bits.trans ((congrArg (List.flatMap Digit.choices) digits).symm.trans tr.2.1.symm))
  exact ⟨x',z',hx,hz,eqn.1 ▸ tr,eqn.1 ▸ cost,eqn.2.2,eqn.2.1 ▸ final,eqn.2.1 ▸ keep⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedStageFrame

/-! # Transfer of the outer pair-loop state across an addressed scatter stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Owned

/-- Fixed control registers retained by every complete side of a pair, including
the two outer-loop registers and the growing vertex directory cursor. -/
abbrev Control (j : Reg) : Prop := j ∈ ([0,1,3,4,7,14,15,22,23] : List Reg)

/-- Word equality of all outer control registers. -/
def Keeps {w : ℕ} (u v : Bank w) : Prop := ∀ j, Control j → v j = u j

/-- Inputs whose actual addresses must remain resident between row stages. -/
structure Protected (l : OwnedRowSetup.Layout) (n frame : ℕ) (src : Set ℕ) : Prop where
  /-- Only the five primary scalar words actually loaded by the adapter. -/
  fields : ∀ j ∈ [59,60,61,62,63], frame+j ∈ src
  /-- The block count and packet-bank pointer of the secondary header. -/
  secondary : l.header+7 ∈ src ∧ l.header+8 ∈ src
  /-- Power entries for all possible chosen axes. -/
  powers : ∀ j ≤ n, l.power+j ∈ src

/-- The frame addresses remain loaded after any scatter retaining the protected words. -/
theorem Protected.loaded {w n : ℕ} {l : OwnedRowSetup.Layout} {pub : Arg → Word w} {src : Set ℕ}
    (protect : Protected l n (pub 0).val src) {m mu : Memory w}
    (h : l.Loaded n (readings pub) (readings m)) (keep : ∀ j ∈ src, mu j = m j) :
    l.Loaded n (readings pub) (readings mu) := by
  have field (j : ℕ) (hj : j ∈ [59,60,61,62,63]) :
      frameField (readings pub) (readings mu) j = frameField (readings pub) (readings m) j :=
    congrArg Fin.val (keep _ (protect.fields j hj))
  exact ⟨(field 59 (by decide)).trans h.d,(field 60 (by decide)).trans h.axes,
    (field 61 (by decide)).trans h.bc,(field 62 (by decide)).trans h.power,
    (field 63 (by decide)).trans h.header,(congrArg Fin.val (keep _ protect.secondary.1)).trans h.blocks,
    (congrArg Fin.val (keep _ protect.secondary.2)).trans h.bank,fun j hj =>
      (congrArg Fin.val (keep _ (protect.powers j hj))).trans (h.powers j hj)⟩

/-- Symbol and grouping inputs left by the outer pair scan. -/
structure Entry {w n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (r : Bank w) : Prop where
  /-- Zero word. -/
  zero : readings r 0 = 0
  /-- Unit word. -/
  one : readings r 1 = 1
  /-- Selected grouping coordinate. -/
  axis : readings r 4 = i.val
  /-- First symbol in this pass. -/
  left : readings r 14 = a.val
  /-- Second symbol in this pass. -/
  right : readings r 15 = b.val

/-- Restore the entry state from the actual persistent control words. -/
theorem Entry.keep {w n d : ℕ} {i : Fin (n+1)} {a b : Fin d} {r t : Bank w}
    (h : Entry i a b r) (keep : Keeps r t) : Entry i a b t :=
  ⟨(congrArg Fin.val (keep 0 (by decide))).trans h.zero,(congrArg Fin.val (keep 1 (by decide))).trans h.one,
    (congrArg Fin.val (keep 4 (by decide))).trans h.axis,(congrArg Fin.val (keep 14 (by decide))).trans h.left,
    (congrArg Fin.val (keep 15 (by decide))).trans h.right⟩

/-- Preserve the external control words through both a setup and a full native scatter loop. -/
theorem keeps_setup_loop {w : ℕ} {r u t : Bank w}
    (first : ∀ j, OwnedRowSetup.Held j → readings u j = readings r j)
    (second : ∀ j : Reg, j.val < 24 → j ≠ 18 → t j = u j) : Keeps r t := by
  intro j hj
  have props := (by decide : ∀ j : Reg, Control j → j.val < 24 ∧ j ≠ 18 ∧ OwnedRowSetup.Held j) j hj
  exact (second j props.1 props.2.1).trans (Fin.ext (first j props.2.2))

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISADeclaredRowTally

/-! # Native recomputation of the actual physical declaration row

A strict symbol pair runs its own packet loop and both disjoint singleton
orientations. A diagonal pair needs only its one singleton loop. Starting
with zero row words gives precisely the row of the physical declaration
tested by the two groups, with no reliance on a supplied subtotal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.DeclaredRow

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM

variable {n d blocks K h : ℕ}

/-- The sum of selected packet contributions in one strict row. -/
def packetCount (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (sym : Symbols d) (j : Fin (n+1)) : ℕ :=
  ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
    crossCount B s select (.inl (packetRowEquiv i sym t).val) j

/-- The three local loops partition the strict row, including all singleton offsets. -/
theorem strict_partition (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    packetCount B s select i sym j +
      SingleTally.countAt B s select i sym.val.1 sym.val.2 j +
      SingleTally.countAt B s select i sym.val.2 sym.val.1 j =
    subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  have hsum := RowAccum.strictRow_subtotal B s select i j sym
  rw [Fintype.sum_sum_type, ← Nat.add_assoc] at hsum
  exact hsum

/-- Strict-row code executes the packet tally and both ordered singleton passes. -/
def strict (n : ℕ) : Code :=
  .seq (Owned.rowLoop (Owned.packetCandidate n) PacketTally.callback)
    (.seq (SingleTally.oriented n) (.seq SingleTally.swap (SingleTally.oriented n)))

/-- Exact trace allowance of the sparse strict-row traversal. -/
def strictCost (i : Fin (n+1)) (sym : Symbols d) (blocks B K h : ℕ) : ℕ :=
  ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then
    PacketTally.cost n K h else 1))+1) +
    ((4+SingleTally.rowCost i sym.val.1 sym.val.2 (blocks*(h*B))) +
    (3+(4+SingleTally.rowCost i sym.val.2 sym.val.1 (blocks*(h*B)))))

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- A real selector tuple stored at its packet bank addresses yields its
full physical subtotal. No memory outside the local row and decoder scratch
is modified. The starting subtotal may be nonzero. -/
theorem strict_run (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (B s base scratch bank stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (ready : Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (cfg : SingleTally.Config i sym.val.1 sym.val.2 base (blocks*(h*B)) (.ofWords r m))
    (header : PacketTally.Header (readings m) (readings r 8) n K h base scratch s)
    (room : PacketTally.Rooms w n d blocks K h base scratch (readings r 8) bank stride)
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (packetFit : ∀ j : Fin (n+1), readings m (base+j.val)+packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val))
    (fit : ∀ j : Fin (n+1), readings m (base+j.val) +
      subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j < 2^w) :
    BoundedRun pub mac (strict n) r m (strictCost i sym blocks B K h) fun z =>
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val) +
        subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j) ∧
      ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x := by
  let PC := packetCount B s select i sym
  let S := SingleTally.countAt B s select i sym.val.1 sym.val.2
  let T := SingleTally.countAt B s select i sym.val.2 sym.val.1
  have total (j : Fin (n+1)) : PC j + S j + T j =
      subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j :=
    strict_partition B s select i j sym
  apply (PacketTally.physical_row_run pub mac r m i sym B s base scratch bank stride select
    ready header room packetFit stored).seq
  intro u mu hp
  have pu (j : Fin (n+1)) : readings mu (base+j.val) = readings m (base+j.val) + PC j := hp.1 j
  have conf := cfg.transfer fun q hq h18 _ => hp.2.2.1 q hq h18
  have headroom (j : Fin (n+1)) : readings mu (base+j.val) + S j < 2^w := by
    have hh := fit j
    rw [← total j] at hh
    rw [pu]
    omega
  apply (SingleTally.oriented_run pub mac i sym.val.1 sym.val.2 base B s select u mu conf ctr labelFit
    dim room.rowWords headroom).seq
  intro v mv hv
  have vv (j : Fin (n+1)) : readings mv (base+j.val) = readings m (base+j.val) + PC j + S j :=
    (hv.2.1 j).trans (congrArg (·+S j) (pu j))
  apply (SingleTally.swap_run pub mac i sym.val.1 sym.val.2 base (blocks*(h*B)) v mv hv.1).seq
  intro y my hy
  have yv : readings my = readings mv := hy.2
  have lastroom (j : Fin (n+1)) : readings my (base+j.val) + T j < 2^w := by
    rw [yv,vv]
    have hh := fit j
    rw [← total j] at hh
    omega
  apply (SingleTally.oriented_run pub mac i sym.val.2 sym.val.1 base B s select y my hy.1 ctr labelFit
    dim room.rowWords lastroom).mono le_rfl
  intro z hz
  constructor
  · intro j
    rw [hz.2.1 j,yv,vv,← total j]
    simp only [T, Nat.add_assoc]
  · intro x hx
    rw [hz.2.2 x hx.1,yv]
    exact (hv.2.2 x hx.1).trans (hp.2.1 x hx)

/-- A diagonal row is exactly the physical ordered singleton pass. -/
theorem diagonal_run (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a : Fin d)
    (B s base : ℕ) (select : Packet n d blocks → Selector n K h)
    (cfg : SingleTally.Config i a a base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w)
    (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), readings m (base+j.val) +
      subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j < 2^w) :
    BoundedRun pub mac (SingleTally.oriented n) r m (4+SingleTally.rowCost i a a (blocks*(h*B))) fun z =>
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val) +
        subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x := by
  have he (j : Fin (n+1)) : SingleTally.countAt B s select i a a j =
      subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j :=
    RowAccum.diagonalRow_subtotal B s select i j a
  exact (SingleTally.oriented_run pub mac i a a base B s select r m cfg ctr labelFit dim room
    (fun j => (he j).symm ▸ fit j)).mono le_rfl fun _ hz =>
      ⟨fun j => (hz.2.1 j).trans (congrArg (readings m (base+j.val)+·) (he j)), hz.2.2⟩

end RoutingISA.DeclaredRow

end BorderVNP
end Computability
end OAI

end
