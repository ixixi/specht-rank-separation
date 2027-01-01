module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0296
public import OAI.Computability.BorderVNP.PlaneProof.S0231
public import OAI.Computability.BorderVNP.PlaneProof.S0286
public import OAI.Computability.BorderVNP.PlaneProof.S0087
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0264
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0297
public import OAI.Computability.BorderVNP.PlaneProof.S0223
public import OAI.Computability.BorderVNP.PlaneProof.S0224

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorAccepted

/-! # Field output after all checks of a successful real processor row

The exact signed row model already runs the final frame and physical sort tests.
Its deterministic suffix is recovered after the supplied weighted replay reaches
a retired block, and all of those remaining rows preserve the field accumulator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open FieldStack (AllNext allNext_rename)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0065 (step_unique)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0296 (allNext_map)

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {F : Type*} [Field F] [Fintype F]

/-- After its live loop, a processor can only verify its frame and sorting fields. -/
def retired {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.finish ..) | .block (.done _) | .block .invalid | .close .. | .sort .. | .reject => True
  | _ => False

private theorem retired_closed (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (q : Processor.Label P Q m g) (h : retired q) : AllNext retired (Processor.code P lib q) := by
  cases q with
  | block q =>
    cases q with
    | finish sg q =>
      simp only [Processor.code,allNext_map]
      cases q <;> simp only [Endpoint.code] <;> first
        | exact allNext_rename _ _ _ _ (fun _ => trivial)
        | (rename_i ok; cases ok <;> trivial)
    | _ => first | exact h.elim | trivial
  | close _ _ => apply allNext_rename; intro z; cases z <;> trivial
  | sort _ _ => exact allNext_rename _ _ _ _ (fun _ => trivial)
  | reject => trivial
  | _ => exact h.elim

private theorem completion {K S : Type} [DecidableEq K] {C : StackCode K S}
    {k t q s mid b endQ out ok} (h : StackRuns C k q s mid b) (full : StackRuns C t q s endQ out)
    (halt : C endQ = .halt ok) : ∃ u, k+u=t ∧ StackRuns C u mid b endQ out := by
  induction h generalizing t with
  | nil => exact ⟨_,by simp,full⟩
  | cons step _ ih =>
    cases full with
    | nil => cases step <;> simp_all
    | cons step' next =>
      obtain ⟨rfl,rfl⟩ := step_unique step step'
      obtain ⟨u,hu,run⟩ := ih next
      exact ⟨u,by omega,run⟩

/-- A passing signed row model and the actual weighted prefix to its retired block
give a complete accepting leaf of the full field validator. Its final scalar is
the accumulated field element times the original sorter sign. -/
theorem accepted_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (bits : List Bool) (sg : Option Bool) (pass : Prop)
    (clock : ℕ) (model : X.Model bits sg pass clock) (ok : pass) (hnz : sg.isSome = true)
    {k mid bank} (endAcc : F) (done : retired mid)
    (prefixRun : StackRuns (replay (code P lib weights)) k
      ((Processor.start,Fintype.equivFin F 1),bits) (StackCompiler.labeledInput Layout.input X.raw)
      ((mid,Fintype.equivFin F endAcc),[]) bank) :
    (bits, endAcc * (if sg.getD false then -1 else 1)) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) clock (Processor.start,Fintype.equivFin F 1)
      (StackCompiler.labeledInput Layout.input X.raw) := by
  obtain ⟨t,ht,q,out,b,full,halt,accept,check,_⟩ := model
  obtain rfl := accept.mpr ⟨ok,hnz⟩
  obtain ⟨z,rfl,_⟩ := (check sg).mpr ⟨ok,rfl⟩
  have pre := FieldStack.replay_project (Processor.code P lib) (factor lib weights) prefixRun
  have termRow : replay (Processor.code P lib) (.sort sg (some z),[]) = .halt true := by simp [replay,halt]
  obtain ⟨u,he,tail⟩ := completion pre full termRow
  have ending := FieldStack.neutral_forward (Processor.code P lib) (factor lib weights) retired endAcc
    (fun q h => by cases q with
                   | block q => cases q <;> first | rfl | exact h.elim
                   | _ => rfl) (retired_closed P lib) tail done
  apply (FieldReplay.mem_leaves_iff ..).mpr
  refine ⟨_,he ▸ ht,_,_,prefixRun.trans ending,?_,?_⟩
  · simp [code,FieldStack.productCode,halt,StackOp.rename]
  · cases hs : sg.getD false <;> simp [FieldStack.productOutput,factor,terminal,Processor.negative,hs]

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyOperandRead

/-! # Reading physically relocated cell report operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM VPVNP.TapeWord RoutingISA DiagonalTallyPacketEmit
open DiagonalTallyMaterialize DiagonalTallyGather
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0286 (refsAt_of_index)

/-- Every output field and physical bit reference of one completed writer block. -/
structure Frame.ArraysAt (f : Frame) (k : Kind) (m : ℕ → ℕ) : Prop where
  /-- The five consecutive fields for each native operand. -/
  descriptor : ∀ i < 5*f.nrows k, m (f.descriptors+i)=f.field k i
  /-- The absolute addresses read later by the gather operation. -/
  reference : ∀ i < f.nrefs k, m (f.refs+i)=f.refValue k i

/-- On disjoint reference and descriptor intervals the actual writer image supplies both. -/
theorem Frame.arraysAt_image (f : Frame) (k : Kind) (m : ℕ → ℕ)
    (apart : f.refs+f.nrefs k ≤ f.descriptors ∨ f.descriptors+5*f.nrows k ≤ f.refs) :
    f.ArraysAt k (f.image k m) := by
  constructor
  · exact fun _ hi => written_at _ _ _ hi
  · intro i hi
    unfold Frame.image
    have outside : ¬(f.descriptors ≤ f.refs+i ∧ f.refs+i-f.descriptors<5*f.nrows k) := by omega
    rw [written,ite_eq_right outside,written_at _ _ _ hi]

/-- Count bits are gathered most-significant first from their real external addresses. -/
def Frame.countDigits (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) : List (ℕ × Bool) :=
  (List.ofFn fun j => (f.external+g.val*f.width+j.val,bits j)).reverse

/-- Unlike private bit-bank indices, these count operands name absolute shared memory. -/
def Frame.countRow (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) : Operand :=
  ⟨f.parameters+g.val,f.zeroAddr,0,f.refs+g.val*f.width,f.countDigits g bits,f.zeroAddr,0⟩

/-- Address relocation preserves the reported value and its gadget coordinate. -/
theorem Frame.count_pair (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) :
    (f.countRow g bits).pair=(f.parameters+g.val,value (List.ofFn bits)) := by
  simp [countRow,countDigits,Operand.pair,List.map_ofFn,Function.comp_def,readDigits_reverse]

private theorem rows (f : Frame) (k : Kind) (m : ℕ → ℕ) (a : f.ArraysAt k m)
    {i j : ℕ} (hi : i<f.nrows k) (hj : j<5) :
    m (f.descriptors+5*i+j)=f.field k (5*i+j) := by
  rw [Nat.add_assoc,a.descriptor _ (by omega)]

/-- The actual allocated five-word count record dereferences the whole canonical count field,
including its little-endian bit order, with no dependence on private-bank offsets. -/
theorem Frame.count_resident {w : ℕ} (f : Frame) (m : Memory w) (a : f.ArraysAt .count (readings m))
    (zero : (m f.zeroAddr).val=0) (g : Fin f.gadgets) (bits : Fin f.width → Bool)
    (data : ∀ j : Fin f.width, (m (f.external+g.val*f.width+j.val)).val=(bits j).toNat) :
    (f.countRow g bits).resident m (f.descriptors+5*g.val) := by
  have hrow (j : ℕ) (hj : j<5) := rows f .count (readings m) a (i := g.val) g.isLt hj
  have r0 := hrow 0 (by decide)
  have r1 := hrow 1 (by decide)
  have r2 := hrow 2 (by decide)
  have r3 := hrow 3 (by decide)
  have r4 := hrow 4 (by decide)
  simp [field,Nat.mul_add_div (by decide : 0<5),readings] at r0 r1 r2 r3 r4
  have hlen : (f.countDigits g bits).length=f.width := by simp [countDigits]
  refine ⟨r0,r1,zero,r2,?_,r4,zero,?_⟩
  · simpa only [countRow,hlen] using r3
  · apply refsAt_of_index
    intro j hj
    change j<(f.countDigits g bits).length at hj
    rw [hlen] at hj
    let t : Fin f.width := ⟨f.width-1-j,by omega⟩
    have rd : (f.countDigits g bits)[j]'(by rwa [hlen])=(f.external+g.val*f.width+t.val,bits t) := by
      simp [countDigits,List.getElem_reverse,t]
    change (m (f.refs+g.val*f.width+j)).val=(f.countDigits g bits)[j].1 ∧
      (m (f.countDigits g bits)[j].1).val=(f.countDigits g bits)[j].2.toNat
    rw [rd]
    have he := Nat.mul_le_mul_right f.width g.isLt
    rw [Nat.succ_mul] at he
    have ref := a.reference (g.val*f.width+j) (by change _<f.gadgets*f.width; omega)
    simp only [readings,refValue,Nat.mul_add_mod_of_lt hj] at ref
    simp only [t]
    exact ⟨by simpa [Nat.add_assoc] using ref,data t⟩

/-- Each actual marked copy names the decoded one-copy parameter and place,
and exactly one bit in the owner's compact use bank. -/
theorem Frame.unary_resident {w : ℕ} (f : Frame) (m : Memory w) (a : f.ArraysAt .unary (readings m))
    (i : ℕ) (hi : i<f.marked*f.copies) (param place : ℕ) (b : Bool)
    (paramAt : (m (f.side+3*(i/f.copies)+1)).val=param)
    (placeAt : (m (f.side+3*(i/f.copies)+1+1)).val=place)
    (bitAt : (m (f.external+i)).val=b.toNat) :
    (unaryOperand (f.side+3*(i/f.copies)+1) (f.side+3*(i/f.copies)+1+1) (f.refs+i)
      (f.external+i) param place b).resident m (f.descriptors+5*i) := by
  have hrow (j : ℕ) (hj : j<5) := rows f .unary (readings m) a (i := i) hi hj
  have r0 := hrow 0 (by decide)
  have r1 := hrow 1 (by decide)
  have r2 := hrow 2 (by decide)
  have r3 := hrow 3 (by decide)
  have r4 := hrow 4 (by decide)
  simp [field,Nat.mul_add_div (by decide : 0<5),readings] at r0 r1 r2 r3 r4
  exact ⟨by rw [r0]; rfl,r1,paramAt,r2,r3,r4,placeAt,a.reference i hi,bitAt,trivial⟩

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeConstantRun

/-! # Native installation of the cube lookup operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Constants

/-- Loading a static binary word uses only unsigned returning operations. -/
theorem literal_unsigned (ds : List Bool) : (literal ds).unsigned = true ∧
    (literal ds).withoutAccept = true := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => cases b <;> simp [literal,Code.unsigned,Code.withoutAccept,ih.1,ih.2]

/-- Installing any fixed table takes only unsigned ordinary word instructions
and always uses the enclosing table's final continuation. -/
theorem atField_unsigned (field : VPVNP.BurstRAM.Word 8) (xs : List ℕ) :
    (atField field xs).unsigned = true ∧ (atField field xs).withoutAccept = true := by
  have loop : (emitWords xs).unsigned = true ∧ (emitWords xs).withoutAccept = true := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a «as» ih => simp [emitWords,emitWord,Code.unsigned,Code.withoutAccept,
        (literal_unsigned (digits a)).1,(literal_unsigned (digits a)).2,ih.1,ih.2]
  simpa only [atField,readFrame,Code.block,Code.unsigned,Code.withoutAccept,Bool.true_and] using loop

end RoutingISA.Constants

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM Cube Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Four real frame pointers designate the fixed lookup constants. -/
def Fields (f : Frame) (base idBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem (base+81)=f.zeroAddr ∧ mem (base+82)=f.oneAddr ∧ mem (base+79)=f.recipes ∧ mem (base+47)=idBase

private theorem after_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (field : Word 8) (xs : List ℕ) (p : ℕ) (old : ℕ → ℕ) (st : Bank w) (m : Memory w)
    (actual : readings m=old) (hf : readings pub 0+field.val<2^w) (hp : old (readings pub 0+field.val)=p)
    (hw : 1<2^w) (room : p+xs.length<2^w) (values : ∀ x∈xs,x<2^w) :
    BoundedRun pub mac (Constants.atField field xs) st m (Constants.atField field xs).slots
      (fun z ↦ z.mem=Constants.image p xs old) :=
  (Constants.atField_run pub mac st m field xs p hf (actual ▸ hp) hw room values).mono le_rfl
    (fun z hz ↦ by rwa [actual] at hz)

/-- All four constant arrays are produced by actual ordinary instructions at
the announced addresses. The complete cost is bounded by the size of this
fixed fragment, which depends only on the chosen cube identity. -/
theorem install_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (st : Bank w) (m : Memory w)
    (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (fit : Fits f w (readings pub 0) idBase id) (fields : Fields f (readings pub 0) idBase (readings m)) :
    BoundedRun pub mac (install id) st m (install id).slots (fun z ↦ z.mem=image f idBase id (readings m)) := by
  let base := readings pub 0
  let orig := readings m
  let m₀ := Constants.image f.zeroAddr [0] orig
  let m₁ := Constants.image f.oneAddr [1] m₀
  let mr := Constants.image f.recipes (recipes n b h K s) m₁
  obtain ⟨zAddr,oAddr,rAddr,iAddr⟩ := fields
  have fb : base+112 ≤ f.zeroAddr := fit.frame
  have zo := fit.zero
  have ore := fit.one
  have ri := fit.recipesRoom
  have iw := fit.idsRoom
  have hw : 1 < 2^w := by omega
  have frame₀ (j : ℕ) (hj : j ≤ 111) : m₀ (base+j)=orig (base+j) :=
    Constants.image_outside _ _ _ _ (.inl (by omega))
  have frame₁ (j : ℕ) (hj : j ≤ 111) : m₁ (base+j)=orig (base+j) :=
    (Constants.image_outside _ _ _ _ (.inl (by omega))).trans (frame₀ j hj)
  have frameR (j : ℕ) (hj : j ≤ 111) : mr (base+j)=orig (base+j) :=
    (Constants.image_outside _ _ _ _ (.inl (by omega))).trans (frame₁ j hj)
  have addr (j : Word 8) (h : j.val ≤ 111) : readings pub 0+j.val < 2^w := by change base+j.val<_; omega
  have h₀ := after_run pub mac 81 [0] f.zeroAddr orig st m rfl (addr _ (by decide)) zAddr hw
    (by simp; omega) (by simp)
  have h₁ (u : Bank w) (mu : Memory w) (hm : readings mu=m₀) :=
    after_run pub mac 82 [1] f.oneAddr m₀ u mu hm (addr _ (by decide)) ((frame₀ 82 (by decide)).trans oAddr)
      hw (by simp; omega) (by simpa using hw)
  have hr (u : Bank w) (mu : Memory w) (hm : readings mu=m₁) :=
    after_run pub mac 79 (recipes n b h K s) f.recipes m₁ u mu hm (addr _ (by decide))
      ((frame₁ 79 (by decide)).trans rAddr) hw (by omega) fit.recipeWords
  have hi (u : Bank w) (mu : Memory w) (hm : readings mu=mr) :=
    after_run pub mac 47 (ids id) idBase mr u mu hm (addr _ (by decide)) ((frameR 47 (by decide)).trans iAddr)
      hw iw fit.idWords
  exact h₀.seq (fun u mu hu ↦ (h₁ u mu hu).seq fun v mv hv ↦ (hr v mv hv).seq hi)

/-- The fixed initialization adds neither choices, signs, nor an early accept. -/
theorem install_unsigned (id : TableEntry n b h K s → ℕ) : (install id).unsigned=true ∧
    (install id).withoutAccept=true := by
  have t₀ := Constants.atField_unsigned 81 [0]
  have t₁ := Constants.atField_unsigned 82 [1]
  have tr := Constants.atField_unsigned 79 (recipes n b h K s)
  have ti := Constants.atField_unsigned 47 (ids id)
  simp only [install,Code.block,Code.unsigned,Code.withoutAccept,t₀.1,t₀.2,t₁.1,t₁.2,tr.1,tr.2,ti.1,ti.2,
    Bool.and_self,and_self]

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedPacketRowModel

/-! # Exact images and routed streams of an owned cube-packet row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- Inputs of the native callback along one strict symbol row. All per-packet fields refer to
the globally indexed physical packet. -/
structure PacketRowData (n d blocks b h K s : ℕ) where
  /-- Grouping coordinate. -/
  axis : Fin (n+1)
  /-- Increasing symbol pair of this row. -/
  pair : Symbols d
  /-- Whether this team is at the upper group. -/
  high : Bool
  /-- Absolute packet-bank base. -/
  base : ℕ
  /-- Packet-bank stride. -/
  stride : ℕ
  /-- Next incoming selector bit address at row entry. -/
  selector : ℕ
  /-- Next incoming crossing bit address at row entry. -/
  crossing : ℕ
  /-- Common selection encoded in the public routed prefix. -/
  select : Packet n d blocks → Selector n K h
  /-- Assigned physical demand words. -/
  demand : Packet n d blocks → Ends n → Fin (h*b) → Bool
  /-- Assigned physical supply words at the selected edge widths. -/
  supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

/-- The physical packet produced at a selected finite trial. -/
abbrev packet (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t) :=
  (packetRowEquiv D.axis D.pair ⟨t,ok⟩).val

/-- The two source cursors and complete memory after any scan prefix. -/
structure State (w : ℕ) where
  /-- Next selector word. -/
  sel : ℕ
  /-- Next crossing word. -/
  cross : ℕ
  /-- Memory including all preceding packet writes. -/
  mem : Memory w

/-- The body rectangle prepared for the actual owned side of this packet. -/
def body (p : Packet n d blocks) :=
  bodyPositions (D.select p) D.axis (ownerBit D.axis p.1.2 D.high) (D.demand p) (D.supply p)

/-- Routed cursors and destination of the native callback at a selected packet. -/
def cursor (p : Packet n d blocks) (z : State w) : Cursor :=
  ⟨z.sel,z.cross,RoutingISA.OwnedVertex.bankAt D.base D.stride p⟩

/-- The actual crossing length of this selected packet in the chosen cut. -/
def crossLength (p : Packet n d blocks) :=
  ∑ v : Vertex (n+1), payload (onEdge s) (D.select p).2 (v,D.axis)

/-- Scatter both the selector prefix and its selected data rectangle, in their native order. -/
def visit (p : Packet n d blocks) (z : State w) : State w :=
  let c := D.cursor p z
  let prefixImage := image (selectorPositions (D.select p)) c.dest z.mem
  ⟨z.sel+selectorWidth n K h,z.cross+D.crossLength p,image (D.body p) (c.dest+selectorWidth n K h) prefixImage⟩

/-- The exact chronological packet image up to local trial index `k`. -/
def before (m : Memory w) : ℕ → State w
  | 0 => ⟨D.selector,D.crossing,m⟩
  | k+1 =>
    let z := before m k
    match RoutingISA.OwnedVertex.packetAtNat D.axis D.pair k with
    | none => z
    | some p => D.visit p z

/-- A valid trial applies the physical update of its unique packet. -/
theorem before_visit (m : Memory w) (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t) :
    D.before m (t.val+1) = D.visit (D.packet t ok) (D.before m t.val) := by
  rw [before,(RoutingISA.OwnedVertex.selected_fields D.axis D.pair t ok).1]

/-- Invalid other-coordinate digits change neither routed cursor nor memory. -/
theorem before_skip (m : Memory w) (t : Fin (packetTrials n d blocks)) (no : ¬packetTrialValid t) :
    D.before m (t.val+1) = D.before m t.val := by
  rw [before]
  simp only [RoutingISA.OwnedVertex.packetAtNat,t.isLt,dite_true,Fin.eta,packetTrial,no,dite_false]

/-- Prepared source bits and separated destinations at every selected trial, as a condition on the
original row memory. -/
def PreparedRow (src : Set ℕ) (m : Memory w) : Prop :=
  ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t),
    let p := D.packet t ok
    Prepared src (selectorPositions (D.select p) ++ D.body p) (D.cursor p (D.before m t.val)) m

/-- Initial routed input stays resident through every finite prefix. -/
theorem before_source {src : Set ℕ} (m : Memory w) (ready : D.PreparedRow src m) (k : ℕ) :
    ∀ j ∈ src, (D.before m k).mem j = m j := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro j hj
    by_cases hk : k < packetTrials n d blocks
    · let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
      by_cases ok : packetTrialValid t
      · let p := D.packet t ok
        rw [D.before_visit m t ok]
        obtain ⟨pre,suffix⟩ := (prepared_congr _ _ _ _ ih (ready t ok)).split
        rw [selectors_advance] at suffix
        exact (suffix.image_source hj).trans ((pre.image_source hj).trans (ih j hj))
      · rw [D.before_skip m t ok]
        exact ih j hj
    · rw [before]
      simpa only [RoutingISA.OwnedVertex.packetAtNat,hk,dite_false] using ih j hj

/-- Private choices at a candidate: the body word at a selected physical packet and the empty
sequence on an invalid trial. -/
def choices (t : Fin (packetTrials n d blocks)) :=
  if ok : packetTrialValid t then ((D.body (D.packet t ok)).map Position.digit).flatMap Digit.choices else []

end PacketRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedSingleStage

/-! # One complete oriented singleton stage with its actual frame setup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- Addressed setup followed by the entire owned singleton pass. -/
def singleStage (n : ℕ) : Code := .seq OwnedRowSetup.single (rowLoop (singleCandidate n) scatterSingle)

/-- All private choices, memory and routed cursors of one oriented pass, as
returned from its actual scalar frame and current outer-loop control registers. -/
theorem singleStage_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.left D.right r)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (prepared : D.PreparedRow src m) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : D.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w) :
    TraceRun pub mac (singleStage n) r m (rowChoices D.selected D.localBits)
      (OwnedRowSetup.single.slots +
        ((∑ t : Fin (singlePairTrials n l.d), (6*n+20+if D.selected t then startSingle.slots+5*(l.blocks*l.bc)+2 else 1))+1))
      (fun t mt => Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w (D.before m (singlePairTrials n l.d)).1 ∧
        mt = (D.before m (singlePairTrials n l.d)).2) := by
  have first := traceRun_unsigned (OwnedRowSetup.single_run pub mac r m l D.axis D.left D.right
    loaded fit entry.zero entry.one entry.axis entry.left entry.right) (by decide)
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w D.selector ∧
    t 37 = word w (D.before m (singlePairTrials n l.d)).1 ∧ mt = (D.before m (singlePairTrials n l.d)).2
  have run := first.seq (Q := post) (fun u mu h => by
    obtain ⟨⟨r0,r1,r10,r11,r12,r14,r15,r18,r19⟩,_,r21,hold,hm⟩ := h
    have eqmem : mu = m := funext fun j => Fin.ext (congrFun hm j)
    subst mu
    have en : D.Entry u := ⟨r0,r1,r10,r11,r12,r14,r15,r18,r19,r21,
      (Fin.ext (hold 36 (by decide))).trans sel,(Fin.ext (hold 37 (by decide))).trans cross⟩
    apply (D.scatterRow_run pub mac src u m en prepared frameZ frameBank zAt bankAt frameFit keys allocation).mono le_rfl
    intro t mt h
    exact ⟨keeps_setup_loop hold h.low,h.selector,h.crossing,h.memory⟩)
  simpa only [singleStage,post,List.nil_append,show 6*n+17+3 = 6*n+20 by omega] using run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPacketStreams

/-! # The actual per-packet words shared by both incident groups

Private demand ends and within-group edges never enter the crossing suffix.
Changing the owned side, or its private bits, leaves the crossing stream
identical in every position. Prefix slices therefore feed each physical cursor
from one common ordered label-pair list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {n b h K s w : ℕ}

/-- Little-endian selector digits physically copied from a label-pair prefix. -/
def selectorStream (u : Selector n K h) : List Bool :=
  List.ofFn fun j : Fin (selectorWidth n K h) =>
    VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j

/-- The two routed streams consumed by the actual selector-prefix copy. -/
theorem selector_streams (u : Selector n K h) :
    (selectorPositions u).filterMap Position.selectorBit = selectorStream u ∧
      (selectorPositions u).filterMap Position.crossBit = [] := by
  have eq : selectorPositions u = (selectorStream u).map Position.selector := by
    simp [selectorStream,selectorPositions,Function.comp_def]
  rw [eq]
  generalize selectorStream u = xs
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih => simp [List.filterMap_cons,Position.selectorBit,Position.crossBit,ih]

/-- The prefix has the fixed native selector width. -/
theorem selectorStream_length (u : Selector n K h) : (selectorStream u).length = selectorWidth n K h :=
  List.length_ofFn

/-- Actual packet crossing bits in the common bank order of its two owned views. -/
def crossingStream (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : List Bool :=
  (bodyPositions (b := b) u i false (fun _ _ => false) z).filterMap Position.crossBit

/-- The copied crossing positions have the same bits in the same order for either owner. -/
theorem body_cross_stream (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i bit x z).filterMap Position.crossBit = crossingStream b u i z := by
  let slots := List.ofFn fun k => (bodyOrder n b h s).symm k
  have fmt (bit : Bool) (x : Ends n → Fin (h*b) → Bool) :
      bodyPositions u i bit x z = slots.map (ownedPosition u i bit x z) := by
    simp [slots,bodyPositions,Function.comp_def]
  rw [crossingStream,fmt,fmt,List.filterMap_map,List.filterMap_map]
  apply List.filterMap_congr
  intro p _
  cases p with
  | inl q => rcases q with ⟨e,j⟩; simp only [Function.comp_def,ownedPosition]; split_ifs <;> rfl
  | inr q => rcases q with ⟨e,j⟩; simp only [Function.comp_def,ownedPosition]; split_ifs <;> rfl

/-- The crossing words in the physical pair bank have exactly the packet's declared directional length. -/
theorem crossingStream_length (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (crossingStream b u i z).length = ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i) :=
  body_cross_length ..

/-- A contiguous sublist of a delivered stream is available at its actual pointer plus the prefix length. -/
theorem BitsAt.slice {m : Memory w} {base : ℕ} (pre own post : List Bool)
    (h : BitsAt m base (pre++own++post)) : BitsAt m (base+pre.length) own := by
  intro k
  let j : Fin (pre++own++post).length := ⟨pre.length+k.val,by simp; omega⟩
  have eq := h j
  simp only [Fin.getElem_fin] at eq ⊢
  dsimp only [j] at eq
  have left : pre.length+k.val < (pre++own).length := by simp
  simpa only [Nat.add_assoc,List.getElem_append_left left,List.getElem_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left] using eq

/-- A complete routed stream simultaneously supplies each bit in every constituent interval. -/
theorem BitsAt.append {m : Memory w} {base : ℕ} {xs ys : List Bool}
    (hx : BitsAt m base xs) (hy : BitsAt m (base+xs.length) ys) : BitsAt m base (xs++ys) := by
  intro k
  simp only [Fin.getElem_fin]
  by_cases hk : k.val < xs.length
  · rw [List.getElem_append_left hk]
    exact hx ⟨k.val,hk⟩
  · have hi : k.val-xs.length < ys.length := by have := k.isLt; simp at this; omega
    rw [List.getElem_append_right (Nat.le_of_not_gt hk)]
    have eq := hy ⟨k.val-xs.length,hi⟩
    simpa only [Fin.getElem_fin,Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt hk)] using eq

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISADeclaredRowFrame

/-! # Keeping the outer unordered-pair cursor across a row tally

Registers 22 and 23 carry the current unordered-pair trial and its bound.
Neither the packet candidate filter nor the scalar row updates overwrite
these registers on either conditional branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.DeclaredRow

private theorem candidates_keep (n : ℕ) :
    (Owned.packetCandidate n).keeps 22 = true ∧ (Owned.packetCandidate n).keeps 23 = true ∧
    (Owned.singleCandidate n).keeps 22 = true ∧ (Owned.singleCandidate n).keeps 23 = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Owned.packetCandidate n).keeps 22 && true) = true ∧
      ((Owned.packetCandidate n).keeps 23 && true) = true ∧
      (Owned.singleCandidate n).keeps 22 = true ∧ (Owned.singleCandidate n).keeps 23 = true
    simpa only [Bool.and_true] using ih

/-- The sole diagonal row scan preserves each reserved outer cursor word. -/
theorem diagonal_keeps (n : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (SingleTally.oriented n).keeps k = true := by
  obtain ⟨_,_,h22,h23⟩ := candidates_keep n
  rcases hk with rfl | rfl
  · change ((Owned.singleCandidate n).keeps 22 && true) = true
    simp [h22]
  · change ((Owned.singleCandidate n).keeps 23 && true) = true
    simp [h23]

/-- The packet and two singleton orientations of a strict row preserve the
outer unordered-pair cursor and its bound on all executed paths. -/
theorem strict_keeps (n : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (strict n).keeps k = true := by
  obtain ⟨h22,h23,_,_⟩ := candidates_keep n
  have hs := diagonal_keeps n k hk
  rcases hk with rfl | rfl
  · change (((Owned.packetCandidate n).keeps 22 && true) &&
      ((SingleTally.oriented n).keeps 22 && (SingleTally.oriented n).keeps 22)) = true
    simp [h22,hs]
  · change (((Owned.packetCandidate n).keeps 23 && true) &&
      ((SingleTally.oriented n).keeps 23 && (SingleTally.oriented n).keeps 23)) = true
    simp [h23,hs]

end RoutingISA.DeclaredRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedRowModel

/-! # Reading a true timed RAM certificate from a physical site terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamTapeHandoff TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (leaves mem_leaves_iff)
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
/-- The parsed site context uses the ordinary physical port layout widened by the trusted timer tape. -/
abbrev Site (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) (n d e w : ℕ) :=
  Processor.Row.Context P (fun j => extend (lib j) (mark j)) n d e w

variable (X : Site P lib mark n d e w)

/-- The genuine unmasked sorter terminal, including valid zero-weight rows. -/
def Checked (q : Label P Q m g) (sg : Option Bool) : Prop :=
  ∃ z, q = .site (.sort sg (some z)) ∧ TeamTapeInputRoute.Verify.processor.body.code z = .halt true

/-- The physical prelude and whole row start at the bank with its trusted native template.
The enclosing source clock has already charged its generation. -/
def Model (bits : List Bool) (sg : Option Bool) (pass : Prop) (T : ℕ) : Prop :=
  ∃ t < T, ∃ q out b, StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
    (TrustedClock.installed Layout.input X.raw) (q,[]) out ∧ code P lib mark q = .halt b ∧
    (b = true ↔ pass ∧ sg.isSome = true) ∧
    (∀ z, Checked q z ↔ pass ∧ z = sg) ∧ (b = true → negative P q = sg.getD false)

/-- The clock envelope includes the actual timed reset cost for each call. -/
noncomputable def budget (N : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  X.cost (TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es) es

/-- A chronological row with the genuine metered native semantics. -/
abbrev Endpoint (N : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r) : Prop :=
  EndpointRow P X.pub (fun j => (lib j).timedEval (mark j) N) X.block X.limit X.cap X.frame es out

/-- A row certifies the exact branch string after validating its transmitted
frame and all occupied sorter lanes. -/
def certified (N : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ es out, Endpoint X N es out ∧ X.guard out = true ∧ X.sorted es ∧ bits = chunkBits es ∧ chunkSign (some false) es = sg

/-- All accepted timed rows reach their exact physical terminal. -/
def forward (N : ℕ) : Prop := ∀ es out, Endpoint X N es out →
  Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es)

/-- Every physical supply gives a rejected row or the checked run of a timed native endpoint. -/
def supplied (N : ℕ) : Prop := ∀ u : Supply,
  (∃ bits sg T, Prefix u bits ∧ Model X bits sg False T) ∨
  ∃ es out, Prefix u (chunkBits es) ∧ Endpoint X N es out ∧
    Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es)

/-- The elapsed clock of an unmasked checked timed row. -/
def checkedRun (T : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ t < T, ∃ q bank, StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
    (TrustedClock.installed Layout.input X.raw) (q,[]) bank ∧ Checked q sg

theorem checked_halt {q : Label P Q m g} {sg : Option Bool} (h : Checked q sg) :
    code P lib mark q = .halt sg.isSome ∧ negative P q = sg.getD false := by
  obtain ⟨z,rfl,row⟩ := h
  have old := Processor.Row.checked_halt (lib:=fun j => extend (lib j) (mark j))
    (q:=Processor.Label.sort (P:=P) (Q:=Q) (m:=m+1) (g:=g) sg (some z)) ⟨z,rfl,row⟩
  change (Processor.code P _ (.sort sg (some z))).rename TeamClocked.Port.user Label.site = _ ∧ _
  rw [old.1]
  exact ⟨rfl,rfl⟩

private theorem compare {u : Supply} {bits bs : List Bool} {weight : Option Bool} {pass : Prop} {T t : ℕ}
    (h : Model X bs weight pass T) (hbits : Prefix u bits) (hbs : Prefix u bs)
    {q bank b} (run : StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
      (TrustedClock.installed Layout.input X.raw) (q,[]) bank) (halt : code P lib mark q = .halt b) :
    bits = bs ∧ (b = true ↔ pass ∧ weight.isSome = true) ∧
      (∀ z, Checked q z ↔ pass ∧ z = weight) ∧ (b = true → negative P q = weight.getD false) := by
  obtain ⟨t',_,q',bank',b',replay,terminal,accepted,checked,sign⟩ := h
  obtain ⟨spelling,_,rfl,_⟩ := TeamSiteWitness.prefix_unique u hbits hbs run replay halt terminal
  obtain rfl := StackOp.halt.inj (halt.symm.trans terminal)
  exact ⟨spelling,accepted,checked,sign⟩

private theorem terminal {N : ℕ} (all : supplied X N) {bits : List Bool} {t q bank b}
    (run : StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
      (TrustedClock.installed Layout.input X.raw) (q,[]) bank) (halt : code P lib mark q = .halt b) :
    (b = true → certified X N bits (some (negative P q))) ∧ (∀ sg, Checked q sg → certified X N bits sg) := by
  let u := TeamSiteChoices.extend bits
  have hb : Prefix u bits := prefix_extend _
  rcases all u with ⟨bs,weight,T,pre,model⟩ | ⟨es,out,pre,row,model⟩
  · obtain ⟨_,accept,check,_⟩ := compare X model hb pre run halt
    exact ⟨fun h => ((accept.mp h).1).elim,fun sg h => (((check sg).mp h).1).elim⟩
  · obtain ⟨eq,accept,check,sign⟩ := compare X model hb pre run halt
    constructor
    · intro h
      obtain ⟨⟨guard,sort⟩,live⟩ := accept.mp h
      refine ⟨es,out,row,guard,sort,eq,?_⟩
      rw [sign h]
      cases eq : chunkSign (some false) es <;> simp_all
    · intro sg h
      obtain ⟨⟨guard,sort⟩,weight⟩ := (check sg).mp h
      exact ⟨es,out,row,guard,sort,eq,weight.symm⟩

/-- True finite leaves coincide with certified chronological spellings and their
nonzero signs at any clock covering the admitted rows. -/
theorem leaf_iff {N T : ℕ} (emit : forward X N) (all : supplied X N)
    (clock : ∀ es out, Endpoint X N es out → budget X N es ≤ T) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ leaves (code P lib mark) (negative P) T (.site Processor.start) (TrustedClock.installed Layout.input X.raw) ↔
      certified X N bits (some z) := by
  rw [mem_leaves_iff]
  constructor
  · rintro ⟨t,_,q,b,run,halt,sg⟩
    exact sg ▸ (terminal X all run halt).1 rfl
  · rintro ⟨es,out,row,guard,sort,rfl,sg⟩
    obtain ⟨t,ht,q,b,ok,run,halt,valid,_,sign⟩ := emit es out row
    have yes := valid.mpr ⟨⟨guard,sort⟩,sg ▸ rfl⟩
    exact ⟨t,ht.trans_le (clock es out row),q,b,run,yes ▸ halt,(sign yes).trans (by rw [sg]; rfl)⟩

/-- Unmasked physical checks also retain zero-weight native paths. -/
theorem checked_iff {N T : ℕ} (emit : forward X N) (all : supplied X N)
    (clock : ∀ es out, Endpoint X N es out → budget X N es ≤ T) (bits : List Bool) (sg : Option Bool) :
    checkedRun X T bits sg ↔ certified X N bits sg := by
  constructor
  · rintro ⟨t,_,q,b,run,check⟩
    exact (terminal X all run (checked_halt (lib:=lib) (mark:=mark) check).1).2 sg check
  · rintro ⟨es,out,row,guard,sort,rfl,rfl⟩
    obtain ⟨t,ht,q,b,_,run,_,_,check,_⟩ := emit es out row
    exact ⟨t,ht.trans_le (clock es out row),q,b,run,(check _).mpr ⟨⟨guard,sort⟩,rfl⟩⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedSingleTape

/-! # Encoding a singleton row's local bit fields from a chronological tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- The diagonal singleton loop consumes one private bit at each used slot, while the
off-diagonal loop has only shared loads. -/
theorem localBits_eq (t : Fin (singlePairTrials n d)) :
    D.localBits t = if D.left = D.right then D.bits t else [] := by
  unfold localBits positions
  generalize D.bits t = bs
  by_cases eqn : D.left = D.right <;> simp only [eqn,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,singlePositions]
  all_goals induction bs <;> simp_all only [List.map_nil,List.map_cons,List.flatMap_nil,List.flatMap_cons,
    Position.digit,Digit.choices,List.singleton_append,List.nil_append]

/-- Predicted number of private bits at this trial. -/
def privateWidth (t : Fin (singlePairTrials n d)) :=
  if D.selected t ∧ D.left = D.right then len else 0

/-- Replace only the singleton values at a diagonal grouping pair, by the successive tape bits
of the corresponding label trial. Every off-diagonal source bit is left in place. -/
def withTape (tape : ℕ → Bool) : SingleRowData n d len :=
  let draw (p : Label (n+1) d × Label (n+1) d) (j : Fin len) :=
    if h : D.left = D.right ∧ p.1 D.axis = D.left ∧ p.2 D.axis = D.right then
      let t := (singleOrderedPairs D.axis D.left D.right).symm ⟨p,h.2⟩
      tape (ChoiceTape.offset D.privateWidth t.val + j.val)
    else D.value p j
  {D with value := draw}

/-- Original values are retained on every crossing singleton and every label pair outside
the visited diagonal row. -/
theorem withTape_exterior (tape : ℕ → Bool) (p : Label (n+1) d × Label (n+1) d)
    (outside : ¬(D.left = D.right ∧ p.1 D.axis = D.left ∧ p.2 D.axis = D.right)) :
    (D.withTape tape).value p = D.value p := by
  funext j
  simp only [withTape,outside,dite_false]

/-- The recovered fields give the specified consecutive bit slice at a selected diagonal trial. -/
theorem withTape_diagonal (tape : ℕ → Bool) (same : D.left = D.right) (t : Fin (singlePairTrials n d)) :
    (D.withTape tape).bits t = ChoiceTape.segment tape (ChoiceTape.offset D.privateWidth t.val) len := by
  let p := (singleOrderedPairs D.axis D.left D.right) t
  have yes : D.left = D.right ∧ p.val.1 D.axis = D.left ∧ p.val.2 D.axis = D.right := ⟨same,p.property⟩
  have back : (singleOrderedPairs D.axis D.left D.right).symm ⟨p.val,yes.2⟩ = t := Equiv.symm_apply_apply ..
  apply List.ext_getElem (by simp [bits,ChoiceTape.segment])
  intro j hj _
  simp only [bits,List.getElem_ofFn]
  change (D.withTape tape).value p.val _ = _
  simp only [withTape,dite_eq_left yes,back,ChoiceTape.segment,List.getElem_map,List.getElem_range',Nat.one_mul]

/-- The starting crossing address does not depend on private diagonal singleton values. -/
theorem withTape_cursor (tape : ℕ → Bool) (m : Memory w) (k : ℕ) :
    ((D.withTape tape).before m k).1 = (D.before m k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [(D.withTape tape).before_visit m t yes,D.before_visit m t yes]
        exact congrArg (· + D.crossWords) ih
      · rw [(D.withTape tape).before_skip m t yes,D.before_skip m t yes]
        exact ih
    · simpa only [before,hk,dite_false] using ih

/-- The guessed singleton values can be replaced while retaining every routed-source requirement. -/
theorem prepared_withTape {src : Set ℕ} (tape : ℕ → Bool) (m : Memory w) (ready : D.PreparedRow src m) :
    (D.withTape tape).PreparedRow src m := by
  intro t ok
  rw [D.withTape_cursor]
  apply (ready t ok).of_routed
  change (singlePositions (decide (D.left=D.right)) (D.bits t)).map Position.routed =
    (singlePositions (decide (D.left=D.right)) ((D.withTape tape).bits t)).map Position.routed
  by_cases same : D.left = D.right
  · simp [same,singlePositions,bits,Function.comp_def,Position.routed]
  · have keep := D.withTape_exterior tape (D.pair t) (by simp [same])
    change _ = (singlePositions _ (List.ofFn ((D.withTape tape).value (D.pair t)))).map _
    rw [keep]
    rfl

/-- The full native row consumes exactly the initial slice predicted by its fixed trial widths. -/
theorem withTape_choices (tape : ℕ → Bool) :
    rowChoices (D.withTape tape).selected (D.withTape tape).localBits =
      ChoiceTape.segment tape 0 (ChoiceTape.offset D.privateWidth (singlePairTrials n d)) := by
  apply ChoiceTape.row_segment
  intro t
  change (if D.selected t then (D.withTape tape).localBits t else []) = _
  by_cases valid : D.selected t <;> by_cases same : D.left = D.right
  · rw [ite_eq_left valid,localBits_eq,ite_eq_left (show (D.withTape tape).left = (D.withTape tape).right from same),D.withTape_diagonal tape same t]
    simp [privateWidth,same,valid]
  · rw [ite_eq_left valid,localBits_eq,ite_eq_right (show (D.withTape tape).left ≠ (D.withTape tape).right from same)]
    simp [privateWidth,same,ChoiceTape.segment]
  all_goals simp [valid,privateWidth,ChoiceTape.segment]

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeVisits

/-! # The actual packet and vertex ordinals of a native team directory

Strict grouping rows enumerate dense successful packet-trial ranks followed
by the local half-cube vertex rank. The team's square traversal keeps exactly
the directed rows whose first symbol it owns. A co-located pair visits the
two disjoint half-cubes in their corresponding ordered rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeVisits

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Physical.VertexIndex RoutingISA.OwnedVertex
open scoped Classical

variable {n d : ℕ}

/-- Number of successfully decoded packet trials on a strict symbol pair. -/
def packets (n d blocks : ℕ) := 2*blocks*(d.choose 2)^n

/-- Chronological dense packet rank of the executable row, in both directions. -/
noncomputable def packet (axis : Fin (n+1)) (pair : Symbols d) (blocks : ℕ) :
    Fin (packets n d blocks) ≃ {p : Packet n d blocks // p.1.1 axis=pair} :=
  (densePacketEquiv axis pair).symm.trans (packetRowEquiv axis pair)

private def vertexPair (axis : Fin (n+1)) (high : Bool) {blocks : ℕ} (p : Packet n d blocks) (j : Fin (2^n)) :=
  (p,(owned p axis high j).val)

private noncomputable def atPair (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (xy : Fin (packets n d blocks) × Fin (2^n)) :=
  vertexPair axis high (packet axis pair blocks xy.1).val xy.2

/-- The emitted triple at a fixed compact packet/vertex rank. -/
noncomputable def atRank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (i : Fin (packets n d blocks * 2^n)) : Packet n d blocks × Vertex (n+1) :=
  atPair axis pair high blocks (finProdFinEquiv.symm i)

private theorem at_coordinates (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (x : Fin (packets n d blocks)) (u : Fin (2^n)) :
    atRank axis pair high blocks (finProdFinEquiv (x,u)) = vertexPair axis high (packet axis pair blocks x).val u := by
  unfold atRank
  rw [Equiv.symm_apply_apply]
  rfl

/-- The exact fixed-length list appended by the strict native vertex emitter. -/
noncomputable def row (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ) :
    List (Packet n d blocks × Vertex (n+1)) := List.ofFn (atRank axis pair high blocks)

/-- Recover the genuine local rank from a packet and vertex in this directed row. -/
noncomputable def rank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (p : Packet n d blocks) (v : Vertex (n+1)) (hp : p.1.1 axis = pair)
    (hv : vertexLabel p v axis = groupSymbol p axis high) : Fin (packets n d blocks * 2^n) :=
  finProdFinEquiv ((packet axis pair blocks).symm ⟨p,hp⟩,(owned p axis high).symm ⟨v,hv⟩)

private theorem at_rank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (p : Packet n d blocks) (v : Vertex (n+1)) (hp : p.1.1 axis = pair)
    (hv : vertexLabel p v axis = groupSymbol p axis high) :
    atRank axis pair high blocks (rank axis pair high blocks p v hp hv) = (p,v) := by
  unfold rank
  rw [at_coordinates,(packet axis pair blocks).apply_symm_apply,vertexPair,(owned p axis high).apply_symm_apply]

/-- This local list contains the true vertex exactly on its packet's grouping
pair and the selected side, regardless of the orientation bit. -/
theorem mem_row (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ row axis pair high blocks ↔ pv.1.1.1 axis=pair ∧ vertexLabel pv.1 pv.2 axis=groupSymbol pv.1 axis high := by
  rw [row,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    let parts := finProdFinEquiv.symm i
    let p := packet axis pair blocks parts.1
    exact ⟨p.property,(owned p.val axis high parts.2).property⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨_,at_rank axis pair high blocks pv.1 pv.2 h₁ h₂⟩

theorem row_nodup (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ) :
    (row axis pair high blocks).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  -- Reindex the source indices by the actual product order used by the loop.
  obtain ⟨i',rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j',rfl⟩ := finProdFinEquiv.surjective j
  rcases i' with ⟨x,u⟩; rcases j' with ⟨y,v⟩
  rw [at_coordinates,at_coordinates] at hij
  simp only [vertexPair,Prod.mk.injEq] at hij
  obtain ⟨px,pv⟩ := hij
  obtain rfl : x=y := (packet axis pair blocks).injective (Subtype.ext px)
  obtain rfl : u=v := (owned _ axis high).injective (Subtype.ext pv)
  rfl

/-- The unique ordered grouping pair assigned to the given packet vertex. -/
def key (axis : Fin (n+1)) {blocks : ℕ} (pv : Packet n d blocks × Vertex (n+1)) : Fin d × Fin d :=
  if cornerBits pv.1 pv.2 axis then (pv.1.1.1 axis).val.swap else (pv.1.1.1 axis).val

theorem key_fst (axis : Fin (n+1)) {blocks : ℕ} (pv : Packet n d blocks × Vertex (n+1)) :
    (key axis pv).1 = vertexLabel pv.1 pv.2 axis := by simp [key,vertexLabel]; split <;> rfl

private theorem key_pair (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) {blocks : ℕ}
    (pv : Packet n d blocks × Vertex (n+1)) :
    key axis pv = (if high then pair.val.swap else pair.val) ↔
      pv.1.1.1 axis=pair ∧ vertexLabel pv.1 pv.2 axis = groupSymbol pv.1 axis high := by
  let z := pv.1.1.1 axis
  change (if cornerBits pv.1 pv.2 axis then z.val.swap else z.val) = (if high then pair.val.swap else pair.val) ↔
    z=pair ∧ (if cornerBits pv.1 pv.2 axis then z.val.2 else z.val.1) = (if high then z.val.2 else z.val.1)
  have zlt := z.property
  have plt := pair.property
  cases hb : cornerBits pv.1 pv.2 axis <;> cases high <;> simp only [Bool.false_eq_true,ite_false,ite_true, and_true]
  · exact Subtype.val_inj
  · constructor
    · intro e
      have bad := congrArg (fun v : Fin d × Fin d => v.1<v.2) e
      change (z.val.1 < z.val.2) = (pair.val.2 < pair.val.1) at bad
      exact (plt.not_gt (bad.mp zlt)).elim
    · exact fun hh => (zlt.ne hh.2).elim
  · constructor
    · intro e
      have bad := congrArg (fun v : Fin d × Fin d => v.1<v.2) e
      change (z.val.2 < z.val.1) = (pair.val.1 < pair.val.2) at bad
      exact (zlt.not_gt (bad.mpr plt)).elim
    · exact fun hh => (zlt.ne hh.2.symm).elim
  · exact Prod.swap_injective.eq_iff.trans Subtype.val_inj

/-- The actual two possible strict emitter roles, with no vertices on a diagonal row. -/
noncomputable def orderedRow (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d) : List (Packet n d blocks × Vertex (n+1)) :=
  if h : lo<hi then row axis ⟨(lo,hi),h⟩ false blocks
  else if h : hi<lo then row axis ⟨(hi,lo),h⟩ true blocks else []

/-- Each emitted vertex has precisely this ordered pair of grouping symbols. -/
theorem mem_orderedRow (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ orderedRow axis blocks lo hi ↔ key axis pv = (lo,hi) := by
  rcases lt_trichotomy lo hi with less | rfl | greater
  · rw [orderedRow,dite_eq_left less,mem_row]
    exact (key_pair axis ⟨(lo,hi),less⟩ false pv).symm
  · simp only [orderedRow,lt_self_iff_false,dite_false,List.not_mem_nil,false_iff]
    intro h
    have diff : (key axis pv).1 ≠ (key axis pv).2 := by
      unfold key; split
      · exact (pv.1.1.1 axis).property.ne.symm
      · exact (pv.1.1.1 axis).property.ne
    exact diff ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  · rw [orderedRow,dite_eq_right greater.not_gt,dite_eq_left greater,mem_row]
    exact (key_pair axis ⟨(hi,lo),greater⟩ true pv).symm

private theorem ordered_nodup (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d) :
    (orderedRow axis blocks lo hi).Nodup := by unfold orderedRow; split <;> first | exact row_nodup .. | (split <;> first | exact row_nodup .. | exact List.nodup_nil)

end FiniteEvaluator.CubeVisits

end BorderVNP
end Computability
end OAI

end
