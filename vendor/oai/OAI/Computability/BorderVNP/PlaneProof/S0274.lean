module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0179
public import OAI.Computability.BorderVNP.PlaneProof.S0258
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0260
public import OAI.Computability.BorderVNP.PlaneProof.S0230
public import OAI.Computability.BorderVNP.PlaneProof.S0261
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0253
public import OAI.Computability.BorderVNP.PlaneProof.S0235

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCellTraceAssignment

/-! # Private assignments in the native cell-checker trace

Private wire guesses form a fixed-length prefix of the consumed choice tape.
External bits are deterministic and consume no choice. After fixing the prefix,
the signed sum of the remaining checker leaves is precisely the sparse
directory entry at that wire assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Compact

open VPVNP RAMTape BurstRAM RoutingISA RoutingISA.CompactMachine
open CellMacro CellMacro.Generator CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0050 (deterministic_run guess_decode setValues)

/-- All successfully consumed bytecode tapes, with the Boolean terminal sign. -/
def instructionTraces (ops : List Op) (f : Flags) (v : List Bool) :=
  FieldReplay.leaves code CellMacro.negative (budget ops) (f,.fetch) (bank (stream ops) v [])

/-- A nonbranching opcode changes the flags and value stack without consuming a choice. -/
theorem deterministic (o : Op) (ho : o ≠ .guess) (ops : List Op) (f : Flags) (v : List Bool) :
    instructionTraces (o::ops) f v =
      instructionTraces ops (o.effect f v false).1 (o.effect f v false).2 := by
  obtain ⟨d,hd,run⟩ := deterministic_run o ho f (stream ops) v
  have h : budget ops ≤ budget (o::ops) - d := by simp [budget] at *; omega
  change FieldReplay.leaves code CellMacro.negative (budget (o::ops)) (f,.fetch)
    (bank (o.bits ++ stream ops) v []) = _
  rw [show budget (o::ops) = (budget (o::ops)-d)+d by simp [budget] at *; omega,FieldSelect.leaves_segment run]
  exact stableLeaves _ _ (CellMacro.execute ops _ _ _ le_rfl).1 h

private theorem literalPrefix (bits : List Bool) (ops : List Op) (f : Flags) (v : List Bool) :
    instructionTraces (bits.map Op.literal ++ ops) f v = instructionTraces ops f (bits.reverse ++ v) := by
  induction bits generalizing v with
  | nil => rfl
  | cons b bits ih =>
    rw [List.map_cons,List.cons_append,deterministic (.literal b) (by intro h; cases h)]
    simpa [Op.effect] using ih (b::v)

/-- A genuine guess consumes one leading bit and pushes precisely that bit. -/
theorem guess (ops : List Op) (f : Flags) (v : List Bool) (bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces (.guess::ops) f v ↔
      ∃ b tail, bs = b::tail ∧ (tail,sg) ∈ instructionTraces ops f (b::v) := by
  let n := budget ops
  have h : budget (.guess::ops) = (n+1+1)+2 := by simp [n,budget,Op.ticks]; omega
  change (bs,sg) ∈ FieldReplay.leaves code CellMacro.negative _ (f,.fetch)
    (bank (Op.guess.bits ++ stream ops) v []) ↔ _
  rw [h,FieldSelect.leaves_segment (guess_decode f (stream ops) v)]
  rw [FieldReplay.mem_choose_iff _ _ _ _ _ _ _ (show code (f,.choose) = _ from rfl)]
  simp only [FieldReplay.leaves,code,setValues]
  cases bs with
  | nil => simp
  | cons b bs => cases b <;> simp [instructionTraces,n,bank]

/-- The first bits in chronological order are exactly the private wire bits in
reverse address order. Every remaining bit belongs to the sparse validator. -/
theorem guess_prefix (k : ℕ) (ops : List Op) (f : Flags) (v bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces (List.replicate k .guess ++ ops) f v ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ instructionTraces ops f ((bs.take k).reverse ++ v) := by
  induction k generalizing v bs with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,guess]
    cases bs with
    | nil => simp
    | cons b bs => simp [ih,List.reverse_cons,List.append_assoc]

/-- The directory's traces conditioned on one particular wire assignment.
Its temporary guesses are still ordinary native choice tapes. -/
def assignmentTails (D : Directory) (e : List ℕ) (wires external : List Bool) :=
  instructionTraces (D.checkAssignment.expand e) ⟨true,false⟩ (wires ++ external)

private theorem program_eq (D : Directory) (k : ℕ) (e : List ℕ) :
    (D.program k).expand e = List.replicate k .guess ++ D.checkAssignment.expand e := by
  simp [Directory.program,Stmt.expand,NatExpr.eval,List.flatMap_def,List.map_const']

/-- Decode the true private-wire assignment and the exact remaining choice
tape from a successful trace of the fully seeded directory. -/
theorem directory_prefix (D : Directory) (k : ℕ) (external : List Bool) (e : List ℕ)
    (bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces ((withExternal external (D.program k)).expand e) ⟨true,false⟩ [] ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ assignmentTails D e (bs.take k).reverse external := by
  rw [withExternal,expand_push,literalPrefix,List.reverse_reverse,List.append_nil,program_eq,guess_prefix]
  rfl

/-- Every returning native tape in the physical checker has the advertised
wire prefix and exactly one chronological residual tape. The converse
constructs a true private call trace for every such residual tape. -/
theorem native_assignment_iff {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (D : Directory) (k : ℕ) (external : List Bool) (e : List ℕ) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] [])
      (io [] [] (stream ((withExternal external (D.program k)).expand e)).reverse))
    (time : let ops := (withExternal external (D.program k)).expand e
      2*(3*((CompactFrame.pack w payload).length*w)+genCost+(2*(stream ops).length+1)+budget ops) ≤ n^25)
    (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ assignmentTails D e (bs.take k).reverse external := by
  rw [packed_choices_iff gen n hw payload _ compiled time]
  exact directory_prefix D k external e bs sg

/-- A prescribed assignment and residual checker tape encode a unique full
native tape, including the order in which guessed wires are pushed onto the stack. -/
theorem native_assignment_encode {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (D : Directory) {k : ℕ} (external : List Bool) (e : List ℕ) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] [])
      (io [] [] (stream ((withExternal external (D.program k)).expand e)).reverse))
    (time : let ops := (withExternal external (D.program k)).expand e
      2*(3*((CompactFrame.pack w payload).length*w)+genCost+(2*(stream ops).length+1)+budget ops) ≤ n^25)
    (x : Fin k → Bool) (tail : List Bool) (sg : Bool) :
    ((List.ofFn x).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      (tail,sg) ∈ assignmentTails D e (List.ofFn x) external := by
  rw [native_assignment_iff gen n hw payload D k external e compiled time]
  have hlen : (List.ofFn x).reverse.length = k := by simp
  have hd : ((List.ofFn x).reverse ++ tail).drop k = tail := by
    simpa only [hlen] using (List.drop_left (l₁ := (List.ofFn x).reverse) (l₂ := tail))
  have ht : ((List.ofFn x).reverse ++ tail).take k = (List.ofFn x).reverse := by
    simpa only [hlen] using (List.take_left (l₁ := (List.ofFn x).reverse) (l₂ := tail))
  simp [hd,ht]

/-- Native choices of the fixed typed directory translator and evaluator, with
the metadata parser, literal seeding and clock of the actual library slot. -/
theorem typed_native_assignment {w n : ℕ} (D : Directory) (k : ℕ) (external : List Bool)
    (width : 0 < w) (profile : D.ProfileWidths)
    (time : let payload := Packet.input D k external
      let ops := (withExternal external (D.program k)).expand []
      2*(3*((CompactFrame.pack w payload).length*w)+
        CompactPacket.generationCost 8 (Packet.bits D k) external (D.program k) (CellPrivate.translateClock D k)+
        (2*(stream ops).length+1)+budget ops) ≤ n^25)
    (x : Fin k → Bool) (tail : List Bool) (sg : Bool) :
    ((List.ofFn x).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈
      choices (CompactPacket.driver CellPrivate.translate 8 3) n (CompactFrame.pack w (Packet.input D k external)) ↔
      (tail,sg) ∈ assignmentTails D [] (List.ofFn x) external := by
  obtain ⟨t,ht,translation⟩ := CellPrivate.translate_run D k external profile
  obtain ⟨cost,hc,run⟩ := CompactPacket.driver_run CellPrivate.translate 8 3 (Packet.bits D k)
    external (D.program k) (D.program_fitsDepth k) translation
  apply native_assignment_encode _ n width _ D external [] run _ x tail sg
  dsimp only [Packet.input,CompactPacket.generationCost] at time hc ⊢
  omega

private theorem signedSum {K Q : Type} [DecidableEq K] (C : StackCode K Q) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) :
    (∑ p ∈ FieldReplay.leaves C neg t q s, TeamTape.haltWeight true p.2) = TeamStack.paths C neg t q s := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,FieldReplay.leaves]
  | succ t ih =>
    cases h : C q with
    | choose l r =>
      simp only [TeamStack.paths,FieldReplay.leaves,h,Finset.sum_disjUnion,Finset.sum_map]
      exact congrArg₂ (·+·) (ih l s) (ih r s)
    | halt a => cases a <;> simp [TeamStack.paths,FieldReplay.leaves,h,TeamTape.haltWeight]
    | _ => simp [TeamStack.paths,FieldReplay.leaves,h,ih]

/-- Summing actual residual native paths for one fixed wire assignment gives
its signed directory weight. Distinct wire assignments are separated before
any sum over the auxiliary checker choices. -/
theorem assignmentTails_sum (D : Directory) (e : List ℕ) (wires external : List Bool) :
    (∑ p ∈ assignmentTails D e wires external, TeamTape.haltWeight true p.2) =
      D.weight (lookup (wires ++ external)) := by
  rw [assignmentTails,instructionTraces,signedSum,(CellMacro.execute _ _ _ _ le_rfl).2,D.value_checkAssignment]
  simp [TeamTape.haltWeight]

end FiniteDiagonal.CellTrace.Compact

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridBoxRead

/-! # Exact contraction of the sparse one-copy private box

The supplied bank places all guessed and boundary bits at their canonical offsets.
Bits for the unary reports can follow them or be supplied elsewhere by the enclosing
bundle. A passing assignment contributes one in the guard contraction, including
characteristic two. Summing all private wire assignments computes the actual cell entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} [Fintype C] (cell : N.Site → C) (c : C)
variable {m n s : ℕ} (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (rules : ∀ v : N.Site, Rule N v)
variable {R : Type*} [CommSemiring R]

omit [Fintype C] in
/-- On the exact physical cell bank, the Boolean success of the sparse directory
is the semiring-valued product of all the actual local guards. -/
theorem oneCopy_product (use : Port → Bool) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (bank : ℕ → Bool)
    (hread : ∀ i : Fin (stride N cell c), bank i.val = copyBits N cell c g x i)
    (huse : ∀ v : {v : N.Site // cell v = c}, ∀ l p, rules v.val = .unary l p →
      bank (p.atBit 0 0) = use p) :
    (if ((directory N cell c siteID edgeID portID (fun v => rules v.val) 1).observations bank).isSome
      then (1:R) else 0) =
      CellAddresses.factor N cell c edgeID portID (guardedTable N rules use) g x := by
  unfold CellAddresses.factor guardedTable
  rw [Fintype.prod_boole]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  apply propext
  rw [directory_accepts]
  have atSite (v : {v : N.Site // cell v = c}) :
      accepts N cell c edgeID portID v bank 0 0 (rules v.val) =
      (rules v.val).passes (fun
        | .inl ⟨e,k⟩ => (wire N cell c edgeID portID v e k).elim g x
        | .inr ⟨p,k⟩ => x (port N cell c edgeID portID v p k)) use := by
    rw [accepts_passes]
    have hl : (fun l => bank (0+(lane N cell c edgeID portID v l).val)) = (fun
        | .inl ⟨e,k⟩ => (wire N cell c edgeID portID v e k).elim g x
        | .inr ⟨p,k⟩ => x (port N cell c edgeID portID v p k)) := by
      funext l
      rw [Nat.zero_add, hread]
      rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> simp only [lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    rw [hl]
    cases hv : rules v.val with
    | truth => rfl
    | unary l p => rw [Rule.passes,Rule.passes,huse v l p hv]
  constructor
  · intro h v
    convert! (atSite v).symm.trans (by simpa using h 0 (by decide) v) using 2
    funext l
    rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl
  · intro h i hi v
    have he : i = 0 := by omega
    subst i
    simp only [Nat.zero_mul]
    apply (atSite v).trans
    convert! h v using 2
    funext l
    rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl

/-- The private directory with one guessed vector per cell gives exactly the
`cellTables` entry on the exposed cable and external words, for any commutative semiring. -/
theorem sum_privateBox (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (use : Port → Bool) (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool)
    (bank : (Fin (guessedSize N cell c) → Bool) → ℕ → Bool)
    (hread : ∀ g i, bank g i.val = copyBits N cell c g
      ((suppliedWords N cell c edgeID portID).symm (fun u =>
        match u with | .inl e => w e | .inr p => args p)) i)
    (huse : ∀ g (v : {v : N.Site // cell v = c}) l p,
      rules v.val = .unary l p → bank g (p.atBit 0 0) = use p) :
    (∑ g, if ((directory N cell c siteID edgeID portID (fun v => rules v.val) 1).observations (bank g)).isSome
      then (1:R) else 0) =
      N.cellTables cell position (guardedTable N rules use) c w args := by
  rw [← CellAddresses.sum_factor N cell c edgeID portID position (guardedTable N rules use) w args]
  exact Finset.sum_congr rfl fun g _ => oneCopy_product N cell c siteID edgeID portID rules
    use g _ (bank g) (hread g) (huse g)

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentCables

/-! # The actual crossing cables in the public fragment stream

A positive cable triple at a sparse ID is read on each of the two passes.
Its relative address is the start of the corresponding supplied word in
that endpoint's cell. The absolute data address uses the cell-bank base
in the current host memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube RoutingISA ParseBatchSort
open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (l : HostScatter.Layout) (mem : ℕ → ℕ)

/-- The four words of a real crossing-end descriptor, at the actual native
base for its receiving cell. -/
noncomputable def actualQuad (side : Bool) (e : N.CrossingEdge cell) : Quad :=
  let c := (endpointCell N cell side e).val
  let start := endpointRow N cell edgeID portID side e
  ⟨c,start,mem (l.cells+2*c+1)+start,N.width e.val⟩

/-- Geometry semantics of the two cable passes on a concrete post-write
memory. Every occupied and vacant sparse ordinal is accounted for. -/
structure CableRows : Prop where
  /-- The loops visit the complete sparse geometry rectangle. -/
  count : l.count = m
  /-- Each real crossing end reads its true ordinal, span and bank pointer. -/
  crossing : ∀ side (e : N.CrossingEdge cell), cable l mem side (edgeID e.val).val =
    if 0 < N.width e.val then some (actualQuad N cell edgeID portID l mem side e) else none
  /-- Internal wires and vacant ordinals contribute no fragment. -/
  unused : ∀ side (i : Fin m), i ∉ Set.range (CableTriples.wireOrd N cell edgeID) →
    cable l mem side i.val = none

variable {s d k w J A : ℕ} (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n} {origin : ℕ} {geo : ℕ → ℕ}

private theorem ordinal_val (c : Fin C) (u : Supplied N cell c) (j : Fin (suppliedWidth N cell c u)) :
    (suppliedOrdinal N cell c edgeID portID u j).val =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u + j.val := by
  dsimp only [suppliedOrdinal,CellSlabs.ordinal,Equiv.ofBijective,Equiv.coe_fn_mk,CellSlabs.start]
  apply congrArg (· + j.val)
  exact Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)

/-- The full typed cable image follows from the exported geometry fields and
preservation of their five cable words per sparse slot through later writes. -/
theorem CableRows.ofImage (rep : Represents N cell aux siteID edgeID portID F x)
    (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (img : Image F old ports x origin geo) (triples : l.cables = origin)
    (ends : l.relative = (bases origin m C J).ends) (count : l.count = m)
    (keep : ∀ a, origin ≤ a → a < origin+5*m → mem a = geo a) :
    CableRows N cell edgeID portID l mem := by
  have col (i : Fin m) (j : Fin 3) :
      mem (l.cables+3*i.val+j.val) = CableTriples.get (CableTriples.row F x i) j := by
    rw [triples,Nat.mul_comm 3,keep _ (by omega) (by have := i.isLt; have := j.isLt; omega)]
    exact img.cable i j
  have off (i : Fin m) (j : Fin 2) :
      mem (l.relative+2*i.val+j.val) =
        value fun b => (SuppliedOffsets.frame F).eval x (.inl (endpoint i j),b) := by
    rw [ends,Nat.mul_comm 2,keep _ (by dsimp [bases]; omega) (by dsimp [bases]; have := i.isLt; have := j.isLt; omega)]
    exact img.endAt i j
  refine ⟨count,?_,?_⟩
  · intro side e
    let i := edgeID e.val
    have raw := CableTriples.row_crossing N cell aux siteID edgeID portID F rep codes e
    change CableTriples.row F x i = _ at raw
    have wid : l.width mem i.val = (CableTriples.row F x i).width := col i 2
    by_cases nz : 0 < N.width e.val
    · rw [ite_eq_left nz]
      rw [ite_eq_right (Nat.ne_of_gt nz)] at raw
      have src : l.cell mem i.val false = (cell (N.src e.val)).val :=
        (col i 0).trans (congrArg (fun z => CableTriples.get z 0) raw)
      have dst : l.cell mem i.val true = (cell (N.dst e.val)).val :=
        (col i 1).trans (congrArg (fun z => CableTriples.get z 1) raw)
      have width : l.width mem i.val = N.width e.val := wid.trans (congrArg Cube.LabelIndex.Cable.width raw)
      have ne : l.cell mem i.val false ≠ l.cell mem i.val true := by
        rw [src,dst]
        exact fun h => e.property (Fin.ext h)
      have atCell : l.cell mem i.val side = (endpointCell N cell side e).val := by cases side; exact src; exact dst
      let z : Fin (N.width e.val) := ⟨0,nz⟩
      have atStart : mem (l.relative+2*i.val+side.toNat) = endpointRow N cell edgeID portID side e := by
        cases side
        · refine (off i 0).trans ?_
          exact Nat.add_right_cancel ((SuppliedOffsets.source_lane N cell aux siteID edgeID portID F rep fit e z).trans
            (ordinal_val N cell edgeID portID _ (.inl ⟨e,.inl rfl⟩) z))
        · refine (off i 1).trans ?_
          exact Nat.add_right_cancel ((SuppliedOffsets.dest_lane N cell aux siteID edgeID portID F rep fit e z).trans
            (ordinal_val N cell edgeID portID _ (.inl ⟨e,.inr rfl⟩) z))
      change cable l mem side i.val = _
      simp only [cable,ne,width,Nat.ne_of_gt nz,false_or,ite_false,HostScatter.Layout.dest,atCell,atStart,actualQuad]
    · have zero : N.width e.val = 0 := Nat.eq_zero_of_not_pos nz
      rw [ite_eq_left zero] at raw
      have h : l.width mem i.val = 0 := wid.trans (congrArg Cube.LabelIndex.Cable.width raw)
      change cable l mem side i.val = _
      simp [cable,h,nz]
  · intro side i empty
    have h := CableTriples.row_unused N cell aux siteID edgeID portID F rep codes i empty
    have zero : l.width mem i.val = 0 := (col i 2).trans (congrArg (fun z => CableTriples.get z 2) h)
    simp [cable,zero]

variable {N cell edgeID portID l mem}
variable (rows : CableRows N cell edgeID portID l mem)

include rows

/-- In the bounded loop a positive fragment is equivalent to one genuine
crossing cable at that sparse ID, with its exact supplied data pointer. -/
theorem cable_some_iff {i : ℕ} (hi : i < l.count) (side : Bool) (q : Quad) :
    cable l mem side i = some q ↔ ∃ e : N.CrossingEdge cell,
      (edgeID e.val).val = i ∧ 0 < N.width e.val ∧ q = actualQuad N cell edgeID portID l mem side e := by
  let j : Fin m := ⟨i,rows.count ▸ hi⟩
  constructor
  · intro found
    by_cases hit : j ∈ Set.range (CableTriples.wireOrd N cell edgeID)
    · obtain ⟨e,he⟩ := hit
      have idEq : (edgeID e.val).val = i := congrArg Fin.val he
      have lookup := rows.crossing side e
      rw [idEq,found] at lookup
      split at lookup <;> rename_i nz
      · exact ⟨e,idEq,nz,Option.some.inj lookup⟩
      · contradiction
    · exact False.elim (by have dead := rows.unused side j hit; change cable l mem side i = none at dead; rw [found] at dead; contradiction)
  · rintro ⟨e,rfl,h,rfl⟩
    rw [rows.crossing,ite_eq_left h]

/-- Every positive physical cable end occurs in its pass, at exactly its
true slab start and current cell-bank base. -/
theorem cablePass_cover (side : Bool) (e : N.CrossingEdge cell) (nz : 0 < N.width e.val) :
    actualQuad N cell edgeID portID l mem side e ∈ (List.range l.count).filterMap (cable l mem side) := by
  apply List.mem_filterMap.mpr
  exact ⟨(edgeID e.val).val,List.mem_range.mpr (rows.count ▸ (edgeID e.val).isLt),
    (rows.crossing side e).trans (ite_eq_left nz)⟩

/-- The selected endpoints are visited in sparse cable order in each pass.
Inside any receiving cell their entire bit intervals are ordered. -/
theorem cablePass_ordered (side : Bool) (c : ℕ) :
    ((List.range l.count).filterMap (cable l mem side)).Pairwise
      (fun a b => a.cell = c → b.cell = c → a.start+a.width ≤ b.start) := by
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro i j hi hj lt a ha b hb ac bc
  obtain ⟨e,ei,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hi) side a).mp ha
  obtain ⟨f,fj,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hj) side b).mp hb
  apply endpointRow_le N cell edgeID portID side side e f (Fin.ext (ac.trans bc.symm))
  exact Nat.add_lt_add_left ((ei.trans_lt lt).trans_eq fj.symm) _

/-- Every source fragment precedes every destination fragment that enters
the same receiving cell, independently of their sparse edge IDs. -/
theorem source_dest_ordered (c : ℕ) {a b : Quad}
    (ha : a ∈ (List.range l.count).filterMap (cable l mem false))
    (hb : b ∈ (List.range l.count).filterMap (cable l mem true))
    (ac : a.cell = c) (bc : b.cell = c) : a.start+a.width ≤ b.start := by
  obtain ⟨i,hi,hi'⟩ := List.mem_filterMap.mp ha
  obtain ⟨j,hj,hj'⟩ := List.mem_filterMap.mp hb
  obtain ⟨e,_,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hi) false a).mp hi'
  obtain ⟨f,_,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hj) true b).mp hj'
  exact endpoint_source_before_dest N cell edgeID portID e f (Fin.ext (ac.trans bc.symm))

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterPhysicalEnds

/-! # Reading the physical crossing bits copied into the host cell banks

The interval scan records the within-bin ordinal of each positive crossing.
The two endpoint cells and the true product labels determine the pair-directory
row. Substituting these actual reads into the host scatter recovers each
corresponding original demand or singleton bit in the supplied cell bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical NativeIntervals HostAddress Crossing Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM

variable {D m n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {il : NativeIntervals.Layout}
variable {before dir mem : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin il.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1)=il.alphabet}

/-- Scalar table shape and resident words as read at the start of the host copy.
The two endpoint columns and the width come from the chooser's processed cable
directory. The ordinal comes from the subsequent native interval scan. -/
structure ResidentRows (l : Layout) (il : NativeIntervals.Layout) (before dir mem : ℕ → ℕ)
    (n d blocks b h K s : ℕ) : Prop where
  count : l.count = il.count
  alphabet : l.alphabet = il.alphabet
  endpoints : ∀ (r : Fin il.count), l.cell mem r.val false = il.src before r.val ∧
    l.cell mem r.val true = il.dst before r.val ∧ l.width mem r.val = il.width before r.val
  labels : ∀ (r : Fin il.count) (side : Bool),
    mem (l.labels+l.cell mem r.val side)=before (il.labels+l.cell mem r.val side)
  ordinals : ∀ (r : Fin il.count), mem (l.ordinals+r.val)=dir (il.ordinals+r.val)
  triples : Padding.TripleWords n d blocks l.pairs mem
  bankShape : l.blocks=blocks ∧ l.bc=h*b ∧ l.bankWidth=bankWidth n b h K s ∧ l.selectorWidth=selectorWidth n K h

private theorem ResidentRows.key {l : Layout} (data : ResidentRows l il before dir mem n d blocks b h K s)
    (r : Fin il.count) : l.key mem r.val=il.key before r.val := by
  rw [Layout.key,NativeIntervals.Layout.key,data.labels r false,data.labels r true,
    (data.endpoints r).1,(data.endpoints r).2.1,data.alphabet]

variable {l : Layout}
variable (data : ResidentRows l il before dir mem n d blocks b h K s)
variable (rows : PhysicalRows N cell il before ord row cells label (productCode n d il.alphabet hz))
variable (img : il.Image before il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

include rows data in
/-- A positive physical crossing has its genuine endpoints and width in the host's
current RAM, including when other sparse rows denote zero-width cables. -/
theorem ResidentRows.crossing (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let k := (row (ord e)).val
    l.cell mem k false = cells (crossSrc N cell e) ∧ l.cell mem k true = cells (crossDst N cell e) ∧
      l.width mem k = N.width e.val := by
  intro k
  obtain cols | empty := rows.cable (ord e)
  · rw [ord.symm_apply_apply] at cols
    exact ⟨(data.endpoints _).1.trans cols.1,(data.endpoints _).2.1.trans cols.2.1,(data.endpoints _).2.2.trans cols.2.2⟩
  · have bad := empty.2
    rw [ord.symm_apply_apply] at bad
    change N.width e.val = 0 at bad
    exact ((Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)) bad).elim

include rows data img in
/-- The true native source pointer of a crossing bit equals the original padded
host slot's endpoint address, for either side and either kind of pair. -/
theorem ResidentRows.source_eq (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) (side : Bool) :
    let q := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    l.source mem (row (ord e)).val side j.val =
      address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
        l.singles (code q.1.1) (code q.1.2) q.2.val side := by
  intro q
  let r := row (ord e)
  have spec := rows.packedSlot img blocks (h*b) cap e j
  change il.key before r.val = pairCode _ q.1 ∧ q.2.val = dir (il.ordinals+r.val)+j.val at spec
  have key : l.key mem r.val=code q.1.1*d^(n+1)+code q.1.2 := by
    rw [data.key r,spec.1]
    change code q.1.1 * il.alphabet + code q.1.2 = _
    rw [← hz]
  have off : mem (l.ordinals+r.val)+j.val=q.2.val := by rw [data.ordinals r,spec.2]
  obtain ⟨kind,first,vertex⟩ := data.triples q.1.1 q.1.2
  obtain ⟨blocksEq,bc,width,sel⟩ := data.bankShape
  change l.source mem r.val side j.val = _
  rw [Layout.source,key,kind,first,vertex,off,blocksEq,bc,width,sel]
  unfold address
  by_cases full : ∀ i < n+1, PairDirectory.digit d (code q.1.1) i ≠ PairDirectory.digit d (code q.1.2) i
  · have yes := (PairDirectory.kind_one_iff ..).mpr full
    simp only [yes,one_ne_zero,ite_false,ite_true,Nat.add_assoc]
  · have no : PairDirectory.kind d (code q.1.1) (code q.1.2) (n+1)=0 := by
      have binary (k : ℕ) : PairDirectory.kind d (code q.1.1) (code q.1.2) k ≤ 1 := by
        induction k with
        | zero => exact le_rfl
        | succ k ih => unfold PairDirectory.kind; split <;> omega
      have neq := mt (PairDirectory.kind_one_iff ..).mp full
      have le := binary (n+1)
      omega
    simp only [no,zero_ne_one,ite_false,ite_true]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedOriginImage

/-! # The routing image at the issued directory's destination -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit

/-- Use the attained routing image at the issued destination after identifying
it with the report directory's destination. All rows, bits and RAM are retained. -/
theorem Image.atIssuedOrigin {s m n C d k w J A issued report : ℕ}
    {σ : Type*} [Fintype σ] {fields : Fields s m n C d k w σ}
    {old : Fin J → Fin s} {ports : Fin A → Fin n} {bits : σ → Bool} {ram : ℕ → ℕ}
    (image : Image fields old ports bits report ram) (same : issued = report) :
    Image fields old ports bits issued ram := by
  subst issued
  exact image

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end
