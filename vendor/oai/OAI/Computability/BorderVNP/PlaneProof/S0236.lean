module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0206
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0173
public import OAI.Computability.BorderVNP.PlaneProof.S0180
public import OAI.Computability.BorderVNP.PlaneProof.S0022
public import OAI.Computability.BorderVNP.PlaneProof.S0198
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0226
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0012

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellEmitSweep

/-! # Native construction of repeated-site scan templates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- A physical per-factor printer, with both the enclosing and the weakened
addresses available. The weakened addresses are used by a prefix-table body
under its one additional lexical counter. -/
abbrev Body {α : Type} (ea : α → List Bool) (body : α → FactorBody) :=
  ∀ {β : Type} (eb : β → List Bool) {source : β → α} {f : β → Factor} {j off i : β → NatExpr},
    Procedure eb ea source → Procedure eb Typed.factor f → Address eb j → Address eb off →
    Address eb i → Address eb (fun x => (j x).weaken) → Address eb (fun x => (off x).weaken) →
    Statement eb (fun x => body (source x) (f x) (j x) (off x) (i x))

private theorem sweep_eq_sequence (body : FactorBody) (bs : List BoxBlock) (start : ℕ) :
    sweep body bs start = sequence (bs.mapIdx (fun i b => b.fragment
      (start + ((bs.take i).map fun z => z.copies*z.factors.length).sum) body)) := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    rw [sweep, List.mapIdx_cons, ih]
    simp [sequence, Nat.add_assoc]

/-- Compile one sparse block by printing a single parameterized template per
stored private factor. Copy multiplicity is a binary loop bound. -/
noncomputable def fragmentStmt {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {body : α → FactorBody} {src : β → α} {blk : β → BoxBlock} {start : β → ℕ}
    (origin : Procedure eb ea src) (box : Procedure eb blockCode blk) (hs : Procedure eb Nat.bits start)
    (emit : Body ea body) : Statement eb (fun x => (blk x).fragment (start x) (body (src x))) := by
  let factors := blockFactors.comp box
  let nf := (Procedure.listLength Typed.factor (.truth [] [])).comp factors
  let base := blockBase.comp box
  let stride := blockStride.comp box
  let copies := blockCopies.comp box
  let R := prodCode eb (prodCode Nat.bits Typed.factor)
  let owner := Procedure.first eb (prodCode Nat.bits Typed.factor)
  let fj := Procedure.second eb (prodCode Nat.bits Typed.factor)
  let ord := (Procedure.first Nat.bits Typed.factor).comp fj
  let fac := (Procedure.second Nat.bits Typed.factor).comp fj
  let ix := constAddr R (.index 0)
  let wk := constAddr R (.index 1)
  let lo := litAddr (base.comp owner)
  let strideAddr := litAddr (stride.comp owner)
  let firstRow := litAddr (hs.comp owner)
  let factorCount := litAddr (nf.comp owner)
  let ordinal := litAddr ord
  let step := emit R (origin.comp owner) fac
    (addAddr (addAddr firstRow (mulAddr ix factorCount)) ordinal)
    (addAddr lo (mulAddr ix strideAddr)) ix
    (addAddr (addAddr firstRow (mulAddr wk factorCount)) ordinal)
    (addAddr lo (mulAddr wk strideAddr))
  exact loopStmt (litAddr copies) (sequenceMapIdx (f := fun x j f => body (src x) f
    (.add (.add (.lit (start x)) (.mul (.index 0) (.lit (blk x).factors.length))) (.lit j))
    (.add (.lit (blk x).base) (.mul (.index 0) (.lit (blk x).stride))) (.index 0)) (.truth [] []) factors step)

/-- Real fixed stack code that serializes all compact box blocks in directory
order. Each starting ordinal is computed from the sizes of the preceding
blocks, with no advice about the current scan position. -/
noncomputable def sweepStmt {α : Type} {ea : α → List Bool} {dir : α → Directory} {body : α → FactorBody}
    (hd : Procedure ea Typed.directory dir) (emit : Body ea body) :
    Statement ea (fun x => sweep (body x) (dir x).blocks 0) := by
  let src := Procedure.first ea (prodCode Nat.bits blockCode)
  let bj := Procedure.second ea (prodCode Nat.bits blockCode)
  let j := (Procedure.first Nat.bits blockCode).comp bj
  let b := (Procedure.second Nat.bits blockCode).comp bj
  let start := getBlockStart.comp ((hd.comp src).pair j)
  let out := sequenceMapIdx (f := fun (x : α) i (block : BoxBlock) =>
    block.fragment ((((dir x).blocks.take i).map (fun z : BoxBlock => z.copies*z.factors.length)).sum) (body x))
    (⟨0,0,0,[]⟩ : BoxBlock) (getBlocks.comp hd) (fragmentStmt src b start emit)
  exact out.congrFun (fun x => by
    simp only []
    rw [sweep_eq_sequence,List.mapIdx_eq_zipIdx_map]
    simp)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalFinish

/-! # The finite checker for a single local subtotal word

The checker receives the prefix-table base, physical offset, occurrence cap, and
addresses of the bits of one reported count. It does not read the rest of the
cell directory. This makes its full polynomial clock depend only on these fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Finish

open ExactQuantumFactoring.BitStackProgram

/-- Prefix base, relocated-data offset, total occurrence count, and the original
little-endian wires of one binary subtotal. -/
abbrev Input := ℕ × ℕ × ℕ × List ℕ

/-- The actual four-field stack encoding of one terminal check. -/
abbrev code := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))

/-- Fixed deterministic printer of the compact native subtotal statement. -/
noncomputable def printer : Statement code (fun x => finishCount x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let base := Procedure.first Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))
  let rest := Procedure.second Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))
  let off := (Procedure.first Nat.bits _).comp rest
  let pair := (Procedure.second Nat.bits (prodCode Nat.bits Typed.naturals)).comp rest
  let cap := (Procedure.first Nat.bits Typed.naturals).comp pair
  let bits := (Procedure.second Nat.bits Typed.naturals).comp pair
  exact finishCountStmt base off cap bits

/-- Gathering the local arguments and invoking the fixed printer emits exactly
the source check, including empty words and every candidate above the bit mask. -/
noncomputable def localStmt {A : Type} {ea : A → List Bool} {base off cap : A → ℕ} {bits : A → List ℕ}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off)
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => finishCount (base x) (off x) (cap x) (bits x)) :=
  (printer.comp (hb.pair (ho.pair (hc.pair hs)))).congrFun (fun _ => rfl)

/-- The word's encoded length is linear in the number of addresses times
their maximum binary length. -/
theorem code_length_le (x : Input) {W B : ℕ} (hw : x.2.2.2.length ≤ W)
    (hb : x.1.bits.length ≤ B) (ho : x.2.1.bits.length ≤ B) (hc : x.2.2.1.bits.length ≤ B)
    (hbits : ∀ i ∈ x.2.2.2, i.bits.length ≤ B) :
    (code x).length+1 ≤ 10*(W+1)*(B+1) := by
  have h := listCode_length_map_bound Nat.bits id x.2.2.2 B hbits
  simp only [List.map_id_fun,id_eq] at h
  have hm := Nat.mul_le_mul_right (2*B+2) hw
  simp only [code,prodCode,pairBits_length,Typed.naturals]
  rw [show 10*(W+1)*(B+1) = 10*(W*(B+1))+10*(B+1) by ring]
  rw [show 2*B+2 = 2*(B+1) by ring,Nat.mul_left_comm _ 2,Nat.mul_left_comm W 2] at hm
  rw [show 2*B+2 = 2*(B+1) by ring,Nat.mul_left_comm _ 2] at h
  omega

/-- Any polynomial bound on the number and binary lengths of one report's
fields yields a polynomial in that same logarithmic scale for the actual local
printer. The constants do not depend on the larger directory. -/
theorem printer_polylog (C j : ℕ) : ∃ A k : ℕ, ∀ (x : Input) (L : ℕ),
    x.2.2.2.length ≤ C*(L+1)^j → x.1.bits.length ≤ C*(L+1)^j →
    x.2.1.bits.length ≤ C*(L+1)^j → x.2.2.1.bits.length ≤ C*(L+1)^j →
    (∀ i ∈ x.2.2.2, i.bits.length ≤ C*(L+1)^j) → printer.meter x ≤ A*(L+1)^k := by
  let d := printer.bound.natDegree+1
  let A := 10*(C+1)^2
  refine ⟨(2*printer.bound.eval 1+2)*A^d, (2*j)*d, fun x L hw hb ho hc hs => ?_⟩
  let R := (L+1)^j
  have hR : 1 ≤ R := Nat.one_le_pow j _ (Nat.succ_pos _)
  have hlen := code_length_le x hw hb ho hc hs
  change _ ≤ 10*(C*R+1)*(C*R+1) at hlen
  have hbnd : C*R+1 ≤ (C+1)*R := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hscale : (code x).length+1 ≤ A*(L+1)^(2*j) := by
    apply hlen.trans
    calc 10*(C*R+1)*(C*R+1) ≤ 10*((C+1)*R)*((C+1)*R) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hbnd) hbnd
         _ = A*(L+1)^(2*j) := by dsimp [A,R]; rw [two_mul,pow_add]; ring
  have h1 : (code x).length+1 ≤ ((code x).length+1)^d := Nat.le_self_pow (by dsimp [d]; omega) _
  have hcost := printer.cost_pow x (show printer.bound.natDegree ≤ d by dsimp [d]; omega)
  have hout := printer.output_length_le_cost x
  simp only [id_eq] at hout
  have htop : printer.meter x ≤ (2*printer.bound.eval 1+2)*((code x).length+1)^d := by
    rw [Nat.add_mul,Nat.mul_assoc]; simp only [Procedure.meter,id_eq]; omega
  apply htop.trans
  have hh := Nat.pow_le_pow_left hscale d
  rw [Nat.mul_pow,← Nat.pow_mul] at hh
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hh

/-- The outer invocation pays only the four source routines and the actual
clock of the fixed printer on the gathered fields. -/
theorem local_meter {A : Type} {ea : A → List Bool} {base off cap : A → ℕ} {bits : A → List ℕ}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off)
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea Typed.naturals bits) (x : A) :
    (localStmt hb ho hc hs).meter x ≤ 10^32*(hb.meter x+ho.meter x+hc.meter x+hs.meter x+
      printer.meter (base x,off x,cap x,bits x)) := by
  have h₁ := Procedure.meter_pair hc hs x
  have h₂ := Procedure.meter_pair ho (hc.pair hs) x
  have h₃ := Procedure.meter_pair hb (ho.pair (hc.pair hs)) x
  apply (Procedure.meter_comp printer (hb.pair (ho.pair (hc.pair hs))) x).trans
  change 6*((hb.pair (ho.pair (hc.pair hs))).meter x+printer.meter (base x,off x,cap x,bits x)) ≤ _
  omega

end CellSparse.Packet.Emit.Finish

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellRecordEmit

/-! # The complete native serializer of public cell wiring guards

The public directory supplies four tagged record payloads. Box references compare
their ID with the real number of stored private box descriptions. Profiles use
their finite histogram to bound the iteration needed to print selector tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

/-- Source encoding for zero pinning. -/
abbrev zeroCode := prodCode Nat.bits (prodCode Nat.bits Typed.port)

/-- Source encoding for range equality. -/
abbrev equalCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))

private noncomputable def zeroPayload : Statement zeroCode (fun x => zeroRow x.1 x.2.1 x.2.2) := by
  let copies := Procedure.first Nat.bits (prodCode Nat.bits Typed.port)
  let rest := Procedure.second Nat.bits (prodCode Nat.bits Typed.port)
  let lanes := (Procedure.first ..).comp rest
  let port := (Procedure.second ..).comp rest
  let addr := portAddr port (constAddr zeroCode (.index 1)) (constAddr zeroCode (.index 0))
  exact loopStmt (litAddr copies) (loopStmt (litAddr lanes) (guardBool (notBool (wireBool addr))))

private noncomputable def equalPayload : Statement equalCode (fun x => equalRow x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let copies := Procedure.first Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let rest := Procedure.second Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let lanes := (Procedure.first ..).comp rest
  let ports := (Procedure.second ..).comp rest
  let a := (Procedure.first ..).comp ports
  let b := (Procedure.second ..).comp ports
  let i := constAddr equalCode (.index 1)
  let k := constAddr equalCode (.index 0)
  let guard := guardBool (equalBool (wireBool (portAddr a i k)) (wireBool (portAddr b i k)))
  exact loopStmt (litAddr copies) (loopStmt (litAddr lanes) guard)

private def isBox : Record → Bool
  | .box .. => true
  | _ => false

private def boxId : Record → ℕ
  | .box i .. => i
  | _ => 0

private noncomputable def getIsBox : Procedure Typed.record boolCode isBox := by
  let tag := Procedure.casesSum (Procedure.constant zeroCode boolCode false)
    (Procedure.casesSum (Procedure.constant equalCode boolCode false)
      (Procedure.casesSum (Procedure.constant refCode boolCode true) (Procedure.constant ProfileData.code boolCode false)))
  exact (tag.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

private noncomputable def getBoxId : Procedure Typed.record Nat.bits boxId := by
  let get := Procedure.casesSum (Procedure.constant zeroCode Nat.bits 0) (Procedure.casesSum
    (Procedure.constant equalCode Nat.bits 0) (Procedure.casesSum (Procedure.first Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits)))
      (Procedure.constant ProfileData.code Nat.bits 0)))
  exact (get.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

private def fieldGuard (r : Record) : Stmt :=
  match r with
  | .box .. => .nil
  | _ => recordGuard [] r.clipProfile

private noncomputable def fieldGuardP : Statement Typed.record fieldGuard := by
  let select := Procedure.casesSum zeroPayload (Procedure.casesSum equalPayload
    (Procedure.casesSum (constStmt refCode .nil) profilePacket))
  exact (select.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

/-- The guard of one record needs only the scalar number of available boxes. -/
def countedGuard (n : ℕ) (r : Record) : Stmt :=
  match r with
  | .box i .. => (Term.lit (decide (i<n))).guard
  | _ => fieldGuard r

/-- The leaf serializer receives only a box count and one physical record. -/
noncomputable def smallGuard : Statement (prodCode Nat.bits Typed.record) (fun x => countedGuard x.1 x.2) := by
  let n := Procedure.first Nat.bits Typed.record
  let row := Procedure.second Nat.bits Typed.record
  let box := guardBool (literalBool (Procedure.binaryLt.comp ((getBoxId.comp row).pair n)))
  let fields := fieldGuardP.comp row
  let pick := Procedure.conditional (getIsBox.comp row) box fields
  exact pick.congrFun (by intro ⟨i,r⟩; cases r <;> rfl)

/-- The isolated leaf uses exactly the same box-presence condition as the original checker. -/
theorem countedGuard_eq (boxes : List (List Factor)) (r : Record) :
    countedGuard boxes.length r = recordGuard boxes r.clipProfile := by cases r <;> rfl

/-- Count the actual stored boxes once before traversing any public record. -/
noncomputable def getBoxCount : Procedure Typed.directory Nat.bits (fun d => d.boxes.length) :=
  (Procedure.listLength (listCode Typed.factor) []).comp getBoxes

/-- Print one physical wiring guard, looking up the directory extent for the box-ID case. -/
noncomputable def getRecordGuard : Statement (prodCode Typed.directory Typed.record)
    (fun x => recordGuard x.1.boxes x.2.clipProfile) :=
  (smallGuard.comp ((getBoxCount.comp (Procedure.first Typed.directory Typed.record)).pair
    (Procedure.second Typed.directory Typed.record))).congrFun (fun x => congrArg (CellMacro.Generator.serialized 8)
      (countedGuard_eq x.1.boxes x.2))

/-- The fixed, deterministic record translator traverses the public list in its
actual order. It forwards one binary scalar and the current record to each leaf. -/
noncomputable def getRecordGuards : Statement Typed.directory (fun D => D.clipProfiles.recordGuards) := by
  let gather := getBoxCount.pair getRecords
  let rows := (Procedure.listMapWith (f := fun n r => CellMacro.Generator.serialized 8 (countedGuard n r))
    (.box 0 0 0 0) [] smallGuard).comp gather
  exact (Procedure.listJoinWords.comp rows).congrFun (fun x => by
    change (x.records.map (fun r => CellMacro.Generator.serialized 8 (countedGuard x.boxes.length r))).flatten = _
    simp only [countedGuard_eq,Directory.recordGuards,Directory.clipProfiles,serialized_sequence_list,
      List.flatMap_def,List.map_map]
    rfl)

/-- On directories whose profiles come from the crossing construction, the emitted word
is exactly the serialization of the original unmodified record sequence. -/
noncomputable def getValidRecordGuards : Statement (fun D : {d : Directory // d.ProfileWidths} => Typed.directory D.val)
    (fun D => D.val.recordGuards) :=
  (getRecordGuards.precompose Subtype.val).congrFun (fun x => by
    change CellMacro.Generator.serialized 8 x.val.clipProfiles.recordGuards = _
    rw [x.val.clipProfiles_eq x.property])

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeEvalStartup

/-! # Dispatch of the physically initialized evaluator on either common tag

All setup, header and dispatch instructions are deterministic and unsigned. They
consume actual ticks, but no burst words or private choices. The accepted histories
of the whole table are therefore the selected branch histories at the remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0220 (linked_iff withoutAccept noBurst positiveWeight)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The chronological startup and broadcast events before the selected body starts. -/
def dispatchPrefix (f : BroadcastFrame) (mb : Memory w) (pre broadcast : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) := pre ++ (broadcast ++ [branchRead f.dst mb,tick w])

variable (f : BroadcastFrame) (eval : Code)
    {s m pre u mu hs b mb}
    (start : Runs pub mac unitStartup s m pre u mu)
    (header : Runs pub mac readBroadcast u mu hs b mb)
    (stable : f.Stable (readings b))

private def enterStartup
    (x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb) :
    Returns (withStartup eval) pub mac s m := by
  let branch : Runs pub mac (select eval) b mb (dispatchEvents f mb x.val.1) x.val.2.1 x.val.2.2 :=
    (select_iff f eval b mb stable).mpr ⟨_,rfl,x.property⟩
  exact ⟨(pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2),linked_iff.mpr (start.seq (header.seq branch))⟩

/-- Every full evaluator return traverses the uniquely completed prefix, and every
selected-body return extends to the entire actual assembled opcode table. -/
noncomputable def startupReturnEquiv :
    Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb ≃
      Returns (withStartup eval) pub mac s m := by
  refine Equiv.ofBijective (enterStartup f eval start header stable) ⟨?_,?_⟩
  · intro x y h
    have e := congrArg Subtype.val h
    change (pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2) =
      (pre ++ (hs ++ dispatchEvents f mb y.val.1),y.val.2) at e
    obtain ⟨events,state⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (by simpa [dispatchEvents] using events) state)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨b',m',fs,tail,rfl,first,next⟩ := Runs.seq_iff.mp (linked_iff.mp r)
    obtain ⟨rfl,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
    obtain ⟨u',mu',gs,body,rfl,bc,sel⟩ := Runs.seq_iff.mp next
    obtain ⟨rfl,rfl,rfl⟩ := header.unique_of_deterministic (by decide) bc
    obtain ⟨fs,rfl,go⟩ := (select_iff f eval b mb stable).mp sel
    exact ⟨⟨(fs,z,mz),go⟩,rfl⟩

/-- The exact event and post-state projections of the startup equivalence. -/
theorem startupReturnEquiv_val
    (x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb) :
    (startupReturnEquiv f eval start header stable x).val =
      (dispatchPrefix f mb pre hs ++ x.val.1,x.val.2) := by
  change (pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2) = _
  simp [dispatchPrefix,dispatchEvents]

include start header in
/-- The common startup and dispatch contributes unit sign, no bursts, no private
choices, and exactly the lengths of the two traces plus the two selector instructions. -/
theorem dispatchPrefix_effects :
    Within (pre.length+hs.length+2) 0 0 (dispatchPrefix f mb pre hs) ∧
      pathWeight (dispatchPrefix f mb pre hs) = 1 := by
  have a := start.unsigned_events (by decide)
  have h := header.unsigned_events (by decide)
  have la := start.deterministic_cost (by decide)
  have lh := header.deterministic_cost (by decide)
  have ca := noBurst la
  have ch := noBurst lh
  have complete (x : TeamRAM.Event w) (hx : x ∈ dispatchPrefix f mb pre hs) :
      x.action.extra = 0 ∧ x.choices = [] ∧ x.sign = .plus := by
    simp only [dispatchPrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with first | second | rfl | rfl
    · exact ⟨ca x first,a x first⟩
    · exact ⟨ch x second,h x second⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have cost : traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
    simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
    change traceCost pre + (traceCost hs + 2) = _
    omega
  exact ⟨⟨cost.le,fun e he => (complete e he).1.le,fun e he => by rw [(complete e he).2.1]; rfl⟩,
    positiveWeight fun e he => (complete e he).2.2⟩

private theorem within_prefix {pre tail : List (TeamRAM.Event w)} {cost ticks burst clock : ℕ}
    (preBounds : Within cost 0 0 pre) (exactCost : traceCost pre = cost) (fits : cost ≤ ticks) :
    Within ticks burst clock (pre++tail) ↔ Within (ticks-cost) burst clock tail := by
  have total : traceCost (pre++tail) = cost + traceCost tail := by
    rw [← exactCost]; exact RAMBuckets.cost_append ..
  constructor
  · intro x
    refine ⟨?_,fun e he => x.length e (List.mem_append_right _ he),fun e he => x.choices e (List.mem_append_right _ he)⟩
    change traceCost tail ≤ _
    have h : traceCost (pre++tail) ≤ ticks := x.cost
    omega
  · intro x
    refine ⟨?_,fun e he => ?_,fun e he => ?_⟩
    · change traceCost (pre++tail) ≤ _
      have h : traceCost tail ≤ ticks-cost := x.cost
      omega
    · exact (List.mem_append.mp he).elim (fun h => (preBounds.length e h).trans (Nat.zero_le _)) (x.length e)
    · exact (List.mem_append.mp he).elim (fun h => (preBounds.choices e h).trans (Nat.zero_le _)) (x.choices e)

/-- At the real processor-memory initialization, removing the startup prefix gives
exactly the budgeted selected-body paths, including at a cutoff strictly below the
longest body trace. -/
noncomputable def chargedStartupEquiv {L : Layout} (fields : ProcessorFields L)
    (initial : m = processorMemory fields w) (he : eval.withoutAccept = true)
    (ticks burst clock : ℕ) (fits : pre.length+hs.length+2 ≤ ticks) :
    {x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb //
      Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1} ≃
      NativePath (processorMachine (withStartup eval) pub mac s fields) ticks burst clock := by
  subst m
  let E := (startupReturnEquiv f eval start header stable).trans
    (returnAcceptEquiv (withStartup eval) pub mac s (processorMemory fields w) (withoutAccept he))
  apply Equiv.trans _ (boundedAcceptEquiv (withStartup eval) pub mac s fields ticks burst clock)
  apply E.subtypeEquiv
  intro x
  change _ ↔ Within ticks burst clock ((startupReturnEquiv f eval start header stable) x).val.1
  rw [startupReturnEquiv_val]
  apply Iff.symm
  apply within_prefix (dispatchPrefix_effects f start header).1 _ fits
  simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
  change traceCost pre + (traceCost hs + 2) = _
  rw [start.deterministic_cost (by decide),header.deterministic_cost (by decide)]
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSegmentPhysical

/-!
# Public reconstruction for a family of physically placed packs

Following stable endpoint names once yields all four inputs of the moved-row
histogram: exact positive charge, width, the selected oriented type and the
source tile. Padded cables read their own dummy site at both ends and are
inactive irrespective of their saved flag.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D copies q V E k w d : ℕ} {Data : Type*} [Fintype Data]
variable {P : Type} {bits : P → ℕ} {K : Type*}
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- The positive part of the old geometric charge flag. -/
noncomputable def positiveMask {l : ℕ} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (charged : ∀ i, (input i).layout.Edge → Bool) (i : Fin copies) (e : (input i).layout.Edge) : Bool :=
  charged i e && decide (sites i ((input i).layout.src e) ≠ sites i ((input i).layout.dst e))

/-- Width read from the cable record after the shared endpoint join. -/
def widthPin {T : Type*} (i : Fin E) (j : Fin w) : Classified Data T V E k w :=
  .inl (.inr (.inl (.inr (i,.inl j))))

/-- Tile of the joined source endpoint in the public factor ordering. -/
def sourcePin {T : Type*} {l : ℕ} (field : FieldBit (↥S) (Cube D) l → Data)
    (i : Fin E) (j : ProductSlots q l) : Classified Data T V E k w :=
  .inl (pairAt field i (true,.inr (enum j.1,j.2)))

/-- The geometric fields of a reconstructed batch, valid for all occupied
and reserved physical cable names in a common array. -/
structure PhysicalReads {l : ℕ} (hl : 0 < l) (field : FieldBit (↥S) (Cube D) l → Data)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l) (L : Labels B input active sites)
    (rows : (parallelPacks input).layout.Edge ↪ Fin E) (y : Classified Data (↥B.types) V E k w → Bool) : Prop where
  /-- The enable wire agrees with the physical positive charge. -/
  live : ∀ e, y (.inr (rows e,.inl ())) = active e.1 e.2
  /-- An unused padded row has zero charge. -/
  empty : ∀ u, u ∉ Set.range rows → y (.inr (u,.inl ())) = false
  /-- The stored width is the old cable width. -/
  widths : ∀ z : Active input active, ParseBatchSort.value (y ∘ widthPin (rows ⟨z.1,z.2.val⟩)) =
    (input z.1).layout.width z.2.val
  /-- The chosen type belongs to the same joint geometric lift used in the shortening step. -/
  kinds : ∀ z : Active input active, (fun t => y (.inr (rows ⟨z.1,z.2.val⟩,.inr t))) = fun t => decide (t=L.kind z)
  /-- The true source tile of the occupied cable is forwarded in its canonical wire encoding. -/
  sources : ∀ z : Active input active, y ∘ sourcePin enum field (rows ⟨z.1,z.2.val⟩) = productWires l
    (fun j => addressAt l hl ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))

set_option maxHeartbeats 1200000 in
/-- The circuit precedes the choice of physical inputs, layout, field coefficients,
charged subset, placement, and cable widths. The linear number of padded rows is
multiplied only by the per-row table cost and the shared join's polylog overhead. -/
theorem physical_batch (field : FieldBit (↥S) (Cube D) (d+1) → Data)
    {f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types} (row : TypeRow B d f) (fit : V ≤ 2^k) :
    ∃ g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w),
      g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
        (1+E*(f.size+2*Fintype.card B.types+3)) ∧
      ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
        (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
        (valid : ∀ i v, relative d (sites i v) ∈ S) (charged : ∀ i, (input i).layout.Edge → Bool)
        (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
        (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
        PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
        (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
          siteBits (sites v.1 v.2) (valid _ _) j) →
        (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
        (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e))
          (sites i ((input i).layout.dst e)) ≤ 2*h) →
        let active := positiveMask input sites charged
        ∃ L : Labels B input active sites, PhysicalReads B enum (Nat.zero_lt_succ d) field input active sites L rows
          (g.eval x) := by
  obtain ⟨g,gs,read⟩ := batch_frames (w := w) (E := E) field f fit
  refine ⟨g,gs,?_⟩
  intro copies P bits K input sites valid charged site rows dummy x names payload mask short active
  let N := (parallelPacks input).layout
  let pos (v : N.Site) := sites v.1 v.2
  let hc (v : N.Site) := valid v.1 v.2
  let y := (expand Data w fit).eval x
  have hh := read x
  have occupied (e : N.Edge) : y ∘ pairAt field (rows e) = cableBits input sites valid e.1 e.2 :=
    expanded_occupied N site rows dummy pos hc field x fit names payload e
  have empty (i : Fin E) (hi : i ∉ Set.range rows) :
      y ∘ pairAt field i = endpointBits (pos (dummy (Names.rowSlot i))) (pos (dummy (Names.rowSlot i))) (hc _) (hc _) :=
    expanded_unused N site rows dummy pos hc field x fit names payload i hi
  have test (z : Active input active) := z.2.property
  simp only [active,positiveMask,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨L,tags⟩ := labels_of_typeRow B input active sites valid row (fun z => (test z).2)
    (fun z => short _ _ (test z).1)
  refine ⟨L,?_,?_,?_,?_,?_⟩
  · intro e
    rw [hh.2,occupied e,mask e]
    apply Bool.eq_iff_iff.mpr
    rw [markRow_enabled]
    constructor
    · rintro ⟨ch,t,ht⟩
      have hn : sites e.1 ((input e.1).layout.src e.2) ≠ sites e.1 ((input e.1).layout.dst e.2) := by
        intro he
        have hz : f.eval (cableBits input sites valid e.1 e.2) = fun _ => false := by
          have zero (a b : SurfaceHost (Cube D) (d+1)) (ha : relative d a ∈ S) (hb : relative d b ∈ S)
              (eq : a=b) : f.eval (endpointBits a b ha hb) = fun _ => false := by
            subst b
            exact row.1 _ _
          exact zero _ _ _ _ he
        simp [hz] at ht
      simp [active,positiveMask,ch,hn]
    · intro ha
      let z : Active input active := ⟨e.1,e.2,ha⟩
      refine ⟨(test z).1,L.kind z,?_⟩
      exact (congrFun (tags z) (L.kind z)).trans (by simp)
  · intro u hu
    rw [hh.2,empty u hu]
    apply Bool.eq_false_iff.mpr
    intro hLive
    obtain ⟨_,t,ht⟩ := (markRow_enabled _ _ _).mp hLive
    simp [row.1] at ht
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    have hj := PublicEndpoints.join_occupied N site rows dummy fit names e
    have hw (j : Fin w) : g.eval x (widthPin (rows e) j) =
        (PublicEndpoints.join Data w fit).eval (x ∘ Sum.inr) (.inl (.inr (rows e,.inl j))) :=
      (hh.1 _).trans (expand_join fit x _)
    exact (congrArg ParseBatchSort.value (funext hw)).trans hj.2.2
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    funext t
    exact ((hh.2 (rows e) (.inr t)).trans (markRow_tag f _ _ t)).trans
      ((congrFun (congrArg f.eval (occupied e)) t).trans (congrFun (tags z) t))
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    funext j
    exact (hh.1 _).trans (congrFun (occupied e) (true,.inr (enum j.1,j.2)))

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryDenseCodec

/-! # Actual public histogram words on the sorted adaptive layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Packing BankCircuit Shortening Shortening.Adaptive Physical
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Normalized.Program (B := B) e view) {w : ℕ → ℕ}

/-- Every sorted interval allocator can represent its matched block count in its public word. -/
def Fits (w : ℕ → ℕ) : Prop := ∀ i c a, (F.stage i c).matched a < 2^w i.val

/-- Counts measured before stable sorting suffice for the same word room. -/
theorem fits_of_counts (hm : 0 < m) (room : ∀ i c a, SeedIntervals.count
    (raw (fun j => view i.val (c j))).layout (F.stage i c).bin a < 2^w i.val) : F.Fits w := by
  intro i c a
  rw [Stage.matched_eq]
  exact (CombiningStep.blocks_le_donor _ _ _ hm a).trans_lt (room i c _)

/-- An accepted histogram on the sorted physical source names precisely one attained term. -/
noncomputable def indices (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val) :
    {u : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (F.stage i c).matched u} ≃
      (F.system.choose i.val i.isLt c).Index :=
  branches e (F.stage i c).matched (room i c)

/-- The fixed-slot local encoder of the dense-before-cut system. -/
noncomputable def codec (room : F.Fits w) : Codec F.system (Pin I B depth e.count w) where
  word j h c q := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,h⟩).symm
    ((F.indices room ⟨j,h⟩ c).symm q).val
  injective j h c := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,h⟩).symm.injective.comp
    (Subtype.val_injective.comp (F.indices room ⟨j,h⟩ c).symm.injective)

/-- The static encoded count at every seed and identity term is the physical count used
by the selected replacement. This equality drives every successor serializer. -/
theorem word_count (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val)
    (q : (F.system.choose i.val i.isLt c).Index) (a : Seed I B depth i) (t : Fin e.count) :
    (q a).val t = ParseBatchSort.value (fields (e := e) w i ((F.codec room).word i.val i.isLt c q) a t) := by
  let E := F.indices room i c
  let u := E.symm q
  have hq := branches_count e (F.stage i c).matched (room i c) u a t
  change (E u a).val t = _ at hq
  rw [show E u = q from E.apply_symm_apply q] at hq
  let f := fields (e := e) (B := B) (depth := depth) (I := I) w i
  change (q a).val t = ParseBatchSort.value (f (f.symm u.val) a t)
  rwa [f.apply_symm_apply]

/-- The exact image of the public count encoder is the predicate tested by the physical
bank circuit after the disjoint input cable rows are sorted. -/
theorem word_image (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val) (g : Pin I B depth e.count w i.val → Bool) :
    (∃ q, g = (F.codec room).word i.val i.isLt c q) ↔
      Accepted e (F.stage i c).matched (fields (e := e) w i g) := by
  let E := F.indices room i c
  let f := fields (e := e) (B := B) (depth := depth) (I := I) w i
  constructor
  · rintro ⟨q,rfl⟩
    change Accepted e (F.stage i c).matched (f (f.symm (E.symm q).val))
    rw [f.apply_symm_apply]
    exact (E.symm q).property
  · intro h
    let u : {v // Accepted e (F.stage i c).matched v} := ⟨f g,h⟩
    refine ⟨E u,?_⟩
    change g = f.symm (E.symm (E u)).val
    rw [E.symm_apply_apply]
    exact (f.symm_apply_apply g).symm

/-- Local correctness of a checked physical pass is reduced to its real bank guard and
its physical row representation under the matching count values. No equality of layouts
from different interval orders is required. -/
theorem checked_local {W : ℕ → Type} [∀ j, Fintype (W j)] (room : F.Fits w)
    (rep : Represents A W) (steps : Steps k b W (Pin I B depth e.count w))
    (guard : ∀ (i : Fin b) (c : Fin k → A i.val) (y : Fin k → W i.val → Bool)
      (g : Pin I B depth e.count w i.val → Bool), (∀ j, rep i.val (y j) (c j)) →
      ((steps i.val i.isLt).eval (Sum.elim (fun p => y p.1 p.2) g) (.inr ()) = true ↔
        Accepted e (F.stage i c).matched (fields (e := e) w i g)))
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (y : Fin k → W i.val → Bool)
      (g : Pin I B depth e.count w i.val → Bool) (q : (F.stage i c).Index e),
      (∀ j, rep i.val (y j) (c j)) →
      (∀ a t, (q a).val t = ParseBatchSort.value (fields (e := e) w i g a t)) →
      rep (i.val+1) ((steps i.val i.isLt).eval (Sum.elim (fun p => y p.1 p.2) g) ∘ Sum.inl)
        (F.advance i c q)) :
    LocalCorrect (F.codec room) rep steps where
  valid j h c y g hy := (guard ⟨j,h⟩ c y g hy).trans (F.word_image room ⟨j,h⟩ c g).symm
  next j h c y g q hy he := by
    subst g
    exact rows ⟨j,h⟩ c y _ q hy (F.word_count room ⟨j,h⟩ c q)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAssignedPowerBounds

/-! # Box and binary word bounds for the actual assigned parameter powers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResidueIndex
open scoped BigOperators Classical

variable {Gadget : Type*} {teams h k r : ℕ}

/-- The real weighted use bits give the degree bound of the residue chart
for every assigned term, including unrestricted and repeated occurrences. -/
theorem Tally.assigned_degree (t : Tally (Fin teams) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1))) :
    t.exponents.degree ≤ batchDegree teams h r k := by
  simpa only [Tally.exponents,batchDegree,Fintype.card_fin] using exponent_degree_le t.powers

/-- The true parameter shift lies in the chart box on all coordinates. -/
theorem Tally.assigned_shift (t : Tally (Fin teams) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1))) (deg : ℕ) :
    Fits (radius (batchDegree teams h r k) deg) (parameterShift t.exponents) := by
  intro i
  have hl := t.assigned_degree
  cases i with
  | none =>
    change -(radius (batchDegree teams h r k) deg : ℤ) ≤ 0 ∧ 0 ≤ _
    omega
  | some i =>
    have hμ := (Finsupp.le_degree i t.exponents).trans hl
    change -(radius (batchDegree teams h r k) deg : ℤ) ≤ (t.exponents i : ℤ) ∧
      (t.exponents i : ℤ) ≤ radius (batchDegree teams h r k) deg
    unfold radius
    omega

/-- At the source schedule, the full degree, even when all grammar slots
are selected, is bounded by a fixed polynomial in the batch input length. -/
theorem assigned_degree_polynomial (teams r k s : ℕ) (hr : 1 ≤ r)
    (ht : teams ≤ r*(k+1)+1) (hs : s ≤ r*(k+1)+1) :
    batchDegree teams (pairedTableParameters (k+1) s) r k ≤ 288*(r*(k+1)+1)^7 := by
  let M := r*(k+1)+1
  have hM : 0 < M := Nat.succ_pos _
  have hn : k+1 ≤ M := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have hsum : 2*(k+1)+s+1 ≤ 4*M := by change s ≤ M at hs; omega
  have h2 : M^2 ≤ M^5 := Nat.pow_le_pow_right hM (by decide)
  have hh : pairedTableParameters (k+1) s ≤ 72*M^5 := by
    calc
      _ ≤ (2*(k+1)+s+1)*(2*(k+1)) + (k+1)^2*(2*(k+1)+s+1)^3 :=
        pairedTableParameters_le _ _
      _ ≤ (4*M)*(2*M) + M^2*(4*M)^3 :=
        Nat.add_le_add (Nat.mul_le_mul hsum (Nat.mul_le_mul_left 2 hn))
          (Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left hsum _))
      _ = 8*M^2+64*M^5 := by ring
      _ ≤ _ := by omega
  have hinput : r*(2*k+1)+1 ≤ 2*M := by
    dsimp [M]
    nlinarith
  have hw : 2^Nat.clog 2 (r*(2*k+1)+1)-1 ≤ 4*M := by
    have hp : 2^Nat.clog 2 (r*(2*k+1)+1) < 2*(r*(2*k+1)+1) :=
      TeamSorting.padding_lt_twice (Nat.succ_pos _)
    omega
  calc
    _ ≤ (M*(72*M^5))*(4*M) := Nat.mul_le_mul (Nat.mul_le_mul ht hh) hw
    _ = _ := by ring

/-- Each numbered parameter word in the live residue call therefore fits
the same physical word capacity used by the genuine RAM and tally header. -/
theorem Tally.assigned_power_lt {s tally : ℕ}
    (t : Tally (Fin teams) (Fin (pairedTableParameters (k+1) s)) Gadget (Nat.clog 2 (r*(2*k+1)+1)))
    (hr : 1 ≤ r) (ht : teams ≤ r*(k+1)+1) (hs : s ≤ r*(k+1)+1)
    (room : 288*(r*(k+1)+1)^7 < 2^tally) (i : Fin (pairedTableParameters (k+1) s)) :
    t.exponents i < 2^tally :=
  (Finsupp.le_degree i t.exponents).trans_lt
    (t.assigned_degree.trans_lt ((assigned_degree_polynomial teams r k s hr ht hs).trans_lt room))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationJoint

/-! # Whole-pack motions and the actual combined integer populations

At each cover level the single frame below handles any legal vector of
per-pack motion choices and shifts and any widths of the named old cables.
Its output is the true integral `jointBin` population used to allocate pools.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n d w copies : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {M U σ : Type*} [Fintype M] [DecidableEq M] [Fintype U] [Fintype σ]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

variable {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n))

/-- Tags of the disjoint-union network under the chosen whole-pack motions. -/
noncomputable def jointTags : (parallelPacks input).layout.Edge → Option ((Cube D → Deck (d+2*n)) × B.Bin) :=
  jointBin input (B.tag (d := d+2*n) input active L.kind L.lift)
    (fun i => (perm (pick i),word (pick i),shift i))

omit [Fintype M] [DecidableEq M] in
/-- The true joint tag is present precisely on a positive charged input cable. -/
theorem jointTags_mask (e : (parallelPacks input).layout.Edge) :
    (jointTags B perm word input active sites L pick shift e).isSome = active e.1 e.2 :=
  sampledBin_mask _ _ _ _ _ _ _ _ _

variable (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies)

/-- A complete population circuit with the already constructed finite-motion row classifier. -/
noncomputable def jointFrame (f : Frame (M ⊕ (↥B.types ⊕
    (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))) (ProductSlots q (d+2*n) ⊕ B.Bin)) :
    Frame σ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w) :=
  namedRows (I := Cube D) (U := U) (B := B.Bin) (σ := σ) (q := q) (l := d+2*n)
    (r := Nat.clog 2 (Fintype.card B.Bin)) (w := w) enum (fun u => f.subst (Frame.initial (a.dispatch u))) (binCode B.Bin) a.live a.width

set_option maxHeartbeats 1500000 in
/-- Finite-motion dispatch and sparse accumulation give the exact moved
histogram, with one named row per old cable and one query per legal seed. -/
theorem joint_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies),
      ∃ f : Frame σ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w),
        (let v := Fintype.card U + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ 1 + Fintype.card U*(C*(d+1)^p) + (Fintype.card U*r*(2*Fintype.card B.Bin+1) +
           2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) (x : σ → Bool),
          JointReads B enum a input active sites L slot pick shift x hd →
          let bin := jointTags B perm word input active sites L pick shift
          (∀ b, SeedIntervals.count (parallelPacks input).layout bin b < 2^w) → ∀ b,
            value (fun j => f.eval x (b,j)) = SeedIntervals.count (parallelPacks input).layout bin b := by
  obtain ⟨C,p,rows⟩ := PublicMovedBin.activeMotionBin_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies U σ instU instσ a
  obtain ⟨g,hg,sem⟩ := rows d hd
  let row (u : U) : Frame σ (ProductSlots q (d+2*n) ⊕ B.Bin) := g.subst (Frame.initial (a.dispatch u))
  refine ⟨jointFrame B enum a g, ?_, ?_⟩
  · have bound := namedRows_size (l := d+2*n) (q := q) (B := B.Bin) enum row (binCode B.Bin) a.live a.width
    have each (u : U) : (row u).size ≤ C*(d+1)^p := by simpa [row] using hg
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => each u)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at sum
    exact bound.trans (Nat.add_le_add_right (Nat.add_le_add_left sum 1) _)
  · intro P bits K input active sites L slot pick shift x reads bin fits b
    let N := (parallelPacks input).layout
    have mask (e : N.Edge) : (bin e).isSome = active e.1 e.2 :=
      jointTags_mask B perm word input active sites L pick shift e
    refine namedRows_count (l := d+2*n) (q := q) (B := B.Bin) N enum row (binCode B.Bin) a.live a.width bin slot x
      (fun e => (reads.live e).trans (mask e).symm) reads.empty ?_ ?_ fits b
    · intro e c hc
      let z : Active input active := ⟨e.1,e.2,by rw [←mask e,hc]; rfl⟩
      obtain ⟨v,hv,he⟩ := sem input active sites L z (pick z.1) (shift z.1)
      have ec : v = c := Option.some.inj (hv.symm.trans hc)
      subst c
      have source : (Frame.initial (a.dispatch (slot e))).eval x = x ∘ a.dispatch (slot e) :=
        funext (Frame.initial_eval _ _)
      have selected := reads.dispatch_value B enum a input active sites L slot pick shift x z
      change x ∘ a.dispatch (slot e) = _ at selected
      funext j
      rw [show row (slot e) = g.subst (Frame.initial (a.dispatch (slot e))) from rfl,
        Frame.subst_eval,source,selected]
      apply (congrFun he j).trans
      rcases j with j | b
      · rfl
      · by_cases equal : b = v.2 <;> simp [PublicMovedBin.binWires,equal]
    · intro e c hc
      exact reads.widths ⟨e.1,e.2,by rw [← mask e,hc]; rfl⟩

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows

/-! # Moved bin addresses at the original public cable names

The prefix allocator reads the moved address at its stable cable number.
All rows of one pack use the same candidate and translation inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {M U σ : Type*} [Fintype M] [DecidableEq M] [Fintype U] [Fintype σ]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

/-- A batch of chosen-motion addresses, prior to sorting or interval matching.
The address returned on each active edge is its actual sampled bin. -/
theorem jointRows_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies),
      ∃ f : Frame σ (U × (ProductSlots q (d+2*n) ⊕ B.Bin)),
        f.size ≤ 1 + Fintype.card U*(C*(d+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) (x : σ → Bool),
          JointReads B enum a input active sites L slot pick shift x hd → ∀ z : Active input active,
            ∃ b, B.tag input active L.kind L.lift z.1 (perm (pick z.1),word (pick z.1),shift z.1) z.2.val = some b ∧
            ∀ j, f.eval x (slot ⟨z.1,z.2.val⟩,j) = PublicMovedBin.binWires B enum b j := by
  obtain ⟨C,p,rows⟩ := PublicMovedBin.activeMotionBin_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies U σ instU instσ a
  obtain ⟨g,hg,sem⟩ := rows d hd
  let row (u : U) : Frame σ (ProductSlots q (d+2*n) ⊕ B.Bin) := g.subst (Frame.initial (a.dispatch u))
  obtain ⟨all,hall,he⟩ := exists_parallelFrames row
  refine ⟨all.select (fun uj => ⟨uj.1,uj.2⟩),?_,?_⟩
  · have h (u : U) : (row u).size ≤ C*(d+1)^p := by simpa [row] using hg
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => h u)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at sum
    simpa only [Frame.select_size] using hall.trans (Nat.add_le_add_left sum 1)
  · intro P bits K input active sites L slot pick shift x reads z
    obtain ⟨b,hb,bit⟩ := sem input active sites L z (pick z.1) (shift z.1)
    refine ⟨b,hb,fun j => ?_⟩
    let u := slot ⟨z.1,z.2.val⟩
    have source : (Frame.initial (a.dispatch u)).eval x = x ∘ a.dispatch u := funext (Frame.initial_eval _ _)
    simp only [Frame.select_eval,he,row,Frame.subst_eval]
    rw [source,reads.dispatch_value B enum a input active sites L slot pick shift x z]
    exact congrFun bit j

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end
