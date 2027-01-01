module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0221
public import OAI.Computability.BorderVNP.PlaneProof.S0213
public import OAI.Computability.BorderVNP.PlaneProof.S0110
public import OAI.Computability.BorderVNP.PlaneProof.S0189
public import OAI.Computability.BorderVNP.PlaneProof.S0119
public import OAI.Computability.BorderVNP.PlaneProof.S0184
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0193
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0181
public import OAI.Computability.BorderVNP.PlaneProof.S0211
public import OAI.Computability.BorderVNP.PlaneProof.S0222
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0123
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0133
public import OAI.Computability.BorderVNP.PlaneProof.S0159

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellReportedWordEmit

/-! # Physical emission of a reported binary subtotal check

The bit at an ordinal is compared to that ordinal of the candidate count.
A unary field width already encodes the all-ones binary mask for that width,
including the empty encoding at width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Obtain the current ordinal and its original list element together with the source input. -/
noncomputable def withIndexedEntry (b : β) {items : α → List β} (hl : Procedure ea (listCode eb) items) :
    Procedure (prodCode ea Nat.bits) (prodCode ea (prodCode Nat.bits eb))
      (fun x => (x.1,x.2,((items x.1).drop x.2).headD b)) := by
  let arg := Procedure.first ea Nat.bits
  let i := Procedure.second ea Nat.bits
  let value := (Procedure.listGet eb b).comp (i.pair (hl.comp arg))
  exact arg.pair (i.pair value)

/-- Compile a conjunction whose operands read both the original list entry and
its binary position. -/
noncomputable def allIdxList (b : β) {items : α → List β} {t : α → ℕ → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea (prodCode Nat.bits eb)) (fun z => t z.1 z.2.1 z.2.2)) :
    Boolean ea (fun x => Term.all ((items x).zipIdx.map fun z => t x z.2 z.1)) := by
  let step := preBool ht (withIndexedEntry b hl)
  let q := allRange (t := fun x i => t x i (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) step
  refine q.congrFun fun x => congrArg (fun ts => CellMacro.Generator.serialized 8 ((Term.all ts).emit x.2)) ?_
  refine (map_range_getD_index (items x.1) b (t x.1)).trans ?_
  rw [List.mapIdx_eq_zipIdx_map]

/-- Emit the equality between the addressed input bit and the indicated bit of the candidate. -/
noncomputable def subtotalLane {off : α → ℕ} {k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hk : Address ea k) :
    Boolean (prodCode ea (prodCode Nat.bits Nat.bits)) (fun z =>
      (Term.wire (.lit (off z.1+z.2.2))).equal (.paramBit (k z.1) (.lit z.2.1))) := by
  let env := Procedure.first ea (prodCode Nat.bits Nat.bits)
  let data := Procedure.second ea (prodCode Nat.bits Nat.bits)
  let i := (Procedure.first Nat.bits Nat.bits).comp data
  let bit := (Procedure.second Nat.bits Nat.bits).comp data
  let lhs := wireBool (litAddr (Procedure.binaryAdd.comp ((ho.comp env).pair bit)))
  let rhs := paramBool (preAddr hk env) (litAddr i)
  exact equalBool lhs rhs

/-- Print the exact generator that tests every supplied bit of a subtotal. -/
noncomputable def digitChecksBool {off : α → ℕ} {bits : α → List ℕ} {k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hs : Procedure ea (listCode Nat.bits) bits) (hk : Address ea k) :
    Boolean ea (fun x => digitChecks (off x) (bits x) (k x)) := by
  exact allIdxList (t := fun x i p => (Term.wire (.lit (off x+p))).equal (.paramBit (k x) (.lit i)))
    0 hs (subtotalLane ho hk)

private theorem mask_bits (n : ℕ) : (2^n-1).bits = unaryCode n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2^(n+1)-1 = Nat.bit true (2^n-1) := by
      have hp : 0 < 2^n := pow_pos (by decide) _
      rw [pow_succ, Nat.bit_true]
      dsimp only
      omega
    rw [h, Nat.bits_append_bit _ true (by simp), ih]
    rfl

private noncomputable def fieldLimit {cap : α → ℕ} {bits : α → List ℕ}
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea (listCode Nat.bits) bits) :
    Procedure ea Nat.bits (fun x => min (cap x) (2^(bits x).length-1)) := by
  let width := (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp hs
  let mask : Procedure ea Nat.bits (fun x => 2^(bits x).length-1) := width.result (fun x => (mask_bits _).symm)
  exact (Procedure.conditional (Procedure.binaryLe.comp (hc.pair mask)) hc mask).congrFun
    (fun x => by dsimp only [Function.comp_apply]; simp only [decide_eq_true_eq, min_def])

/-- Serialize the candidate loop, bounded binary subtotal guard, and the branch
rejecting an active flag for an out-of-range candidate. -/
noncomputable def finishCountStmt {base off cap : α → ℕ} {bits : α → List ℕ}
    (hBase : Procedure ea Nat.bits base) (hOff : Procedure ea Nat.bits off)
    (hCap : Procedure ea Nat.bits cap) (hBits : Procedure ea (listCode Nat.bits) bits) :
    Statement ea (fun x => finishCount (base x) (off x) (cap x) (bits x)) := by
  let k := constAddr ea (.index 0)
  let flag := prefixFlag hBase hCap (litAddr hCap) k
  let digits := digitChecksBool hOff hBits k
  let test := subAddr k (litAddr (fieldLimit hCap hBits))
  exact loopStmt (litAddr (prefixSucc hCap)) (ifEqStmt test (constAddr ea (.lit 0))
    (guardBool (impliesBool flag digits)) (guardBool (notBool flag)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileEmit

/-! # Complete native profile-record descriptor emission

The public record is represented by the five typed fields after its three tag
bits. Each static histogram entry and route is visited exactly once while
constructing the compact private generator input. Iterations over copies,
candidate counts and lanes belong to the emitted commands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Emit the complete locally scoped profile checker from its dynamic physical fields. -/
noncomputable def profileProgram {c w : α → ℕ} {p : α → Port} {h : α → List ℕ} {rs : α → List Route}
    (hc : Procedure ea Nat.bits c) (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (hh : Procedure ea Typed.naturals h) (hr : Procedure ea (listCode Typed.route) rs) :
    Statement ea (fun x => profileRow (c x) (p x) (w x) (h x) (rs x)) := by
  let n := (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp hh
  let nbin := Procedure.unaryToBits.comp n
  let size := profileAux hc nbin
  let range := profileRange size hc hp hw n
  let zero := Procedure.constant ea Nat.bits 0
  let ctx := Procedure.first ea (prodCode Nat.bits Nat.bits)
  let pair := Procedure.second ea (prodCode Nat.bits Nat.bits)
  let idx := (Procedure.first ..).comp pair
  let adv := (Procedure.second ..).comp pair
  let term := profileTerm (zero.comp ctx) (size.comp ctx) (hc.comp ctx) (hp.comp ctx) (hw.comp ctx) idx adv
  let terms := sequenceMapIdx (f := fun x t a => Profile.termGen 0 (Profile.auxSize (c x) (h x).length)
    (c x) (p x) (w x) t a) 0 hh term
  let ctx' := Procedure.first ea Typed.route
  let route := profileRoute (zero.comp ctx') (size.comp ctx') (hc.comp ctx') (hp.comp ctx')
    (hw.comp ctx') (nbin.comp ctx') (Procedure.second ea Typed.route)
  let routes := sequenceMap (f := fun x r => Profile.routeGen 0 (Profile.auxSize (c x) (h x).length)
    (c x) (p x) (w x) (h x).length r) (⟨0,0,⟨0,0,0⟩,⟨0,0,0⟩⟩ : Route) hr route
  exact scopedFlags size (seqStmt range (seqStmt terms routes))

/-- On the ordinary binary packet encoding the emitted width is clipped to the available
histogram length; all genuine crossing profiles satisfy this bound. -/
noncomputable def profilePacket : Statement ProfileData.code (fun x =>
    profileRow x.1 x.2.1 (min x.2.2.2.1.length x.2.2.1) x.2.2.2.1 x.2.2.2.2) := by
  let p := Procedure.identity ProfileData.code
  exact profileProgram (ProfileData.copies p) (ProfileData.selector p) (ProfileData.clippedWidth p)
    (ProfileData.histogram p) (ProfileData.routes p)

/-- For all well-formed source widths, the output is the exact serialization of the
original public profile record guard. No further public padding bits are required. -/
noncomputable def profileRecord {d : α → ProfileData.Data} (hd : Procedure ea ProfileData.code d)
    (boxes : α → List (List Factor)) (hw : ∀ x, (d x).2.2.1 ≤ (d x).2.2.2.1.length) :
    Statement ea (fun x => recordGuard (boxes x)
      (.profile (d x).1 (d x).2.1 (d x).2.2.1 (d x).2.2.2.1 (d x).2.2.2.2)) :=
  (profilePacket.comp hd).congrFun (fun x => by
    change CellMacro.Generator.serialized 8 (profileRow _ _ (min _ _) _ _) = _
    rw [min_eq_right (hw x)]
    rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelProducerClock

/-! # Counting all source slots, including holes, in the public label clock

The terminal internal cable array contains the reserved bands and bank templates at
every shortening step. The exterior layout reserves up to four intervals per original
team/site pair. Deliveries are the compacted nonempty candidates. The cost uses the
original grid size even when many terminal cells are empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open Crossing Shortening Shortening.PublicCapacity Packing TeamScales Filter

/-- A repeated directed Cayley grid uses a single public edge slot per neighbor
and site. Copy multiplicity enlarges widths inside these slots. -/
def gridShape (sites directions : ℕ) : Shape := ⟨sites,sites*directions⟩

/-- Exact site and cable rectangle sizes for the actual initial repeated host. -/
theorem gridShape_physical {D n : ℕ} {P G J : Type} [Group G] [Fintype G] [Fintype J]
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
    (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G) (bits : P → ℕ)
    (slots : ℕ) (room : n ≤ slots) (s h b : ℕ) :
    let N := (GridPlacement.publicGridSlots position step input order bits slots room s h).repeatGrid b
    gridShape (Fintype.card G) (Fintype.card J) = ⟨Fintype.card N.Site,Fintype.card N.Edge⟩ := by
  change gridShape (Fintype.card G) (Fintype.card J) = Shape.mk (Fintype.card G) (Fintype.card (G×J))
  simp [gridShape,Fintype.card_prod]

/-- Static public descriptors of one full producer configuration. The count is in
terms of initial tiles, not the number of occupied terminal cells. -/
theorem producer_count {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (fan rounds extra dirs bins T V : ℕ) (hf : 1 ≤ fan) (seeds : ℕ → ℕ → ℕ)
    (seed : ∀ t j, seeds t j ≤ V*bins) (d : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (hb : 0 < d.block) (fields : d.fields ≤ 2) (room : d.processors*d.literal ≤ d.sites*d.block)
    (sites : d.processors ≤ d.sites) (entries : d.entries ≤ d.teams*d.sites) (grid : d.sites = V)
    (l : Layout) (cells : l.cells ≤ V) (ext : ℕ) (extBound : ext ≤ 4*d.teams*V)
    (cableRows : l.cableCount ≤ (epochRows e fan rounds extra seeds (gridShape V dirs) T).edges + ext)
    (del : l.deliveryCount = (d.directory pp lp).length) :
    let M := max ((epochFactor e fan rounds extra bins)^T) d.teams
    1+l.cells+l.cableCount+l.deliveryCount ≤ (dirs+16)*(V+1)*(M+1) := by
  intro M
  have hi := epochRows_le e hf rounds extra V bins seeds seed (gridShape V dirs) T
  have dat := (d.directory_length_le pp lp).trans (d.candidates_le hb fields room sites entries)
  rw [grid,← del] at dat
  let G := epochFactor e fan rounds extra bins
  have gM : G^T ≤ M := le_max_left ..
  have dM : d.teams ≤ M := le_max_right ..
  have hV : (gridShape V dirs).volume V ≤ (dirs+3)*(V+1) := by
    dsimp [gridShape,Shape.volume]; nlinarith
  have edges : (epochRows e fan rounds extra seeds (gridShape V dirs) T).edges ≤ M*((dirs+3)*(V+1)) :=
    (show _ ≤ (epochRows e fan rounds extra seeds (gridShape V dirs) T).volume V by
      unfold Shape.volume; omega).trans (hi.trans (Nat.mul_le_mul gM hV))
  have traffic : d.teams*V ≤ M*V := Nat.mul_le_mul_right V dM
  have all : 1+l.cells+l.cableCount+l.deliveryCount ≤ 1+V+M*((dirs+3)*(V+1))+12*(M*V) := by
    rw [Nat.mul_assoc 4] at extBound
    omega
  apply all.trans
  nlinarith only [Nat.zero_le M,Nat.zero_le V,Nat.zero_le dirs,Nat.zero_le (dirs*V)]

/-- A clock with global rectangle count charged against the *initial* grid,
allowing for compacted or vacant terminal cells. -/
theorem directoryTicks_le_initial (l : Layout) (m : ℕ → ℕ) (z B V M : ℕ) (hz : l.labels = z+1)
    (h : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1)) :
    directoryTicks l z m ≤ MeanChoice.scanEnvelope (600*B) V M l.labels := by
  apply (directoryTicks_le l m z hz).trans
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 600 h)
    (Nat.pow_le_pow_right (show 0 < l.labels+1 by omega) (show 3 ≤ 6 by decide))
  simpa only [MeanChoice.scanEnvelope,Nat.mul_assoc] using hh

/-- The maximal fixed-slot multiplicity per original tile obeys the sparse
power bound, for both shortening templates and exterior team copies. -/
theorem multiplicity_le {α τ : ℝ} {G K n : ℕ} (hn : 1 ≤ n) (hτ : 0 ≤ τ)
    (hα : α ≤ 1/1000) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ((max (G^epochs τ n) (teams α τ K n) : ℕ) : ℝ) ≤ (n:ℝ)^(1/100 : ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := epoch_growth_le (show 1 ≤ (G:ℝ) by exact_mod_cast hG) hn hτ growth
  have k := teams_le hK hn hτ fan
  rw [Nat.cast_max]
  apply max_le
  · exact_mod_cast g.trans (Real.rpow_le_rpow_of_exponent_le hn' (show α/10 ≤ 1/100 by linarith))
  · exact k.trans (Real.rpow_le_rpow_of_exponent_le hn' (show 2*α ≤ 1/100 by linarith))

/-- The native clock of the rectangular source arrays, even before hole
compaction, is eventually strictly below the public §8.1 clock. -/
theorem eventually_producer_clock {α τ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hα' : α ≤ 1/1000) (hτ : 0 ≤ τ) (G K B : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V z : ℕ) (l : Layout) (m : ℕ → ℕ), 1 ≤ r →
      (V:ℝ) ≤ r*(n:ℝ)^(9/10 : ℝ) → l.labels = labelCount α a n → l.labels = z+1 →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(max (G^epochs τ n) (teams α τ K n)+1) →
      (directoryTicks l z m : ℝ) < r*(n:ℝ)^(95/100 : ℝ) := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small (600*B) 1,eventually_ge_atTop 1] with n clk hn
  intro r V z l m hr hV Z hz h
  have b := directoryTicks_le_initial l m z B V _ hz h
  rw [Z] at b
  have top := clk r V _ hr (by simpa only [Nat.cast_one,one_mul] using hV)
    (multiplicity_le hn hτ hα' hG hK growth fan)
  apply lt_of_le_of_lt _ top
  exact_mod_cast b

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeEvaluate

/-! # Signed path decomposition of the complete native evaluation branch

The first stage guesses the substituted index exactly once. Each such choice starts
the expansion, routing, cell and tally code in the actual resulting memory. The
physical last stage supplies the residue reader's multiplicity on the lead team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction Pins DiagonalResidueRAM
open scoped BigOperators Classical

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Stages between the fresh index guess and the final residue reader, in execution order. -/
def expansionStages (epochs groups arguments occurrences : Code) : List Code :=
  [epochs, Packing.Directory.ISA.program, groups, route, arguments, callOwnedCells, occurrences,
    DiagonalTallyRAM.complete]

private theorem expand_iff (epochs groups arguments occurrences : Code) {s m es t mt} :
    Runs pub mac (evaluate epochs groups arguments occurrences) s m es t mt ↔
      Runs pub mac (.seq preparePins (.seq (.block (expansionStages epochs groups arguments occurrences)) leadEntry))
        s m es t mt := by
  change Runs _ _ (.seq preparePins (.block (expansionStages epochs groups arguments occurrences ++ [leadEntry]))) _ _ _ _ _ ↔ _
  simp only [Runs.seq_iff, Runs.block_append_iff (a := expansionStages epochs groups arguments occurrences)
    (b := [leadEntry]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),Code.block]

/-- A physical residue-reader history has a unique final state and memory. Keeping that
state in a return preserves its trace and integer weight. -/
noncomputable def leadReturnEquiv (s : Bank w) (m : Memory w) : Returns leadEntry pub mac s m ≃ LeadReturns pub mac s m := by
  let f (z : Returns leadEntry pub mac s m) : LeadReturns pub mac s m := ⟨z.val.1,z.val.2.1,z.val.2.2,z.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    have h : a.val.1 = b.val.1 := congrArg Subtype.val he
    obtain ⟨_,hr,hm⟩ := a.property.eq_of_shared_events b.property (congrArg (· ++ []) h)
    exact Subtype.ext (Prod.ext h (Prod.ext hr hm))
  · rintro ⟨es,z,mz,r⟩
    exact ⟨⟨(es,z,mz),r⟩,rfl⟩

/-- The matrix-entry multiplicity in the current, post-tally state. -/
noncomputable def leadMultiplicity (s : Bank w) (m : Memory w) : ℤ :=
  if m (pub 0).val = 0 then (Nat.card (StagedPaths pub mac (leadBank pub s m) m) : ℤ) else 1

/-- Sum of signs of all possible matrix-entry continuations. -/
theorem leadReturn_sum (s : Bank w) (m : Memory w) [Fintype (Returns leadEntry pub mac s m)] :
    (∑ z : Returns leadEntry pub mac s m, pathWeight z.val.1) = leadMultiplicity pub mac s m := by
  let := Fintype.ofEquiv (Returns leadEntry pub mac s m) (leadReturnEquiv pub mac s m)
  calc
    _ = ∑ z : LeadReturns pub mac s m, signedWeight z.val :=
      (leadReturnEquiv pub mac s m).sum_comp (fun z => signedWeight z.val)
    _ = _ := lead_signed pub mac s m

variable (epochs groups arguments occurrences : Code) (s : Bank w) (m : Memory w)

/-- The contiguous native table handling all expansion, cell and tally stages. -/
abbrev expansionBody := Code.block (expansionStages epochs groups arguments occurrences)

/-- Joining a genuine initial pin guess, all middle-stage returns and a real residue
continuation is a bijection preserving the entire chronological history. -/
noncomputable def evaluateReturnEquiv {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m) :
    (Σ b : Fin k → Bool,
      Σ x : Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2,
      Returns leadEntry pub mac x.val.2.1 x.val.2.2) ≃
    Returns (evaluate epochs groups arguments occurrences) pub mac s m := by
  let mid := expansionBody epochs groups arguments occurrences
  let eqv : Returns (.seq preparePins (.seq mid leadEntry)) pub mac s m ≃
      Returns (evaluate epochs groups arguments occurrences) pub mac s m :=
    Equiv.subtypeEquivRight (fun _ => (expand_iff pub mac epochs groups arguments occurrences).symm)
  exact (Equiv.sigmaCongrRight fun b => seqReturnEquiv mid leadEntry pub mac (pins b).val.2.1 (pins b).val.2.2).trans
    ((Equiv.sigmaCongrLeft (β := fun z : Returns preparePins pub mac s m =>
      Returns (.seq mid leadEntry) pub mac z.val.2.1 z.val.2.2) pins).trans
    ((seqReturnEquiv preparePins (.seq mid leadEntry) pub mac s m).trans eqv))

/-- The event history preserves the fresh guess and all expansion and residue traces. -/
theorem evaluateReturnEquiv_events {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    (b : Fin k → Bool)
    (x : Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2)
    (y : Returns leadEntry pub mac x.val.2.1 x.val.2.2) :
    ((evaluateReturnEquiv pub mac epochs groups arguments occurrences s m pins) ⟨b,x,y⟩).val.1 =
      (pins b).val.1 ++ (x.val.1 ++ y.val.1) := rfl

/-- The full evaluation path sum, including arbitrary private outcomes in the middle
of the program, factors into one term per fresh index and one per expansion return.
The lead-team factor uses the actual staged residue memory at the end of that return. -/
theorem evaluate_sum {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    [Fintype (Returns (evaluate epochs groups arguments occurrences) pub mac s m)]
    [∀ b : Fin k → Bool, Fintype (Returns (expansionBody epochs groups arguments occurrences)
      pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ (b : Fin k → Bool) (x : Returns (expansionBody epochs groups arguments occurrences)
      pub mac (pins b).val.2.1 (pins b).val.2.2), Fintype (Returns leadEntry pub mac x.val.2.1 x.val.2.2)] :
    (∑ z : Returns (evaluate epochs groups arguments occurrences) pub mac s m, pathWeight z.val.1) =
      ∑ b : Fin k → Bool, ∑ x : Returns (expansionBody epochs groups arguments occurrences)
        pub mac (pins b).val.2.1 (pins b).val.2.2, pathWeight x.val.1 * leadMultiplicity pub mac x.val.2.1 x.val.2.2 := by
  let e := evaluateReturnEquiv pub mac epochs groups arguments occurrences s m pins
  rw [← e.sum_comp (fun z => pathWeight z.val.1),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [← leadReturn_sum pub mac,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have one : pathWeight (pins b).val.1 = 1 := by
    apply List.prod_eq_one
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    simp [(preparePins_positive (pins b).property) a ha,TeamRAM.Sign.value]
  change pathWeight ((evaluateReturnEquiv pub mac epochs groups arguments occurrences s m pins) ⟨b,x,y⟩).val.1 = _
  rw [evaluateReturnEquiv_events]
  simp only [pathWeight,List.map_append,List.prod_append] at one ⊢
  rw [one,one_mul]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationInput

/-! # Public operands of the combined moved-bin population

Old rows retain stable cable names. A pack's selected motion and posttranslation
are shared across its rows. Each live cable reads the catalog type selected from
its endpoints, the canonical tile of its source endpoint, and its old width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open scoped Classical

/-- Wire references for moved-row dispatch, after the shared endpoint-table join. -/
structure JointPins (T M U σ : Type*) (q l deep w copies : ℕ) where
  /-- Pack owning a reserved row. -/
  home : U → Fin copies
  /-- Active positive segment bit. -/
  live : U → σ
  /-- Binary width of the named cable. -/
  width : U → Fin w → σ
  /-- One-hot oriented relative segment type. -/
  kind : U → T → σ
  /-- Canonical product tile of the source endpoint. -/
  source : U → ProductSlots q deep → σ
  /-- Candidate motion index, one-hot and shared by its whole pack. -/
  choice : Fin copies → M → σ
  /-- Product deck posttranslation, shared by the same pack. -/
  shift : Fin copies → ProductSlots q l → σ

variable {T M U σ : Type*} {q l deep w copies : ℕ}

/-- The row reads its own type and source, and the move and shift of its pack. -/
def JointPins.dispatch (a : JointPins T M U σ q l deep w copies) (u : U) :
    M ⊕ (T ⊕ (ProductSlots q l ⊕ ProductSlots q deep)) → σ :=
  Sum.elim (a.choice (a.home u)) (Sum.elim (a.kind u) (Sum.elim (a.shift (a.home u)) (a.source u)))

variable {D n d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies)
    {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
    [DecidableEq M] (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n))
    (x : σ → Bool)

/-- Values read by occupied cable slots and the per-copy motion bank. -/
structure JointReads (hd : 1 ≤ d) : Prop where
  /-- The stable name retains the original pack number. -/
  owner : ∀ e, a.home (slot e) = e.1
  /-- A positive charged old cable is a live segment. -/
  live : ∀ e, x (a.live (slot e)) = active e.1 e.2
  /-- Padding is inactive. -/
  empty : ∀ u, u ∉ Set.range slot → x (a.live u) = false
  /-- The active row width is the old cable width. -/
  widths : ∀ z : Active input active, ParseBatchSort.value (x ∘ a.width (slot ⟨z.1,z.2.val⟩)) =
    (input z.1).layout.width z.2.val
  /-- Source and destination were classified jointly by this prepared catalog. -/
  kinds : ∀ z : Active input active, x ∘ a.kind (slot ⟨z.1,z.2.val⟩) = fun t => decide (t=L.kind z)
  /-- The site-table join returns the occupied edge's actual source tile. -/
  sources : ∀ z : Active input active, x ∘ a.source (slot ⟨z.1,z.2.val⟩) = productWires _ (fun j =>
    addressAt _ (by omega) ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))
  /-- Shared one-hot candidate selected for each input pack. -/
  choices : ∀ i, x ∘ a.choice i = fun m => decide (m = pick i)
  /-- Shared final deck translation selected for each input pack. -/
  shifts : ∀ i, x ∘ a.shift i = productWires _ (shift i ∘ enum)

/-- The complete operand word at an active row is the physical row input
of the finite-motion classifier at exactly the motion selected by its owner. -/
theorem JointReads.dispatch_value {hd : 1 ≤ d}
    (reads : JointReads B enum a input active sites L slot pick shift x hd) (z : Active input active) :
    x ∘ a.dispatch (slot ⟨z.1,z.2.val⟩) =
      Sum.elim (fun j => decide (j = pick z.1)) (rowInput (L.kind z) (shift z.1 ∘ enum)
        (fun j => addressAt _ (by omega) ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))) := by
  have ho := reads.owner ⟨z.1,z.2.val⟩
  funext j
  rcases j with j | (j | (j | j))
  · simpa only [Function.comp_apply, JointPins.dispatch, Sum.elim_inl, ho] using congrFun (reads.choices z.1) j
  · exact congrFun (reads.kinds z) j
  · simpa only [Function.comp_apply, JointPins.dispatch, Sum.elim_inr, Sum.elim_inl, ho, rowInput] using
      congrFun (reads.shifts z.1) j
  · exact congrFun (reads.sources z) j

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog

/-! # Preserving a prepared catalog on the physical dense layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Cover Epoch

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost I)} {h : ℝ} {p : PlacedPack D P bits K I d}

/-- Saving the live cable rows preserves catalog membership, the short
segment bound, and the chosen midpoint inequality at every active cable. -/
theorem PlacedAt.dense (hs : PlacedAt S h p) (number : p.pack.layout.Edge ↪ Fin r) :
    PlacedAt S h (p.dense number) where
  sites := hs.sites
  short c hc := by
    obtain ⟨a,rfl⟩ := (Packing.Names.denseSlot p.pack.layout number).surjective c
    rw [(p.dense_marks number a).1] at hc
    rw [(p.dense_endpoints number a).1, (p.dense_endpoints number a).2]
    exact hs.short a hc
  midpoint c hc := by
    obtain ⟨a,rfl⟩ := (Packing.Names.denseSlot p.pack.layout number).surjective c
    have ha := ((p.dense number).active_iff _).mp hc
    rw [(p.dense_marks number a).1, (p.dense_endpoints number a).1, (p.dense_endpoints number a).2] at ha
    rw [(p.dense_marks number a).2, (p.dense_endpoints number a).1, (p.dense_endpoints number a).2]
    exact hs.midpoint a ((p.active_iff a).mpr ha)

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationCandidates

/-! # Finite bank of candidate histograms for one pack

The complete finite motion catalog is evaluated on the same reserved rows.
Candidate planes are wired into the factor order used by the deck selector.
Their total size is linear in rows and actual tiles times a polylogarithmic
factor, with the catalog held fixed before any input dimensions are chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

set_option maxHeartbeats 1500000 in
/-- All finite candidate arrays for one pack before posttranslation. The histogram at the
deck selector's product address is the actual count at the corresponding geometric seed. -/
theorem candidate_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : CandidatePins (↥B.types) U σ q (d+2*n+2*n) w),
      ∃ f : Frame σ (Fin m × B.Bin × (Fin q → Deck (d+2*n)) × Fin w),
        (∀ T : ℕ, Fintype.card U ≤ T → w ≤ Nat.clog 2 (T+1) →
          let V := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ (Fintype.card U+V+1)*A*(Nat.clog 2 (T+V+2)+1)^p) ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (i : Fin copies)
          (slot : (input i).layout.Edge ↪ U) (x : σ → Bool),
          CandidateReads B enum a input active sites L i slot x hd →
          let bin := fun j => candidateTag B input active sites L i (perm j) (word j)
          (∀ j b, SeedIntervals.count (input i).layout (bin j) b < 2^w) →
          ∀ j b (g : Fin q → Deck (d+2*n)),
            value (fun k => f.eval x (j,b,g,k)) =
              SeedIntervals.count (input i).layout (bin j) (g ∘ enum.symm,b) := by
  choose C e all using fun j => candidateRow_frames B enum (perm j) (word j)
  let c := Finset.univ.sup C
  let k := Finset.univ.sup e
  obtain ⟨A,p,hpoly⟩ := jointCost_polylog (Cube D) q (Fintype.card B.Bin) c k
  refine ⟨m*A+1,p,?_⟩
  intro d hd w U σ instU instσ a
  choose f size he using fun j => all j d hd w a
  obtain ⟨batch,hbatch,eval⟩ := exists_parallelFrames f
  let output (j : Fin m × B.Bin × (Fin q → Deck (d+2*n)) × Fin w) :
      Σ _ : Fin m, ((Cube D → Deck (d+2*n)) × B.Bin) × Fin w :=
    Sigma.mk j.1 ((j.2.2.1 ∘ enum.symm,j.2.1),j.2.2.2)
  refine ⟨batch.select output, ?_, ?_⟩
  · intro T hT hw V
    let R := Fintype.card U+V+1
    let W := (Nat.clog 2 (T+V+2)+1)^p
    have each (j : Fin m) : (f j).size ≤ R*A*W := by
      have row := size j
      have factor : C j*(d+1)^(e j) ≤ c*(d+1)^k :=
        Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ j))
          (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ j)))
      apply row.trans
      apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ factor) 1) _)
      exact hpoly d (d+2*n) w (Fintype.card U) T (by omega) hT hw
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    have hR : 1 ≤ R := Nat.le_add_left _ _
    have hW : 1 ≤ W := Nat.one_le_pow _ _ (Nat.le_add_left _ _)
    change batch.size ≤ R*(m*A+1)*W
    calc
      _ ≤ 1 + m*(R*A*W) := hbatch.trans (Nat.add_le_add_left sum 1)
      _ ≤ R*W + m*(R*A*W) := Nat.add_le_add_right (by simpa only [one_mul] using Nat.mul_le_mul hR hW) _
      _ = _ := by ring
  · intro copies P bits K input active sites L i slot x reads bin fits j b g
    simp only [Frame.select_eval,output,eval]
    exact he j input active sites L i slot x reads (fits j) (g ∘ enum.symm,b)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridSlotBounds

/-! # Counting the sites retained in the paper's padded initial slots

A live input occupies just one slot in its public block, and each internal site has a
different position in its internal block. A route adds one fine site per ordered visit.
The one-copy directory therefore has at most the two block capacities plus the public
congestion width many fine factors, independently of how the private routes were chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- The public upper vertex budget and the slot budget bound the actual number of old
sites in every padded block. -/
theorem occupancy_slots {s : ℕ} (hv : Fintype.card N.Site ≤ s) (g : G) :
    (univ.filter fun v => N.slotPlace input inject order slots fit v = g).card ≤
      blockWidth slots (Fintype.card G) + blockWidth s (Fintype.card G) := by
  let addr := (N.slotIndex input inject slots fit).trans
    (initialAddress (Fintype.card_pos (α := G)) slots (Fintype.card N.OtherSite))
  let offset (v : {v : N.Site // N.slotPlace input inject order slots fit v = g}) := (addr v.val).2
  have hi : Function.Injective offset := by
    intro a b he
    exact Subtype.ext (addr.injective (Prod.ext (order.injective (a.property.trans b.property.symm)) he))
  have hcard := Fintype.card_le_of_injective offset hi
  have hOther := (Fintype.card_le_of_injective (fun v : N.OtherSite => v.val) Subtype.val_injective).trans hv
  apply le_trans _ (Nat.add_le_add_left ((gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l hOther) _)
  simp only [Fintype.card_subtype,Fintype.card_sum,Fintype.card_fin] at hcard
  convert! hcard using 2
  simp only [blockWidth,Network.OtherSite,Fintype.card_subtype]


variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹}
variable {place : N.Site → G} {k h : ℕ} (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (r : Routed N place step invStep k h)

/-- The number of fine factors stored in a routed cell is the number of original sites
there plus the exact number of added equality sites along all the ordered walks. -/
theorem routed_site_count (g : G) :
    Fintype.card {v : (N.subdivide (wireRoutes position r)).Site // cell position r v = g} =
      (univ.filter fun v => place v = g).card + ∑ e, (r.walk e).support.count g := by
  rw [Fintype.card_subtype]
  simp only [card_eq_sum_ones,sum_filter]
  erw [Fintype.sum_sum_type]
  congr 1
  erw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  exact WalkLayout.sum_vertex_hits _ (r.walk e) g

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewFourSlotLive

/-! # The live four-slot addresses are exactly the occupied exterior intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

open Finset

variable {R r literal stride link g V : ℕ}

/-- Every positive row decoded at a padded four-slot address is the genuine
ordered interval between its two actual team blocks, and encodes back to
the same address. -/
theorem exists_index_of_live (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) (team : Fin (R+1)) (site : Fin V) (right next : Bool)
    (live : (row R r literal stride link g team.val site.val right next).live = true) :
    ∃ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link,
      index V hg fit room c = (team,site,right,next) := by
  let base := site.val*g
  let x := base + if right then g-1 else 0
  let p := x/stride
  let col := x%stride
  let k := (col-literal)/link
  let A := p*stride+literal+k*link
  let B := p*stride+literal+team.val*link
  let firstRemote := (B+(base-A))/g
  let m := firstRemote+next.toNat
  let cut := bounds A B g link site.val m
  change decide (p<r ∧ literal≤col ∧ k<R ∧ team.val≤k ∧
    (right=false ∨ ¬(A≤base ∧ base<A+link)) ∧ cut.1<cut.2) = true at live
  obtain ⟨hp,hl,hk,ht,hdup,hcut⟩ := of_decide_eq_true live
  let high : Fin (R+1) := ⟨k+1,by omega⟩
  let b : Routing.Block (R+1) := ⟨(team,high),show team.val < k+1 by omega⟩
  let f : Routing.Block (R+1) × Fin r := (b,⟨p,hp⟩)
  have loRank : (fieldRank b false).val = k := by
    change (if high.val < team.val then high.val else high.val-1) = k
    dsimp [high]
    rw [ite_eq_right (by omega)]
  have hiRank : (fieldRank b true).val = team.val := by
    change (if team.val < high.val then team.val else team.val-1) = team.val
    rw [ite_eq_left (show team.val < high.val from b.property)]
  let st := fieldStart (R := R) (r := r) literal stride link
  have hA : st f false = A := by
    change p*stride+literal+(fieldRank b false).val*link = _
    rw [loRank]
  have hB : st f true = B := by
    change p*stride+literal+(fieldRank b true).val*link = _
    rw [hiRank]
  have bitLt : cut.1 < link := hcut.trans_le (Nat.min_le_left _ _)
  let bit : Fin link := ⟨cut.1,bitLt⟩
  have hpair : blockPair st g f bit = (site.val,m) := by
    have h := (mem_bounds_iff (A := A) (B := B) (s := site.val) (t := m) hg bitLt).mp ⟨le_rfl,hcut⟩
    simpa only [blockPair,hA,hB,bit] using Prod.ext h.1 h.2
  let c : Pieces st g link := ⟨f,⟨(site.val,m),mem_image.mpr ⟨bit,mem_univ _,hpair⟩⟩⟩
  have hraw : A ≤ x ∧ x < A+link := mem_decoded (hg.trans_le small) hl
  have hright : rightProbe c = right := by
    change decide (¬(st f false ≤ base ∧ base < st f false+link)) = right
    rw [hA]
    cases right
    · have hx : x = base := by simp [x]
      rw [hx] at hraw
      simp [hraw]
    · have hn : ¬(A≤base ∧ base<A+link) := hdup.resolve_left (by decide)
      simp [hn]
  have hbase : remoteBase c = firstRemote := by
    change (st f true+(site.val*g-st f false))/g = _
    rw [hA,hB]
  have hnext : nextBlock c = next := by
    change decide (m ≠ remoteBase c) = next
    rw [hbase]
    cases next <;> simp [m]
  refine ⟨c,?_⟩
  change (team,site,rightProbe c,nextBlock c) = _
  rw [hright,hnext]

/-- The four-slot reader's live flag recognizes exactly the image of the injective
address map of occupied intervals. -/
theorem row_live_iff (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) (x : Fin (R+1) × Fin V × (Bool × Bool)) :
    (row R r literal stride link g x.1.val x.2.1.val x.2.2.1 x.2.2.2).live = true ↔
      ∃ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link, index V hg fit room c = x := by
  constructor
  · exact exists_index_of_live hg small fit room x.1 x.2.1 x.2.2.1 x.2.2.2
  · rintro ⟨c,rfl⟩
    exact congrArg Row.live (row_index c hg small fit)

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankVerified

/-! # Verified physical seed-bank packet stage

The Boolean circuit is chosen before the current pack, the input bits, the
histogram branch, or the local table contents. Every represented branch of
the real combining step produces the expected tagged words under a common
tile bound. All address arithmetic is discharged by a single binary-width
inequality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open CellAddressCircuit CellAddressPhysical CellAddresses ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- One explicit binary width covering both table-addressing and expression evaluation. -/
noncomputable def packetWidth (M U : ℕ) : ℕ :=
  Nat.clog 2 (addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) + 1)

/-- The chosen width includes the carry bit even at exact powers of two. -/
theorem packetWidth_room (M U : ℕ) :
    addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) < 2^(packetWidth e first M U) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- The same program verifies all physical inputs, emitting the exact flat records at
every origin, terminal, and repeated paid-table site. A cell layout includes only
the represented internal wires, supplied ports, and actual staged site slots.
The box lists may contain private one-copy tables. Only their counts enter the
public prefix scan. -/
theorem physical_pipeline [NeZero D] (hm : 0 < m) {S : Type} [Fintype S]
    {n s k u C d h w : ℕ} (seed : S ↪ Fin n) {τ σ : Type*} [Fintype τ] [Fintype σ]
    (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w τ)
    (boxCount : Fin (siteCapacity e s n) → Fin w → τ) (countPin : S × Option (Fin e.count) × Fin w → τ)
    (prior : Frame σ τ) (valid : τ) :
    ∃ f : Frame σ ((S × Output e first × Fin w) ⊕ Unit),
      f.size ≤ prior.size + (CellAddressViews.frame F).size +
        (2+2*(siteCapacity e s n+1)*BankBoxOrdinal.laneCost (Nat.clog 2 (siteCapacity e s n)) h w) +
        4 + Fintype.card S * ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      (∀ x, f.eval x (.inr ()) = prior.eval x valid) ∧
      ∀ {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
        (q : Counts e p bin perm) (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
        (portID : P ↪ Fin u) (x : σ → Bool),
        let L := (output e p bin perm positive first q).layout
        let publicBits := prior.eval x
        ∀ (cell : L.Site → Fin C) (aux : L.Site → ℕ) (oldHist oldPayload : p.layout.Site → ℕ)
          (M U : ℕ) {α : Type*} (boxes : Fin (siteCapacity e s n) → List α),
          Represents L cell aux (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed)
            portID F publicBits →
          (∀ a i, value (fun j => publicBits (countPin (a,i,j))) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          (∀ v, value (publicBits ∘ boxCount v) = (boxes v).length) →
          (∀ c, (BankBoxOrdinal.table (fun v => value (publicBits ∘ F.owner v)) boxes c).length ≤ U) →
          (∀ c, guessedSize L cell c + siteSize L cell c aux + suppliedSize L cell c ≤ U) →
          (∀ c, localRecords L true (Sum.elim oldHist (fun _ => 0))
            (Sum.elim oldPayload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) < 2^w →
          ∀ a (z : Output e first),
            value (fun j => f.eval x (.inl (a,z,j))) =
              (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first
                (directoryRaw e seed s k F boxCount countPin publicBits a) z.1))[z.2.val]?.getD 0 := by
  obtain ⟨f,hsize,hvalid,hwords⟩ := pipeline e seed s k F boxCount countPin first prior valid
  refine ⟨f,hsize,hvalid,?_⟩
  intro P _ bits p bin perm positive q oldSite oldEdge portID x L publicBits cell aux oldHist oldPayload
    M U α boxes hrep hcount hbox htotal hcell hcap hroom a z
  let raw := directoryRaw e seed s k F boxCount countPin publicBits a
  have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
  have hU : U < 2^w := (le_max_right (BankCharges.bound e*M) U).trans_lt
    ((Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hpos) |>.trans hroom)
  have hboxsum c : (∑ v, if value (publicBits ∘ F.owner v) = c then value (publicBits ∘ boxCount v) else 0) ≤ U := by
    simpa only [hbox,BankBoxOrdinal.table_length] using htotal c
  have hloc := raw_location_le e p bin perm positive first q oldSite oldEdge seed portID cell aux F boxCount countPin
    hrep U hU hcell hboxsum a
  have counts (i : Option (Fin e.count)) : raw (.inl i) = i.elim (blocks p.layout bin perm m a) (q a).val := by
    simpa [raw,directoryRaw,rawWord] using hcount a i
  obtain ⟨hf,hz⟩ := fits_physical e first p bin perm positive q hm cell oldHist oldPayload M hcap a raw counts hloc hroom
  exact hwords x a hf z (hz z)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketFieldMonotone

/-! # Separate scalar bounds for local wire addresses and global gadget identifiers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The original factor's gadget IDs are compared as binary words. -/
def Factor.IDBound (f : Factor) (U : ℕ) : Prop :=
  match f with
  | .gadget _ ids => ∀ i ∈ ids, i ≤ U
  | _ => True

theorem Packet.factorFields_iff (f : Factor) (U : ℕ) :
    Packet.FactorFields f U ↔ f.FieldBound U ∧ f.IDBound U := Iff.rfl

theorem Factor.FieldBound.mono {f : Factor} {V U : ℕ} (hf : f.FieldBound V) (h : V ≤ U) :
    f.FieldBound U := by
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs =>
    obtain ⟨⟨a,b⟩,c⟩ := hf
    exact ⟨⟨a.trans h,b.trans h⟩,fun i hi => (c i hi).trans h⟩
  | unary w p => obtain ⟨_,a,b,c,d⟩ := hf; exact ⟨trivial,a.trans h,b.trans h,c.trans h,d.trans h⟩

theorem Factor.IDBound.mono {f : Factor} {V U : ℕ} (hf : f.IDBound V) (h : V ≤ U) : f.IDBound U := by
  cases f with
  | gadget ws ids => exact fun i hi => (hf i hi).trans h
  | _ => trivial

private theorem port_mono {p : Port} {V U : ℕ} (a : Profile.PortBound V p) (h : V ≤ U) :
    Profile.PortBound U p := ⟨a.1.trans h,a.2.1.trans h,a.2.2.trans h⟩

theorem Record.GuardBound.mono {r : Record} {V U : ℕ} (hr : r.GuardBound V) (h : V ≤ U) : r.GuardBound U := by
  cases r with
  | box => trivial
  | zero => exact ⟨hr.1.trans h,hr.2.1.trans h,port_mono hr.2.2 h⟩
  | equal => exact ⟨hr.1.trans h,hr.2.1.trans h,port_mono hr.2.2.1 h,port_mono hr.2.2.2 h⟩
  | profile =>
    obtain ⟨c,w,hist,rs,s,hroute⟩ := hr
    refine ⟨c.trans h,w.trans h,hist.trans h,rs.trans h,port_mono s h,fun r hmem => ?_⟩
    obtain ⟨t,l,a,b⟩ := hroute r hmem
    exact ⟨t.trans h,l.trans h,port_mono a h,port_mono b h⟩

theorem Packet.RecordFields.mono {r : Record} {V U : ℕ} (hr : Packet.RecordFields r V) (h : V ≤ U) :
    Packet.RecordFields r U := by
  refine ⟨hr.1.mono h,?_⟩
  cases r with
  | box => obtain ⟨a,b,c,d⟩ := hr.2; exact ⟨a.trans h,b.trans h,c.trans h,d.trans h⟩
  | profile => exact fun i hi => (hr.2 i hi).trans h
  | _ => trivial

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteScalarBurst

/-! # The scalar-power private call on a real word burst

The return is taken from an actual TeamOpcode event and its consumed choice
list. Its little-endian arguments are exactly the scalar subtotal bits used
by the cell's guard. Padding to the last addressed machine word does not
introduce a choice or alter a field output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldScalar

open VPVNP.BurstRAM TeamPrivateTape FieldDirectory.Copies
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0133 (blocks unpack_blocks length_blocks)

variable (F : Type*) [Field F] [Fintype F]

/-- An unframed argument with an independently terminated field record for each
scalar. Only the final RAM word can contain unused padding. -/
def burst (w : ℕ) (counts : Index F → List Bool) : List (Word w) :=
  let raw := packet F counts (Fintype.card F) le_rfl
  let n := (raw.length+w-1)/w
  blocks w n (raw ++ List.replicate (n*w-raw.length) false)

private theorem room {w : ℕ} (hw : 0<w) (x : ℕ) :
    x ≤ (x+w-1)/w*w ∧ (x+w-1)/w*w < x+w := by
  have h := Nat.div_add_mod (x+w-1) w
  rw [Nat.mul_comm] at h
  have hm := Nat.mod_lt (x+w-1) hw
  omega

omit [Field F] in
/-- The exact packed RAM word count for the issued private instruction. -/
theorem length_burst (w : ℕ) (counts : Index F → List Bool) :
    (burst F w counts).length = ((packet F counts (Fintype.card F) le_rfl).length+w-1)/w :=
  length_blocks ..

omit [Field F] in
/-- Reading all old words from the burst gives the complete framed arguments
followed by fewer than a machine word of zero padding. -/
theorem input_burst {w : ℕ} (hw : 0<w) (counts : Index F → List Bool) :
    let raw := packet F counts (Fintype.card F) le_rfl
    ∃ p < w, TeamPrivateCall.inputBits (burst F w counts) = raw ++ List.replicate p false := by
  intro raw
  let n := (raw.length+w-1)/w
  obtain ⟨h₁,h₂⟩ := room hw raw.length
  change raw.length ≤ n*w at h₁
  change n*w < raw.length+w at h₂
  exact ⟨n*w-raw.length,by omega,unpack_blocks w n (raw++List.replicate (n*w-raw.length) false) (by rw [List.length_append,List.length_replicate];omega)⟩

/-- The genuine RAM private callback returns its field output if and only if
the event supplied its unique empty choice string. -/
theorem event_value {w : ℕ} (hw : 0<w) (counts : Index F → List Bool) (fuel : ℕ)
    (event : TeamRAM.Event w) (old : event.old = burst F w counts)
    (bound : (packet F counts (Fintype.card F) le_rfl).length + Fintype.card F < fuel) :
    FieldProcessor.returned (routine F) (output F) fuel event =
      if event.choices.isEmpty then some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (counts i)) else none := by
  let raw := packet F counts (Fintype.card F) le_rfl
  obtain ⟨p,_,hx⟩ := input_burst F hw counts
  have hf : fuel = raw.length+Fintype.card F+1 + (fuel-(raw.length+Fintype.card F+1)) := by
    change raw.length+Fintype.card F<fuel at bound
    omega
  unfold FieldProcessor.returned
  rw [old,hx,hf]
  exact native_value F counts (List.replicate p false) _ event.choices

omit [Field F] in
/-- At the rectangular count width, total burst size, including all fixed
headers and word padding, is linear in the count width and the RAM word width. -/
theorem burst_bit_budget {w d : ℕ} (hw : 0<w) (c : Index F → Fin d → Bool) :
    (burst F w (fun i => List.ofFn (c i))).length*w < Fintype.card F*(2*d+1)+w := by
  rw [length_burst]
  have hl := packet_length F (fun i => List.ofFn (c i)) d (by simp) (Fintype.card F) le_rfl
  rw [hl]
  exact (room hw _).2

end FieldScalar

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceProduct

/-! # The field product along the zero-tag unit trace of Lemma 8.3

A successful unit trace consists only of ordinary word instructions. In particular
it cannot visit even a private call of length zero. Thus arbitrary terminal values
of the private routines make no contribution to this branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamRAM FieldProcessor
open scoped Classical

variable {w : ℕ}

/-- The architectural action of every event in a deterministic fragment is ordinary. -/
theorem ordinary_of_deterministic {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt) (hd : c.deterministic = true) :
    ∀ e ∈ es, ∃ probe, e.action = .ordinary probe := by
  induction r with
  | @atom c s m a t sg bits hc ha step =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    change ∃ probe, a = .ordinary probe
    cases c <;> try cases hc <;> try cases hd <;> try exact ⟨_,(Option.some.inj ha).symm⟩
    case atom.binary.refl.refl op dst x y =>
      by_cases hz : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [Code.atom,hz,Instr.action] at ha
      exact ⟨_,ha.symm⟩
  | seq first second ih ih' =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hd
    intro e he
    exact (List.mem_append.mp he).elim (ih ha e) (ih' hb e)
  | ifEq h ih | ifLt h ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hd
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨none, rfl⟩
    · exact ih (by split <;> assumption) e he
  | choose => contradiction
  | whileDone h =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨none,rfl⟩
  | whileStep guard body tail ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨none,rfl⟩
    · exact (List.mem_append.mp he).elim (ih hd e) (ih' hd e)

variable {Q Γ : Type} {F : Type*} [Field F] {p r k a m g : ℕ}

/-- On a positive ordinary chronological path, the adaptive path product over a
field is one, regardless of the library of terminal field returns. -/
theorem pathProduct_ordinary_positive (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m a) (fuel : ℕ)
    (s : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (steps : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) s es)
    (ordinary : ∀ e ∈ es, ∃ probe, e.action = .ordinary probe)
    (positive : ∀ e ∈ es, e.sign = .plus) :
    pathProduct P pub lib ret fuel s es = 1 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨act, next, adv, rest⟩ := steps
    obtain ⟨pr,hpr⟩ := ordinary e List.mem_cons_self
    have hs := positive e List.mem_cons_self
    have tail := ih next rest (fun v hv => ordinary v (List.mem_cons_of_mem _ hv))
      (fun v hv => positive v (List.mem_cons_of_mem _ hv))
    change foldEvents P pub lib fuel (eventWeight lib ret fuel) next es = 1 at tail
    simp only [pathProduct,foldEvents,adv,tail,mul_one]
    cases tag : (TeamOpcode.prepare P pub s).1 with
    | native | sign => simp [eventWeight, hs, Sign.value]
    | call j address length pc =>
      rw [← TeamOpcode.prepare_action,tag,hpr] at act
      simp only [TeamOpcode.Exit.action, Instr.action] at act
      split at act <;> simp at act

/-- On a genuine zero reference tag, the native field weight of every accepting
trace of the assembled program is the unit of the field. -/
theorem startup_unit_pathProduct (eval : Code) {pub : Arg → Word w} {s mm es t mt}
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    (run : Runs pub (TeamSiteEvents.macros lib fuel) (withStartup eval) s mm es t mt)
    (unitRun : Runs pub (TeamSiteEvents.macros lib fuel) (withStartup unit) s mm es t mt) :
    pathProduct (withStartup eval).program pub lib ret fuel ⟨0,s⟩ es = 1 :=
  pathProduct_ordinary_positive _ _ _ _ _ _ _ (execute_spec run.execute).1
    (ordinary_of_deterministic unitRun (by decide)) (fun e he => (unitRun.unsigned_events (by decide) e he).2)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end
