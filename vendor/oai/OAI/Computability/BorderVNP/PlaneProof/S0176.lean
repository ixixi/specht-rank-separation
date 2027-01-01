module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0148
public import OAI.Computability.BorderVNP.PlaneProof.S0139
public import OAI.Computability.BorderVNP.PlaneProof.S0167
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0158
public import OAI.Computability.BorderVNP.PlaneProof.S0040
public import OAI.Computability.BorderVNP.PlaneProof.S0165
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import Mathlib.Data.List.TakeDrop

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalUniformResources

/-! # Simultaneous asymptotic room for the native reader

The polynomial ceiling is chosen before the ground field, length and circuit.
Every fixed polynomial in this ceiling fits inside one stretched-exponential
batch, including the serialized pin, fixed program, row advice and entry ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

theorem ReaderInputs.mono {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}
    {chart : AdvisedBranch R} {teams r bits T U : ℕ}
    (h : ReaderInputs chart teams r bits T) (htu : T ≤ U) : ReaderInputs chart teams r bits U :=
  ⟨h.parameters.trans htu, h.degrees.trans htu, h.monomials.trans htu,
    h.fieldBits.trans htu, h.gates.trans htu, h.labels.trans htu, h.multiplicities.trans htu⟩

/-- A polynomial in the entire Section 9 advice parameter fits below the
batch count with the exact roundings, even when the candidate size varies. -/
theorem polynomial_at_adviceScale_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ n : ℕ in atTop, f (adviceScale σ ρ n) < stretch ρ n := by
  obtain ⟨A,C,bound⟩ := hf.exists_global_bound
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (A*2^C) C, eventually_ge_atTop 1]
    with n hr hn
  let M := adviceScale σ ρ n
  have hM : 1 ≤ M := by dsimp [M,adviceScale]; omega
  calc
    f M ≤ A*(M+1)^C := bound M
    _ ≤ A*(2*M)^C := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _)
    _ = A*2^C*M^C := by rw [mul_pow]; ring
    _ < _ := hr

/-- Select one polynomial ceiling that covers the number of physical teams,
the word and tally widths, and all numerical inputs of the actual reader.
These choices precede the field, finite chart and distinguished pin. -/
theorem eventually_reader_inputs (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (physical : ℕ → ℕ) {W e : ℕ}
    (hphysical : ∀ᶠ n : ℕ in atTop, physical n ≤ W*(adviceScale σ ρ n+1)^e) :
    ∃ ceiling : ℕ → ℕ, PolynomiallyBounded ceiling ∧
      (∀ A C : ℕ, ∀ᶠ n : ℕ in atTop, A*(ceiling (adviceScale σ ρ n)+1)^C < stretch ρ n) ∧
      ∀ᶠ n : ℕ in atTop, let T := ceiling (adviceScale σ ρ n)
        physical n ≤ T ∧ ∀ k, k+1 = n → ∀ s ≤ stretch σ n, ∀ teams ≤ physical n,
        ∀ multBits ≤ physical n,
        ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
          BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
          ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
            ReaderInputs chart teams (stretch ρ n) multBits T := by
  obtain ⟨A,C,chooseData⟩ := common_reader_inputs.{u,v} q G aux
  let room (M : ℕ) := 3*(M+1) + W*(M+1)^e
  let ceiling (M : ℕ) := A*(room M+1)^C + room M
  have h1 := PolynomiallyBounded.id.add (.const 1)
  have hroom : PolynomiallyBounded room := ((PolynomiallyBounded.const 3).mul h1).add
    ((PolynomiallyBounded.const W).mul (h1.pow e))
  have hc : PolynomiallyBounded ceiling :=
    ((PolynomiallyBounded.const A).mul ((hroom.add (.const 1)).pow C)).add hroom
  refine ⟨ceiling,hc,fun A' C' => polynomial_at_adviceScale_lt_batch hσ hσρ
    ((PolynomiallyBounded.const A').mul ((hc.add (.const 1)).pow C')),?_⟩
  filter_upwards [hphysical] with n hphys
  let M := adviceScale σ ρ n
  have hr : physical n ≤ room M := hphys.trans (Nat.le_add_left _ _)
  have ht : room M ≤ ceiling M := Nat.le_add_left _ _
  refine ⟨hr.trans ht,?_⟩
  intro k hk s hs teams hteams mb hmb ord F _ _ hp
  have hm : 2*(k+1)+s+1 ≤ room M := by dsimp [room,M,adviceScale]; omega
  have hlog : Nat.clog 2 (stretch ρ n+1) ≤ room M := by dsimp [room,M,adviceScale]; omega
  obtain ⟨R,chart,hchart⟩ := chooseData k s teams (stretch ρ n) mb (room M)
    hm (hteams.trans hr) hlog (hmb.trans hr) ord F hp
  exact ⟨R,chart,hchart.mono (Nat.le_add_right _ _)⟩

/-- Ruling out the floored candidate circuit at every sufficiently large
length gives the stretch theorem's real-valued inequality for those lengths. -/
theorem stretch_bound_of_exclusion (F : Type*) [Field F] (σ : ℝ)
    (excluded : ∀ᶠ n : ℕ in atTop,
      ¬ BorderApprox n (stretch σ n) (map (Int.castRingHom F) (Pstar n))) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^σ) ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  filter_upwards [excluded] with n h
  by_contra! hsmall
  exact h (borderSize_le_iff.mp (Nat.le_floor hsmall.le))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionLegTable

/-! # Physical address safety from the actual transmission tables

A descriptor's loaded ordinal plus its local index belongs to its unordered
pair's demand. Every quotient inspected by a relay has an original bit on
each of the two incident legs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The offset and total directories read after scheduling name two completely
addressable intervals, of cubic and square length respectively. -/
theorem TableLayout.Image.directoryFits {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before) :
    frameField pub mem 17 + l.teams^3 ≤ 2^w ∧ frameField pub mem 18 + l.teams^2 ≤ 2^w := by
  have frame (i : ℕ) (hi : i < 21) : frameField pub mem i = before (l.frame+i) := by
    rw [frameField, hf]
    have inside := l.contains_offset (a := .frame) hi
    exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
      (al.separate .frame .ordinals _ (by decide) inside)
      (al.separate .frame .offsets _ (by decide) inside)
      (al.separate .frame .used _ (by decide) inside)
  rw [frame 17 (by decide), frame 18 (by decide), loaded.2.2.2.2.1, loaded.2.2.2.2.2.1]
  exact ⟨al.fits .offsets, al.fits .used⟩

/-- Every actual quotient of a scheduled pair gives two fitted addresses at its
relay, with the opposite endpoint supplying the second hop. -/
private theorem relayQuotientRooms (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w)
    (capacity : ∀ u v, f.header + Routing.legLoad fit.three width u v +
      Routing.legLoad fit.three width v u ≤ f.capacity) (u y : Fin f.teams) (hu : u ≠ y)
    (q : ℕ) (hq : q < Routing.scheduledLength u y ⟨f.team,fit.own⟩ (Routing.demand width u y)) :
    LegRoom w pub mem u f.team y q ∧ LegRoom w pub mem y f.team u q := by
  let v : Fin f.teams := ⟨f.team,fit.own⟩
  let e := Routing.ordinalEquiv fit.three u y v (Routing.demand width u y)
  let j := e.symm ⟨q,hq⟩
  let bit : Routing.Hop fit.three width u v := ⟨y,j⟩
  have quotient : j.val / (f.teams-2) = q :=
    (Routing.ordinalEquiv_val fit.three u y v _ j).symm.trans (congrArg Fin.val (e.apply_symm_apply _))
  have path : j.val ∈ Routing.pairBits fit.three u y v (Routing.demand width u y) := j.property
  have hpath : j.val ∈ (Finset.range (Routing.demand width u y)).filter
      (fun k => Routing.relay fit.three hu k = v) := by
    simpa only [Routing.pairBits, dite_eq_left hu] using path
  have routed := (Finset.mem_filter.mp hpath).2
  have ne := Routing.relay_ne_endpoints fit.three hu j.val
  rw [routed] at ne
  rw [← quotient]
  exact ⟨hopLegRoom f im fit tab tripleFit pairFit (Or.inr rfl) ne.1.symm (capacity u v) bit,
    hopLegRoom f im fit tab tripleFit pairFit (Or.inr rfl) ne.2.symm (capacity y v)
      (Routing.otherHop fit.three width bit)⟩

/-- The native triangular loop's two-sided word-space contract follows from
the allocated table image and the physical block capacity of equation (8.2). -/
theorem TableLayout.Image.relayRooms {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At pub mem) (fit : f.Fits w (pub 0))
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    RelayRooms w l.teams (fun u y => l.partnerLength row u f.team y) pub mem f.team := by
  have tab := image.addressTables al pub hf loaded
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al pub hf loaded
  rcases f with ⟨team,teams,processors,literal,link,header,dst⟩
  have hR : teams = l.teams := im.2.1.symm.trans tab.teams
  subst teams
  intro u hu y huy hy q hq
  let U : Fin l.teams := ⟨u,hu⟩
  let Y : Fin l.teams := ⟨y,hy⟩
  let V : Fin l.teams := ⟨team,fit.own⟩
  change q < l.partnerLength row U V Y at hq
  rw [l.partnerLength_eq row U V Y] at hq
  exact relayQuotientRooms _ im fit tab tripleFit pairFit capacity U Y
    (fun h => (Nat.ne_of_lt huy) (congrArg Fin.val h)) q hq

/-- A nonlocal descriptor's stored ordinal and local bit index are always below
the demand for its pair, in either endpoint orientation. -/
theorem TableLayout.Image.recordBit_lt_demand {l : TableLayout} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) {u y : Fin l.teams}
    (hu : u ≠ y) {i k : ℕ} (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = u.val ∧ (row i).second = y.val ∨
      (row i).first = y.val ∧ (row i).second = u.val) :
    mem (l.ordinals+i)+k < Routing.demand (l.widthMatrix row) u y := by
  rw [image.ordinals i hi, Routing.demand, ite_eq_right hu]
  have ne : u.val ≠ y.val := fun e => hu (Fin.ext e)
  have hrow : (row i).first ≠ (row i).second := by
    rcases ends with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] <;> first | exact ne | exact ne.symm
  have mono : Monotone (@Fin.val l.teams) := fun _ _ e => e
  have hb := (Nat.add_lt_add_left hk (l.ordinal row i)).trans_le (l.ordinal_add_width_le row hi hrow)
  rcases ends with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
  · simpa only [TableLayout.widthMatrix, TableLayout.pairKey, ha, hb', mono.map_min, mono.map_max] using hb
  · simpa only [TableLayout.widthMatrix, TableLayout.pairKey, ha, hb', mono.map_min, mono.map_max,
      min_comm y.val u.val, max_comm y.val u.val] using hb

/-- At either endpoint of a nonlocal seven-word record, the directory lookup
at the stored ordinal plus any local bit offset has word room at every step. -/
theorem TableLayout.Image.endpointRecordRoom {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At pub mem) (fit : f.Fits w (pub 0))
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (peer : Fin l.teams) (hd : f.team ≠ peer.val) {i k : ℕ}
    (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = f.team ∧ (row i).second = peer.val ∨
      (row i).first = peer.val ∧ (row i).second = f.team) :
    let j := mem (l.ordinals+i)+k
    LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) peer j)
      peer (j/(frameField pub mem 1-2)) := by
  have tab := image.addressTables al pub hf loaded
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al pub hf loaded
  rcases f with ⟨team,teams,processors,literal,link,header,dst⟩
  have hR : teams = l.teams := im.2.1.symm.trans tab.teams
  subst teams
  let u : Fin l.teams := ⟨team,fit.own⟩
  exact endpointLegRoom _ im fit tab tripleFit pairFit (fun v _ => capacity u v) peer hd _
    (image.recordBit_lt_demand (u := u) (fun e => hd (congrArg Fin.val e)) hi hk ends)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeDirectedIntervalPass

/-! # Native scan of all processed cable descriptors in their public row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Scan only cable rows, independently of their widths. -/
def cablePass : Code := .block [.copy 13 0,.whileLt 13 4 cableStep]

/-- The native pass consumes one fixed block per input descriptor and leaves the
entire directed width and ordinal image in RAM. It accepts empty directories. -/
theorem run_cablePass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (image : l.Image before 0 (readings m)) :
    BoundedRun pub macros cablePass s m (2+l.count*(cableStep.slots+1))
      (fun z => l.Ready z ∧ l.Image before l.count z.mem) := by
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ l.Image before i z.mem
  have regs (i : ℕ) (z : NatState) (hz : P i z) : z.reg 13 = i ∧ z.reg 4 = l.count :=
    ⟨hz.2.1,hz.1 4 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (s : Bank w) (m : Memory w) (hz : P i (.ofWords s m)) :
      BoundedRun pub macros cableStep s m cableStep.slots (P (i+1)) :=
    run_cableStep pub macros l before fit hi s m hz.1 hz.2.1 hz.2.2
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 4 cableStep) (t := (l.count-0)*(cableStep.slots+1)+1) (Q := P l.count)
    (fun u mu hu => run_counted_loop pub macros 13 4 cableStep l.count cableStep.slots P regs step
      0 (Nat.zero_le _) u mu (by
        rw [hu]
        exact ⟨ready.fixed (c := .copy 13 0) (by decide) _,ready 0 (by decide),image⟩))
  exact run.mono (by change 1+((l.count-0)*(cableStep.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega) fun _ h => ⟨h.1,h.2.2⟩

/-- The cleared square array is the image of the empty prefix, with arbitrary previous memory. -/
theorem cleared_image (l : Layout) (before : ℕ → ℕ) :
    l.Image before 0 (zeroPrefix l.widths (l.alphabet^2) before) := by
  constructor
  · intro k hk
    simp [zeroPrefix,Layout.prefix,hk]
  · intro i hi
    omega
  · intro x hx _
    simp [zeroPrefix,hx]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeSharedRowsStore

/-! # Appending the actual seven-word shared transmission record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Write the complete kind-zero shared interval in the transmission ABI.
The inner symbol and output cursor are then advanced. -/
def storeFields : Code := .block [
  .store 16 0, .binary .add 16 16 1, .store 16 17,
  .binary .add 16 16 1, .store 16 18, .binary .add 16 16 1, .store 16 19,
  .binary .add 16 16 1, .store 16 0, .binary .add 16 16 1, .store 16 20,
  .binary .add 16 16 1, .store 16 21,
  .binary .add 14 14 1, .binary .add 15 15 1]

/-- The full row-emission instruction sequence. -/
def emitPair : Code := .seq loadFields storeFields

/-- Configuration of the nested symbol loops and the contiguous output prefix. -/
structure LoopState (l : Layout) (before : ℕ → ℕ) (s t : ℕ) (z : NatState) : Prop where
  /-- Stable public layout. -/
  ready : l.Ready z
  /-- Outer symbol. -/
  outer : z.reg 13 = t
  /-- Inner symbol. -/
  inner : z.reg 14 = s
  /-- First free output record. -/
  cursor : z.reg 15 = l.rowIndex s t
  /-- The actual seven fields of all completed records. -/
  image : l.Image before (l.rowIndex s t) z.mem

set_option maxHeartbeats 2000000 in
private theorem run_store {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (buffer : Buffered l before s t (.ofWords bank m))
    (image : l.Image before (l.rowIndex s t) (readings m)) :
    BoundedRun pub macros storeFields bank m storeFields.slots (LoopState l before (s+1) t) := by
  let z := NatState.ofWords bank m
  have r0 : z.reg 0 = 0 := buffer.ready 0 (by decide)
  have r1 : z.reg 1 = 1 := buffer.ready 1 (by decide)
  obtain ⟨r13,r14,r15⟩ := buffer.counters
  change z.reg 13 = t at r13
  change z.reg 14 = s at r14
  change z.reg 15 = l.rowIndex s t at r15
  have r16 : z.reg 16 = l.address (l.rowIndex s t) := buffer.record
  obtain ⟨r17,r18,r19,r20,r21⟩ := buffer.fields
  change z.reg 17 = _ at r17
  change z.reg 18 = _ at r18
  change z.reg 19 = _ at r19
  change z.reg 20 = _ at r20
  change z.reg 21 = _ at r21
  have hrow := l.index_lt hs ht
  have ha : l.address (l.rowIndex s t)+6 < 2^w := by
    have ha := fit.recordsFit
    dsimp [Layout.address] at *
    omega
  have hi : s+1 < 2^w := by have := fit.groupFit; omega
  have hc : l.rowIndex s t+1 < 2^w := by have := fit.countFit; omega
  have hsafe : storeFields.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [storeFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r1,r14,r15,r16,hi,hc]
    omega
  apply (storeFields.runFixed pub macros bank m hsafe).mono le_rfl
  rintro out rfl
  change LoopState l before (s+1) t (storeFields.fixedEval (readings pub) z)
  have wrote : (storeFields.fixedEval (readings pub) z).mem =
      writeRow z.mem (l.address (l.rowIndex s t)) (l.row before s t) := by
    simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      r0,r1,r16,r17,r18,r19,r20,r21,writeRow,Layout.row]
  refine ⟨buffer.ready.fixed (c := storeFields) (by decide) _,?_,?_,?_,?_⟩
  · simpa (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp] using r13
  · simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,r14,r1]
  · simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,r15,r1,Layout.rowIndex,Nat.add_assoc]
  · rw [wrote]
    exact image.step ht hs

/-- Each genuinely executed symbol-pair step emits its declared interval, keeps the outer symbol
fixed, and advances both the inner symbol and contiguous record cursor by one. -/
theorem run_emitPair {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (state : LoopState l before s t (.ofWords bank m)) :
    BoundedRun pub macros emitPair bank m (loadFields.slots+storeFields.slots) (LoopState l before (s+1) t) := by
  apply (run_loadFields pub macros l before fit hs ht bank m state.ready state.outer state.inner state.cursor state.image).seq
  intro u mu hu
  apply run_store pub macros l before fit hs ht u mu hu.1
  rw [show readings mu = _ from hu.2]
  exact state.image

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeSharedRowsPhysical

/-! # The shared seven-word records of a passing physical cube declaration

A strict symbol pair reserves its entire selector prefix and the bits crossing
the chosen cut. The two endpoint views belong to the teams found by the joint
weight scan. Each group charges the incident lists, its arriving data, and one
millionth of its raw padded wire load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open Physical RoutingISA.CubeLengths VPVNP.MotifBase

variable {n d blocks K h : ℕ}

/-- The physical selector prefix followed by the checked crossing bits of a distinct pair. -/
def reserved (blocks K h : ℕ) (D : LengthDeclaration n d) (p : Symbols d) : ℕ :=
  rowSelectorBits n d blocks K h D.1 (Sym2.mk p.val.1 p.val.2) + D.2 (Sym2.mk p.val.1 p.val.2) D.1

/-- Every shared list is charged once to each of its two incident groups. -/
def incident (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) : ℕ :=
  ∑ p : Symbols d, if s = p.val.1 ∨ s = p.val.2 then reserved blocks K h D p else 0

/-- Total width of data descriptors arriving at one symbol group. -/
def dataAt {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (i : Fin (n+1)) (s : Fin d) : ℕ :=
  ∑ a, if recv a i = s then width a else 0

/-- The actual Section 8.2 joint group weights in native fixed-point units. -/
def groupWords {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (blocks K h b : ℕ) (D : LengthDeclaration n d) (j : ℕ) : ℕ :=
  if hj : j < d then TeamNative.scaledWeight (incident blocks K h D ⟨j,hj⟩)
    (dataAt recv width D.1 ⟨j,hj⟩) (groupRaw (blocks*(h*b)) D.1 ⟨j,hj⟩) else 0

/-- Dividing the stored weight by the common scale gives the paper's rational charge. -/
theorem groupWords_weight {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (blocks K h b : ℕ) (D : LengthDeclaration n d) (j : Fin d) :
    TeamNative.unscale (groupWords recv width blocks K h b D j.val) =
      incident blocks K h D j + dataAt recv width D.1 j + (groupRaw (blocks*(h*b)) D.1 j : ℚ)/1000000 := by
  simpa only [groupWords,dite_eq_left j.isLt] using TeamNative.unscale_scaledWeight
    (incident blocks K h D j) (dataAt recv width D.1 j) (groupRaw (blocks*(h*b)) D.1 j)

/-- Both endpoints, including two groups assigned to the same team, incur the width charge. -/
theorem sum_incident (blocks K h : ℕ) (D : LengthDeclaration n d) :
    (∑ s, incident blocks K h D s) = 2 * ∑ p, reserved blocks K h D p := by
  simp only [incident,Finset.sum_comm (γ := Fin d),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have he : p.val.1 ≠ p.val.2 := p.property.ne
  have split (s : Fin d) :
      (if s = p.val.1 ∨ s = p.val.2 then reserved blocks K h D p else 0) =
      (if s = p.val.1 then reserved blocks K h D p else 0) +
      (if s = p.val.2 then reserved blocks K h D p else 0) := by
    by_cases a : s = p.val.1
    · subst s; simp [he]
    · simp [a]
  simp [split,Finset.sum_add_distrib,two_mul]

/-- Every data descriptor is charged to the unique group of its destination label. -/
theorem sum_dataAt {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (i : Fin (n+1)) : (∑ s, dataAt recv width i s) = ∑ a, width a := by
  simp only [dataAt,Finset.sum_comm (γ := Fin d)]
  simp

/-- The shared writer's actual declaration inputs, including the closed selector prefix. -/
structure DeclarationFields (l : Layout) (mem : ℕ → ℕ) (blocks K h : ℕ) (D : LengthDeclaration n d) : Prop where
  /-- The shared group count equals the symbol alphabet size. -/
  groups : l.groups = d
  /-- All physical directions occur in each declared row. -/
  axes : l.axes = n+1
  /-- The grouping uses the declared coordinate word. -/
  axis : l.axis = D.1.val
  /-- The square array holds the declared unordered-pair widths. -/
  stored : StoredRows mem l.lengths D.2
  /-- Fixed-length selector prefix of each strict row. -/
  selectors : l.selectors =
    2*blocks*(d.choose 2)^n * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h

/-- A physical row reserves exactly the packet selectors followed by the real cut bits. -/
theorem DeclarationFields.width {l : Layout} {mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (f : DeclarationFields l mem blocks K h D) (p : Symbols d) :
    l.selectors + l.crossWidth mem p.val.1 p.val.2 = reserved blocks K h D p := by
  have hs := f.stored p.val.1 p.val.2 D.1
  rw [entryOrder_val,ite_eq_left p.property.le] at hs
  rw [← Nat.add_assoc] at hs
  rw [Layout.crossWidth,f.axes,f.axis,f.groups,hs,f.selectors,reserved,Owned.strict_rowSelectorBits]

/-- All seven output words of an actual strict pair: tag, both greedy owners, the
physical length, source word, and both ordered destination buffers. -/
theorem Layout.Image.physicalRow {l : Layout} {orig before mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (image : l.Image before (l.dataCount+l.groups.choose 2) mem)
    (fields : DeclarationFields l before blocks K h D)
    (team : TeamNative.Layout) (ws : ℕ → ℕ) (tables : TeamNative.Tables team ws orig team.groups before)
    (teamGroups : team.groups = d) (teamOwners : l.owners = team.owners) (p : Symbols d) (j : Fin 7) :
    mem (l.address (l.rowIndex p.val.1 p.val.2)+j.val) =
      ![0,(TeamNative.owner team.r ws p.val.1).val,(TeamNative.owner team.r ws p.val.2).val,
        reserved blocks K h D p,0,l.view p.val.1 p.val.2,l.view p.val.2 p.val.1] j := by
  have hdst : p.val.2.val < l.groups := fields.groups ▸ p.val.2.isLt
  rw [image.rows _ hdst _ p.property (l.index_lt p.property hdst),Layout.row,
    fields.width p,teamOwners,tables.owners _ (teamGroups ▸ p.val.1.isLt),
    tables.owners _ (teamGroups ▸ p.val.2.isLt)]

/-- On a passing broadcast the shared width uses the actual subtotal of the
selected packets and singletons at the least minimizing coordinate. -/
theorem reserved_passing (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (pass : passesLengths b s select D) (p : Symbols d) :
    reserved blocks K h D p = rowSelectorBits n d blocks K h (chosen b s select) (Sym2.mk p.val.1 p.val.2) +
      subtotals itemRow (crossCount b s select) (chosen b s select) (Sym2.mk p.val.1 p.val.2) (chosen b s select) := by
  rw [(passesLengths_iff ..).mp pass]
  rfl

/-- Read the public crossing words using the grouping coordinate of the selected path. -/
def decoded (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d (declarationCap n d blocks b h s)) : LengthDeclaration n d :=
  (chosen b s select,fun r i => readCode _ (raw.2 r i))

/-- The broadcast check forces the coordinate and every declared physical row. -/
theorem decoded_passes (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d (declarationCap n d blocks b h s)) (hp : passesBroadcast b s select raw) :
    readCode _ raw.1 = (decoded b s select raw).1.val ∧ passesLengths b s select (decoded b s select raw) := by
  obtain ⟨i,hi,passes⟩ := hp
  have eq : i = chosen b s select := congrArg Prod.fst ((passesLengths_iff ..).mp passes)
  subst i
  exact ⟨hi,passes⟩

/-- Reading the output of the shared pass on a passing broadcast gives the owners
chosen from the physical joint weights and the selector-plus-crossing payload of
the selected path. Both endpoint addresses use the ordered symbol-pair banks. -/
theorem Layout.Image.passingBroadcast {l : Layout} {orig before mem : ℕ → ℕ}
    (image : l.Image before (l.dataCount+l.groups.choose 2) mem)
    {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d (declarationCap n d blocks b h s)) (hp : passesBroadcast b s select raw)
    (fields : DeclarationFields l before blocks K h (decoded b s select raw))
    (team : TeamNative.Layout) (tables : TeamNative.Tables team
      (groupWords recv width blocks K h b (decoded b s select raw)) orig team.groups before)
    (teamGroups : team.groups = d) (teamOwners : l.owners = team.owners) (p : Symbols d) (j : Fin 7) :
    let ws := groupWords recv width blocks K h b (decoded b s select raw)
    let i := chosen b s select
    let r := Sym2.mk p.val.1 p.val.2
    mem (l.address (l.rowIndex p.val.1 p.val.2)+j.val) =
      ![0,(TeamNative.owner team.r ws p.val.1).val,(TeamNative.owner team.r ws p.val.2).val,
        rowSelectorBits n d blocks K h i r + subtotals itemRow (crossCount b s select) i r i,
        0,l.view p.val.1 p.val.2,l.view p.val.2 p.val.1] j := by
  rw [image.physicalRow fields team _ tables teamGroups teamOwners p j]
  rw [reserved_passing b s select _ (decoded_passes b s select raw hp).2]


end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupWeightLayout

/-! # Inputs and exact prefix weights of the group histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Public word addresses and dimensions for constructing the group-weight vector. -/
structure Layout where
  /-- Native frame base and declaration-header base. -/
  frame : ℕ
  /-- Base of the secondary declaration header. -/
  header : ℕ
  /-- Alphabet of symbols, number of cube axes and selected axis. -/
  groups : ℕ
  /-- Number of cube coordinates. -/
  axes : ℕ
  /-- Selected grouping coordinate. -/
  axis : ℕ
  /-- Crossing matrix base, fixed off-diagonal selector length and output weight array. -/
  rows : ℕ
  /-- Fixed number of selector bits in each strict symbol row. -/
  selectors : ℕ
  /-- Base of the output group-weight array. -/
  weights : ℕ
  /-- Count of packed cells, their labels and their incoming data totals. -/
  cells : ℕ
  /-- Base of the packed-cell product-label array. -/
  labels : ℕ
  /-- Base of the incoming bit widths per cell. -/
  demands : ℕ
  /-- Public table of alphabet powers and number of product labels. -/
  powers : ℕ
  /-- Number of product labels. -/
  alphabet : ℕ
  /-- Number of wires per packet block and number of blocks per ordered label pair. -/
  blockWidth : ℕ
  /-- Number of packet blocks per ordered pair of product labels. -/
  blocks : ℕ

/-- Place value of the grouping coordinate in the little-endian label code. -/
def Layout.place (l : Layout) := l.groups^l.axis

/-- Raw charge for one symbol, obtained by inclusion and exclusion of the two ends. -/
def Layout.raw (l : Layout) :=
  l.blocks*l.blockWidth*(l.alphabet/l.groups)*(2*l.alphabet-l.alphabet/l.groups)

/-- Row location of an unordered symbol pair in the declared square matrix. -/
def Layout.rowAddr (l : Layout) (s t : ℕ) :=
  l.rows + ((min s t)*l.groups + max s t)*l.axes + l.axis

/-- Numeric grouping symbol of a packed cell. -/
def Layout.symbol (l : Layout) (orig : ℕ → ℕ) (c : ℕ) :=
  orig (l.labels+c) / l.place % l.groups

/-- Contribution to group `s` from one ordered pair of symbols.
The two orders count incidence separately at the two ends. -/
def Layout.rowCharge (l : Layout) (orig : ℕ → ℕ) (q s : ℕ) :=
  if q/l.groups = s ∧ s ≠ q%l.groups then orig (l.rowAddr s (q%l.groups)) + l.selectors else 0

/-- Incoming bits at a cell are charged once to its receiving group. -/
def Layout.dataCharge (l : Layout) (orig : ℕ → ℕ) (c s : ℕ) :=
  if l.symbol orig c = s then orig (l.demands+c) else 0

/-- Shared width incident to a symbol after the first `k` ordered-pair reads. -/
def Layout.sharedTotal (l : Layout) (orig : ℕ → ℕ) (k s : ℕ) :=
  ∑ q ∈ Finset.range k, l.rowCharge orig q s

/-- Delivery width after the first `k` packed-cell reads. -/
def Layout.dataTotal (l : Layout) (orig : ℕ → ℕ) (k s : ℕ) :=
  ∑ c ∈ Finset.range k, l.dataCharge orig c s

/-- Exact value to store at group `s`. -/
def Layout.weight (l : Layout) (orig : ℕ → ℕ) (s : ℕ) :=
  TeamNative.scaledWeight (l.sharedTotal orig (l.groups*l.groups) s) (l.dataTotal orig l.cells s) l.raw

/-- Initialization, incident declaration reads and incoming data reads. -/
inductive Phase | init | shared | data
  deriving DecidableEq

/-- Each square-matrix read or packed-cell read occurs only once in its pass. -/
def Phase.count (p : Phase) (l : Layout) := match p with
  | .init => l.groups | .shared => l.groups*l.groups | .data => l.cells

/-- Exact weight after a prefix of a pass. -/
def Phase.value (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i s : ℕ) := match p with
  | .init => if s < i then l.raw else orig (l.weights+s)
  | .shared => TeamNative.scaledWeight (l.sharedTotal orig i s) 0 l.raw
  | .data => TeamNative.scaledWeight (l.sharedTotal orig (l.groups*l.groups) s) (l.dataTotal orig i s) l.raw

/-- Exact prefix contents of every output word, with all other addresses preserved. -/
structure Image (p : Phase) (l : Layout) (orig mem : ℕ → ℕ) (i : ℕ) : Prop where
  /-- Output words, including unprocessed slots in the initialization pass. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = p.value l orig i s
  /-- The program only writes the group-weight interval. -/
  outside : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → mem a = orig a

/-- Expected stable values loaded by the physical setup. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1000000 | 3 => l.groups | 4 => l.axes
  | 5 => l.axis | 6 => l.rows | 7 => l.selectors | 8 => l.weights
  | 9 => l.cells | 10 => l.labels | 11 => l.demands | 12 => l.place
  | 13 => l.raw | 14 => l.groups*l.groups | _ => 0

/-- Stable register prefix for the three scans. -/
def Layout.Ready (l : Layout) (z : NatState) := ∀ j : Reg, j.val < 15 → z.reg j = l.param j.val

/-- All addresses actually touched during the public scans fit their word and the
input cells stay disjoint from the output interval. -/
structure Layout.Fits (l : Layout) (w : ℕ) (orig : ℕ → ℕ) : Prop where
  positive : 0 < l.groups
  square : l.groups*l.groups < 2^w
  weights : ∀ s < l.groups, l.weights+s < 2^w
  rows : ∀ s < l.groups, ∀ t < l.groups, l.rowAddr s t < 2^w
  labels : ∀ c < l.cells, l.labels+c < 2^w
  demands : ∀ c < l.cells, l.demands+c < 2^w
  rowSep : ∀ s < l.groups, ∀ t < l.groups, ∀ u < l.groups, l.rowAddr s t ≠ l.weights+u
  labelSep : ∀ c < l.cells, ∀ u < l.groups, l.labels+c ≠ l.weights+u
  dataSep : ∀ c < l.cells, ∀ u < l.groups, l.demands+c ≠ l.weights+u
  /-- Only the final nonnegative weight needs a separate volume bound. -/
  weightsFit : ∀ s < l.groups, l.weight orig s < 2^w

/-- Prefixes of a nonnegative histogram are bounded by the final group word. -/
theorem value_le_weight {l : Layout} {orig : ℕ → ℕ} (p : Phase) (hp : p ≠ .init)
    (i s : ℕ) (hi : i ≤ p.count l) : p.value l orig i s ≤ l.weight orig s := by
  have hs {i j : ℕ} (h : i ≤ j) : l.sharedTotal orig i s ≤ l.sharedTotal orig j s :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hd {i j : ℕ} (h : i ≤ j) : l.dataTotal orig i s ≤ l.dataTotal orig j s :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  cases p with
  | init => contradiction
  | shared =>
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add (hs hi) (Nat.zero_le _)
  | data =>
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add_left (hd hi) _

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataWriter

/-! # Lowering a packed literal or pin demand to a physical transmission record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word)
open Packing.Directory.ISA (pushWords)

/-- Values loaded from the common public frame. -/
structure Layout where
  /-- Width and locations of the physical processor inputs. -/
  pins : Pins.Layout
  /-- Base of the seven-column delivery demands. -/
  input : ℕ
  /-- Number of populated demand rows. -/
  count : ℕ
  /-- First transmission descriptor address. -/
  output : ℕ
  /-- Two words per cell giving its owner and absolute input bank base. -/
  owners : ℕ

/-- Read the actual public dimensions and both table bases. -/
def layout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let f := frameField pub mem
  ⟨⟨f 0,f 1,f 2,f 3,f 4,f 23,f 21,f 22,f 24⟩,f 8,f 9,f 12,f 72⟩

/-- Read one populated raw delivery row from the demand writer. -/
def demandAt (mem : ℕ → ℕ) (a : ℕ) : Row :=
  ⟨mem a,mem (a+1),mem (a+2),mem (a+3),mem (a+4),mem (a+5),mem (a+6)⟩

/-- Resolve both cell directory words, preserving the natural source and within-cell
slot. In particular an extra-field source points to the prepared substitution array. -/
def record (d : Layout) (mem : ℕ → ℕ) (r : Row) : List ℕ :=
  let a := d.owners+r.cell*2
  [1,r.team,mem a,r.width,r.sourceBase d.pins,0,mem (a+1)+r.slot]

/-- Decode the frame and establish the immutable constants, source stride and cursors.
Register 10 counts rows; register 20 points to the next seven output words. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 7,
  readFrame 4 62 63 8, readFrame 5 62 63 9, readFrame 6 62 63 72, readFrame 7 62 63 3,
  readFrame 8 62 63 21, readFrame 9 62 63 1, readFrame 11 62 63 4,
  .binary .sub 9 9 1, .binary .mul 9 9 11, .binary .add 9 7 9, .binary .add 9 9 7,
  .copy 10 0, readFrame 20 62 63 12]

/-- Select the actual source address, then look up the receiver's team and bank. -/
def compute : Code := .block [
  .binary .mul 30 10 3, .binary .add 30 4 30,
  popWord 22 30, popWord 23 30, popWord 24 30, popWord 25 30, popWord 26 30,
  popWord 27 30, .load 28 30,
  .binary .mul 30 26 2, .binary .add 30 6 30, .load 29 30, .binary .add 30 30 1,
  .load 31 30, .binary .add 31 31 27,
  .ifEq 24 0 (.binary .mul 32 23 9)
    (.seq (.binary .mul 32 23 7) (.binary .add 32 8 32)),
  .binary .add 32 32 25]

/-- Emitted columns, in the physical scheduler's order. -/
def columns : List Reg := [1,22,29,28,32,0,31]

/-- Lower one descriptor and advance to the next raw row. -/
def step : Code := .block [compute,pushWords columns,.binary .add 10 10 1]

/-- Fill the initial data rows and publish their count before shared rows append. -/
def program : Code := .block [setup, .whileLt 10 5 step, writeFrame 5 62 63 13]

/-- The low registers of the data writer at the beginning of row `i`. -/
structure Prepared (d : Layout) (i : ℕ) (s : Reg → ℕ) : Prop where
  /-- The four physical literal constants. -/
  constants : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2 ∧ s 3 = 7
  /-- Input records, count and cell-owner directory. -/
  input : s 4 = d.input ∧ s 5 = d.count ∧ s 6 = d.owners
  /-- Literal, substitution base and complete processor stride. -/
  source : s 7 = d.pins.literal ∧ s 8 = d.pins.ibase ∧ s 9 = d.pins.stride
  /-- The current demand index. -/
  index : s 10 = i
  /-- The next emitted record begins at this word address. -/
  cursor : s 20 = d.output+i*7

/-- Unbounded arithmetic evaluation of initialization. -/
theorem setup_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    Prepared (layout pub mem) 0 (setup.evalNat pub mem s) := by
  constructor <;> simp (config := {decide := true}) [setup,layout,Code.block,Code.evalNat,readFrameFixed,
    Pins.Layout.stride,Pins.Layout.offset,addressOp]

/-- Numeric word room for the setup's reached address and stride instructions. -/
theorem setup_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (fitted : pub 0+72 < 2^w) (teams : 0 < (layout pub mem).pins.teams)
    (stride : (layout pub mem).pins.stride < 2^w) :
    setup.safeReadOnly w pub mem s := by
  simp (config := {decide := true}) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrame,
    addressOp,addressOpFits]
  simp only [layout, Pins.Layout.stride, Pins.Layout.offset, frameField] at stride teams
  have hw : w ≠ 0 := by rintro rfl; simp at fitted
  repeat' apply And.intro
  all_goals first | exact hw | omega

/-- The concrete registers contain exactly the seven mathematical transmission columns. -/
theorem compute_eval {d : Layout} {i : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d i s) : columns.map (compute.evalNat pub mem s) =
      record d mem (demandAt mem (d.input+i*7)) := by
  obtain ⟨⟨z,u,two,seven⟩,⟨input,_,owners⟩,⟨lit,sub,stride⟩,idx,_⟩ := h
  by_cases literal : mem (d.input+i*7+2) = 0 <;>
    simp only [Nat.add_assoc] at literal <;>
    simp (config := {decide := true}) [columns,compute,popWord,Code.block,Code.evalNat,addressOp,
      z,u,two,seven,input,owners,lit,sub,stride,idx,demandAt,record,Row.sourceBase,
      Nat.add_assoc, literal]

/-- The four genuine scalar bounds for decoding one row. The input table and the
two owner words, the source sum and the destination sum all fit their words. -/
structure RowFits (w : ℕ) (d : Layout) (mem : ℕ → ℕ) (i : ℕ) : Prop where
  /-- The last of the seven input words is addressable. -/
  input : d.input+i*7+6 < 2^w
  /-- Both words of the owner directory entry fit. -/
  owner : d.owners+(demandAt mem (d.input+i*7)).cell*2+1 < 2^w
  /-- Adding the within-cell slot to the absolute bank base fits. -/
  destination : let r := demandAt mem (d.input+i*7)
                mem (d.owners+r.cell*2+1)+r.slot < 2^w
  /-- The literal or substituted-pin address fits. -/
  source : (demandAt mem (d.input+i*7)).sourceBase d.pins < 2^w

/-- The native read-only computation has no wrapped arithmetic on a fitted row. -/
theorem compute_safe {w : ℕ} {d : Layout} {i : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d i s) (fit : RowFits w d mem i) : compute.safeReadOnly w pub mem s := by
  obtain ⟨⟨z,u,two,seven⟩,⟨input,_,owners⟩,⟨lit,sub,stride⟩,idx,_⟩ := h
  obtain ⟨raw,own,dst,src⟩ := fit
  by_cases literal : mem (d.input+i*7+2) = 0 <;>
    simp only [Nat.add_assoc] at literal <;>
    simp [demandAt, Row.sourceBase, Nat.add_assoc, literal] at own dst src <;>
    simp (config := {decide := true}) [compute,popWord,Code.block,Code.evalNat,Code.safeReadOnly,
      addressOp,addressOpFits,z,u,two,seven,input,owners,lit,sub,stride,idx,Nat.add_assoc,literal] <;> omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelDirectoryProgram

/-! # One fixed RAM program constructing the sparse directory and choosing all labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- The complete public label routine, including its own directory initialization. -/
def directoryProgram : Code := .seq program LabelTrial.program

/-- Initialization and choice use only deterministic team instructions. -/
theorem directoryProgram_deterministic : directoryProgram.deterministic = true := by decide

/-- Exact bound for initialization from the occupied source and destination arrays. -/
def initTicks (l : Layout) := 63+6*l.cells+40*l.cableCount+13*l.deliveryCount+4*l.labels^2+5*l.labels

/-- The constants in the initialization bound count actual row slots and both loop ends. -/
theorem initTicks_eq (l : Layout) : initTicks l = setup.slots + (Phase.clear.ticks l +
    (Phase.cable.ticks l + (Phase.delivery.ticks l + (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))) := by
  change initTicks l = 53 + (l.cells*6+2+(l.cableCount*40+2+(l.deliveryCount*13+2+
    (l.labels*l.labels*4+2+(l.labels*5+2)))))
  unfold initTicks
  ring

/-- Clearing and construction take linear time in the cells, descriptors and mean bins. -/
theorem initTicks_le (l : Layout) :
    initTicks l ≤ 63*(l.cells+l.cableCount+l.deliveryCount+l.labels^2+1) := by
  have leq : l.labels ≤ l.labels^2 := Nat.le_self_pow (by decide) _
  unfold initTicks
  omega

/-- Per-cell incident lists extracted from the actual initial cable triples. -/
def directoryRows (l : Layout) (m : ℕ → ℕ) (c : ℕ) : List LabelTrial.Incident :=
  incidents (cableAt l m) c l.cableCount

/-- From the original frame, with arbitrary starting registers, the combined
native execution returns the chooser's full memory image and the winning label
word at every cell. Its tick count includes both initialization and all scans. -/
theorem directoryProgram_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let l := layout (pub 0).val before
    let p := LabelTrial.Frame.decode (pub 0).val before
    let rows := directoryRows l before
    let initial := (image l before).mem
    let pref := p.prefix z rows initial
    (pub 0).val+56 < l.heads → (pub 0).val+56 < 2^w →
    Allocated l → Endpoints l before → Fits l w before → p.Fitted w z rows initial →
    ∃ tr t mt, Runs pub macros directoryProgram s m tr t mt ∧
      traceCost tr ≤ initTicks l + LabelTrial.assignmentTicks LabelTrial.setup.slots z l.cells
        (fun c => (rows c).length) ∧
      (t 1).val = l.cells ∧ readings mt = pref l.cells ∧
      ∀ c < l.cells, (mt (p.labels+c)).val = (p.winner z c (pref c) (rows c)).val := by
  intro before l p rows initial pref frame hf al ep fit chooser
  have hz : l.labels*l.labels < 2^w := by
    have count := chooser.count
    change l.labels^2+l.labels < 2^w at count
    rw [pow_two] at count
    omega
  obtain ⟨es,u,mu,build,bc,ready⟩ := program_runs pub macros s m hf hz (room_of_fits l before w al ep fit)
  have mem : readings mu = initial := ready.2.2.2
  have untouched := (image_view l before al ep).input
  have field (k : ℕ) (hk : k ≤ 56) : readings mu ((pub 0).val+k) = before ((pub 0).val+k) := by
    rw [mem]; exact untouched _ (by omega)
  have eq : LabelTrial.Frame.decode (pub 0).val (readings mu) = p := by
    dsimp only [p,LabelTrial.Frame.decode]
    simp only [field _ (by decide : 56 ≤ 56),field _ (by decide : 11 ≤ 56),
      field _ (by decide : 48 ≤ 56),field _ (by decide : 49 ≤ 56),field _ (by decide : 50 ≤ 56),
      field _ (by decide : 51 ≤ 56),field _ (by decide : 52 ≤ 56),field _ (by decide : 53 ≤ 56)]
  obtain ⟨fs,t,mt,choose,fc,endCell,table,win⟩ := LabelTrial.program_run pub macros z rows u mu hf
    (by rw [eq,mem]; exact chooser)
  rw [eq] at fc endCell table win
  rw [mem] at table win
  refine ⟨es++fs,t,mt,build.seq choose,?_,endCell,table,win⟩
  rw [initTicks_eq]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add bc fc)

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelTrialTables

/-! # Trial arithmetic on the linked rows agrees with the traffic-table minimizer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset
open scoped BigOperators

/-- The two outputs of the native incident scan are the semantic before and after subtotals
of the sparse traffic tables, with both types of bins in their actual public order. -/
theorem Frame.incident_tables {z : ℕ} (p : Frame) (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before)
    (m : ℕ → ℕ) (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v : Fin (z+1))
    (hz : p.Z = z+1) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (p.labels+o.val) = (x o).val)
    (demand : m (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount)
    (j : MeanChoice.Bins z) :
    p.incident c.val v.val (binOrdinal z j).val m (incidents (cableAt l before) c.val l.cableCount) =
      (incidentSum (fromTables l before ep) c s x j,
       incidentSum (fromTables l before ep) c (insert c s) (Function.update x c v) j) := by
  rcases j with ⟨u,t⟩|u
  · obtain ⟨hi,hu,ht⟩ := binOrdinal_cable_decode u t
    simp only [Frame.incident,Frame.query,hz,hi,ite_true,hu,ht]
    exact cable_subtotals l before ep m c s x v u t p.labels p.nodes prior read
  · obtain ⟨hi,hu⟩ := binOrdinal_data_decode u
    have hc := (prior c).not.mpr (lt_irrefl c)
    simp only [Frame.incident,hz,not_lt.mpr hi,ite_false,hu,demand,data_subtotal,factor,hc,
      mem_insert_self,Function.update_self,mul_one]
    by_cases h : v = u
    · simp only [h,ite_true]
    · have ne : v.val ≠ u.val := fun hv => h (Fin.ext hv)
      simp only [h,ne,ite_false,ite_true,mul_zero]

/-- A complete pass returns the exact natural score used to choose this cell's next label. -/
theorem Frame.score_tables {z : ℕ} (p : Frame) (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before)
    (m : ℕ → ℕ) (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v : Fin (z+1))
    (hz : p.Z = z+1) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (p.labels+o.val) = (x o).val)
    (demand : m (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount)
    (means : ∀ j, m (p.cacheAddr (binOrdinal z j).val) = cache (fromTables l before ep) s x j) :
    p.score c.val m (incidents (cableAt l before) c.val l.cableCount) v.val = scoreNat (fromTables l before ep) s x c v := by
  rw [Frame.score,hz]
  apply pass_score_eq _ _ _ _ _ _ _ means
  intro j; exact congrArg Prod.snd (p.incident_tables l before ep m c s x v hz prior read demand j)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelStageScan

/-! # The ascending RAM stages return the sparse scan's physical packing codes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice

variable {n : ℕ} {I : Type*} [Fintype I]

/-- The forward ordinal loop and the list-based recursive sparse scan have the same
result at their normal end, including the case of an empty set of cells. -/
theorem stage_eq_scanNat (rows : I → Traffic (Fin n)) (z : ℕ) :
    stage rows z n = scanNat rows (List.finRange n) ∅ (fun _ => 0) (cache rows ∅ (fun _ => 0)) := by
  let rest (k : ℕ) := scanNat rows ((List.finRange n).drop k) (cellsBefore n k)
    (stage rows z k) (cache rows (cellsBefore n k) (stage rows z k))
  have step (k : ℕ) (h : k < n) : rest k = rest (k+1) := by
    let c : Fin n := ⟨k,h⟩
    have split : (List.finRange n).drop k = c :: (List.finRange n).drop (k+1) := by
      have len : k < (List.finRange n).length := by simpa using h
      have front : (List.finRange n)[k] = c := List.getElem_finRange len
      exact (List.cons_getElem_drop_succ (h := len)).symm.trans
        (congrArg (fun a => a :: (List.finRange n).drop (k+1)) front)
    have fresh : c ∉ cellsBefore n k := by simp [c,cellsBefore]
    dsimp only [rest]
    rw [split,scanNat,ite_eq_right fresh,stage,dite_eq_left h,cellsBefore_succ h]
    simp only [scoreNat,commit_cache]
    rfl
  have all (k : ℕ) (h : k ≤ n) : rest 0 = rest k := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (step k (by omega))
  have h := all n le_rfl
  have done : (List.finRange n).drop n = [] := List.drop_eq_nil_iff.mpr (by simp)
  simpa [rest,done,cellsBefore,scanNat,stage] using h.symm

/-- Applied to the actual decoded traffic arrays, the last native ordinal stage is the
input used by the physical balanced-label calculation. -/
theorem stage_tables (l : Cube.LabelIndex.Layout) (m : ℕ → ℕ) (ep : Cube.LabelIndex.Endpoints l m) (z : ℕ) :
    stage (Cube.LabelIndex.fromTables l m ep) z l.cells = Cube.Physical.tableCodes l m ep z :=
  stage_eq_scanNat _ _

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end
