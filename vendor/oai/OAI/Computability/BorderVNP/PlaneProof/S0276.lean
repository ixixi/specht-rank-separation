module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0264
public import OAI.Computability.BorderVNP.PlaneProof.S0253
public import OAI.Computability.BorderVNP.PlaneProof.S0040
public import OAI.Computability.BorderVNP.PlaneProof.S0216
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0246
public import OAI.Computability.BorderVNP.PlaneProof.S0265
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0202
public import OAI.Computability.BorderVNP.PlaneProof.S0223
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0106
public import OAI.Computability.BorderVNP.PlaneProof.S0245

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISASingleTallyRow

/-! # Computing a complete ordered singleton row on the native team machine

The public row trial loop hands only accepted ordered pairs to the scalar
interval scanner. Its loop invariant gives the exact accumulated memory
image after every numeric trial, including empty intervals and skipped pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM Finset

/-- Complete native cut tally for one orientation of a singleton symbol pair. -/
def row (n : ℕ) : Code := Owned.rowLoop (Owned.singleCandidate n) family

/-- The candidate overhead is paid once per compressed label pair, while the
bit loop is entered only for singleton pairs at the specified orientation. -/
def rowCost {n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (bits : ℕ) : ℕ :=
  (∑ t : Fin (singlePairTrials n d), (6*n+20 +
    if singleTrialValid i a b t then 5+bits*(13*(n+1)+7) else 1)) + 1

/-- All memory words after the actual native ordered row pass, starting
from any row subtotals. Only the numeric bound on final sums is needed. -/
theorem row_run {n d w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a b : Fin d) (base bits : ℕ)
    (start : Owned.singleReady i a b 0 (.ofWords r m))
    (r5 : (r 5).val = n) (r9 : (r 9).val = base) (r21 : (r 21).val = bits)
    (fit : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (room : base+(n+1) ≤ 2^w) (cap : ∀ j < n+1,
      prefixImage i a b base bits (readings m) (singlePairTrials n d) (base+j) < 2^w) :
    TestRun pub macros (row n) r m (rowCost i a b bits) True fun z =>
      z.mem = prefixImage i a b base bits (readings m) (singlePairTrials n d) ∧
      ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val := by
  let img := prefixImage i a b base bits (readings m)
  let I (k : ℕ) (z : NatState) : Prop := z.reg 18 = k ∧ z.mem = img k ∧
    ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val
  have stable : Owned.stableLow I := by
    intro k z y hz lo mem
    exact ⟨(lo 18 (by decide)).trans hz.1, mem.trans hz.2.1,
      fun j hj h18 h20 => (lo j hj).trans (hz.2.2 j hj h18 h20)⟩
  obtain ⟨sr0,sr1,sr10,sr11,sr12,sr14,sr15,sr18,sr19⟩ := start
  have regs (k : ℕ) (z : NatState) (hz : I k z) : Owned.singleReady i a b k z :=
    ⟨(hz.2.2 0 (by decide) (by decide) (by decide)).trans sr0,
     (hz.2.2 1 (by decide) (by decide) (by decide)).trans sr1,
     (hz.2.2 10 (by decide) (by decide) (by decide)).trans sr10,
     (hz.2.2 11 (by decide) (by decide) (by decide)).trans sr11,
     (hz.2.2 12 (by decide) (by decide) (by decide)).trans sr12,
     (hz.2.2 14 (by decide) (by decide) (by decide)).trans sr14,
     (hz.2.2 15 (by decide) (by decide) (by decide)).trans sr15,
     hz.1,(hz.2.2 19 (by decide) (by decide) (by decide)).trans sr19⟩
  have next (t : Fin (singlePairTrials n d)) (z : NatState) (cursor : z.reg 18 = t.val)
      (mem : z.mem = img (t.val+1))
      (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val) :
      I (t.val+1) (Owned.increment 18 z) :=
    ⟨by simp [Owned.increment,cursor], mem,
      fun j hj h18 h20 => (Function.update_of_ne h18 ..).trans (low j hj h18 h20)⟩
  have visit (t : Fin (singlePairTrials n d)) (hv : singleTrialValid i a b t) (u : Bank w) (mm : Memory w)
      (ht : I t.val (.ofWords u mm)) (ha : Owned.singleAt i a b t (.ofWords u mm)) :
      TestRun pub macros family u mm (5+bits*(13*(n+1)+7)) True (Owned.nextAt I 18 t.val) := by
    have eqn := prefix_visit i a b base bits (readings m) t hv
    have hmem : readings mm = img t.val := ht.2.1
    let x := (labels i a b t).1
    let y := (labels i a b t).2
    have good (j : ℕ) (hj : j < n+1) : readings mm (base+j) + bits*Cube.RowAccum.unequalDigit d x y j < 2^w := by
      have hm := (prefix_le i a b base bits (readings m) t.isLt (base+j)).trans_lt (cap j hj)
      rw [eqn] at hm
      simpa only [hmem, img, familyImage,Nat.le_add_right,Nat.add_lt_add_iff_left,hj,and_self,ite_true,
        Nat.add_sub_cancel_left] using hm
    have h := family_run pub macros u mm base n d x y bits
      ((ht.2.2 0 (by decide) (by decide) (by decide)).trans sr0)
      ((ht.2.2 1 (by decide) (by decide) (by decide)).trans sr1)
      ((ht.2.2 9 (by decide) (by decide) (by decide)).trans r9)
      ((ht.2.2 5 (by decide) (by decide) (by decide)).trans r5)
      ((ht.2.2 10 (by decide) (by decide) (by decide)).trans sr10) ha.1 ha.2
      ((ht.2.2 21 (by decide) (by decide) (by decide)).trans r21) (Nat.zero_lt_of_lt a.isLt) dim room good
    exact h.mono le_rfl Iff.rfl fun z hz => by
      have h18 := (hz.2 18 (by decide) (by decide)).trans ht.1
      refine ⟨(hz.2 1 (by decide) (by decide)).trans ((ht.2.2 1 (by decide) (by decide) (by decide)).trans sr1),
        h18, next t z h18 ?_ fun j hj h18 h20 => (hz.2 j hj h20).trans (ht.2.2 j hj h18 h20)⟩
      rw [hz.1,hmem]
      exact eqn.symm
  have skip (t : Fin (singlePairTrials n d)) (hv : ¬singleTrialValid i a b t) (z : NatState) (hz : I t.val z) :=
    next t z hz.1 (hz.2.1.trans (prefix_skip i a b base bits (readings m) t hv).symm) hz.2.2
  have zero : I 0 (.ofWords r m) := ⟨sr18,by ext k; simp [img,prefixImage,NatState.ofWords],
    fun _ _ _ _ => rfl⟩
  exact (Owned.singleRow_run pub macros i a b family (fun _ => 5+bits*(13*(n+1)+7))
    (fun _ => True) I stable regs fit labelFit visit skip r m zero).mono le_rfl (by simp) fun _ h => h.2

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingCost

/-! # Charging the actual native padding tests to the owned groups

Each checked suffix is contained in its bin's fixed capacity. At most two
endpoint traversals can charge the same padded slot to the same coordinate group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress Finset RoutingISA

variable {Team : Type*} {n d blocks b h K s : ℕ} {i : Fin (n+1)} {group : Fin d → Team}
  {number : Team ↪ ℕ} {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- For a real team the sum of all native bit-loop lengths is bounded by twice
the raw group load assigned to that team, including pairs with colocated ends. -/
theorem TailHeader.assigned_le_raw (header : TailHeader i group number t l mem used blocks b h K s) :
    (∑ k ∈ range l.count, (l.assigned mem k false + l.assigned mem k true)) ≤
      2 * ∑ g : Fin d, if number (group g) = l.team then groupRaw (blocks*(h*b)) i g else 0 := by
  let P := Label (n+1) d × Label (n+1) d
  let key (p : P) := code p.1 * d^(n+1) + code p.2
  let S := blocks*(h*b)
  let charge (p : P) (g : Fin d) := if number (group g) = l.team ∧ (p.1 i = g ∨ p.2 i = g) then S else 0
  let eqv : P ≃ Fin l.count := ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by simp [Layout.count,header.alphabet.1]))
  have value (p : P) : (eqv p).val = key p := by
    change code p.2 + d^(n+1)*code p.1 = code p.1*d^(n+1)+code p.2
    ac_rfl
  have endpoint_le (p : P) (side : Bool) : l.assigned mem (key p) side ≤ ∑ g, charge p g := by
    by_cases own : l.owner mem (key p) side = l.team
    · have cap : (l.fields mem (key p) side).width ≤ S := by
        simp [Layout.fields,Layout.stride,header.banks.1,header.banks.2.1,S]
      let g := if side then p.2 i else p.1 i
      have hs : number (group g) = l.team := (header.owner_eq p.1 p.2 side).symm.trans own
      have hit : p.1 i = g ∨ p.2 i = g := by cases side <;> simp [g]
      rw [Layout.assigned,ite_eq_left own]
      have one := Finset.single_le_sum (f := charge p) (fun g _ => Nat.zero_le _) (mem_univ g)
      exact cap.trans (by simpa only [charge,hs,hit,and_self,ite_true] using one)
    · simp [Layout.assigned,own]
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ p : P, (l.assigned mem (key p) false + l.assigned mem (key p) true) :=
      (Fintype.sum_equiv eqv _ _ (fun p => by rw [value])).symm
    _ ≤ ∑ p : P, 2 * ∑ g, charge p g := by
      apply sum_le_sum
      intro p _
      exact (Nat.add_le_add (endpoint_le p false) (endpoint_le p true)).trans_eq (two_mul _).symm
    _ = _ := by
      rw [← mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro g _
      by_cases own : number (group g) = l.team
      · simp only [own,ite_true]
        rw [Fintype.sum_prod_type]
        simp [charge,own,groupRaw,S]
      · simp [charge,own]

/-- The complete native verification budget is linear in candidate pairs and the
physical raw load on this team. -/
theorem TailHeader.budget_le_raw (header : TailHeader i group number t l mem used blocks b h K s) :
    l.budget mem ≤ setup.slots+2+l.count*(2*overhead+2)+
      bitCost * (2 * ∑ g : Fin d, if number (group g) = l.team then groupRaw (blocks*(h*b)) i g else 0) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left bitCost header.assigned_le_raw) _

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedCallback

/-! # Complete charged callbacks at the true native timeout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamSite.Work
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)
variable {w H p r k a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

private theorem collect_budget (w m g N q : ℕ) :
    1 + TeamBurstCallback.entryCost w q + TeamBurstProbe.loopTime w q 0 + 1 ≤
      eventBudget w m g (N+1) q := by
  unfold eventBudget TeamBurstCallback.entryCost TeamBurstProbe.loopTime
  ring_nf
  omega

/-- The actual fixed clocked processor implements every successful native event, including
a zero-weight timeout on a malformed private input. It charges one reset per private
call and leaves the template, the enclosing frame and its exact records ready. -/
theorem callback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
    (N : ℕ) (last : Bool) (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {base : FullBank}
    (work : Ready hw H rs (base ∘ loopPort)) (meter : MeterReady base N)
    (clock : base ∘ loopPort ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (action : (out.action (fun j => (lib j).timedEval (mark j) N) bank).action = some e.action)
    (advance : (out.action (fun j => (lib j).timedEval (mark j) N) bank).advance e.choices e.old = some (next,e.sign))
    (cap : e.action.extra ≤ win.cap.val) (time : tick.val+e.action.extra ≤ 2^w)
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g (N+1) e.action.extra + TimedBudget.meterCoefficient m g*(N+1+e.action.extra*w) ∧
      StackRuns (replay (code P lib mark)) t
        (loopLabel last (.clock sg (.exit (.callback out))),eventBits e ++ suffix) base
        (loopLabel last (Loop.resume (Loop.times sg (signBit e.sign)) next.pc),suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) (b ∘ loopPort) ∧
      b ∘ loopPort ∘ Port.clock = win.callbackBank pub next.reg tick ∧ Framed base b := by
  by_cases ord : ∀ j addr len pc, out ≠ .call j addr len pc
  · obtain ⟨t,b,ht,run,wr,cb⟩ := ordinary_callback P lib mark (fun j => (lib j).timedEval (mark j) N)
      (N+1) sg out bank e next win tick pub work clock ord action advance free suffix
    have lift := regular_lift P lib mark last base run
    let z := installStacks loopPort base b
    have hz : z ∘ loopPort = b := loop_install base b
    exact ⟨t,z,ht.trans (Nat.le_add_right ..),lift,hz ▸ wr,
      (congrArg (· ∘ Port.clock) hz).trans cb,framed_install base b⟩
  · push Not at ord
    obtain ⟨j,addr,len,pc,rfl⟩ := ord
    rcases e with ⟨ac,vs,bits,weight⟩
    change (if (bank.reg addr).val+(bank.reg len).val ≤ 2^w
      then some (.burst (bank.reg addr).val (bank.reg len).val) else none) = some ac at action
    split at action <;> try contradiction
    rename_i legal
    obtain rfl := Option.some.inj action
    change (if vs.length = (bank.reg len).val then ((lib j).timedEval (mark j) N vs bits).map
      (fun z => (⟨pc,bank.reg⟩,z)) else none) = some (next,weight) at advance
    split at advance <;> try contradiction
    rename_i length
    obtain ⟨z,he,eq⟩ := Option.map_eq_some_iff.mp advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨n,hn,sign,u,native,rfl⟩ := ((lib j).timedEval_iff ..).mp he
    have range : (bank.reg addr).val+vs.length ≤ 2^w := length.symm ▸ legal
    have ticks : tick.val+vs.length ≤ 2^w := length.symm ▸ time
    obtain ⟨t,b,ht,run,wr,cb,fr⟩ := private_callback P lib mark last sg j addr len pc work meter
      (bank.reg addr) (bank.reg len) tick win.cap (congrFun clock (.isa (.reg addr))) (congrFun clock (.isa (.reg len)))
      (congrFun clock .stamp) (congrFun clock .maxBurst) ⟨cap,legal⟩ (length ▸ free) vs length native hn suffix
    have eqSlots := TeamEventRecords.burst_slots (bank.reg addr) tick vs bits (TeamPrivateCall.sign sign) range ticks
    rw [length] at eqSlots
    rw [eqSlots] at wr
    have init := collect_budget w m g N (bank.reg len).val
    simp only [eventBits,List.append_assoc,signBit_sign,TeamTranscript.Action.extra]
    refine ⟨t,b,?_,by simpa only [List.append_assoc] using run,wr,cb.trans clock,fr⟩
    rw [length] at ht
    omega

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteHeaderCapacity

/-! # Capacity of the complete emitted common header

The native prefix consists of the branch bit, the reserved profile bits, the
upper-triangle cube declaration and the team subtotal fields. The actual
reader packet bounds its word width and the subtotal tail. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical TeamScales TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Filter

private theorem unordered_le_square (d : ℕ) : Fintype.card (Sym2 (Fin d)) ≤ d^2 := by
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
    Fintype.card_le_of_surjective (Sym2.mk (α := Fin d)).uncurry Sym2.mk_surjective

/-- Count the actual binary positions of the compact declaration using the
word width admitted by its native decoder. -/
theorem declaration_length_le_word (a d cap w : ℕ) (fit : cap < 2^w) :
    DeclarationBits.length a d cap ≤ Nat.clog 2 (a+1) + d^2*(a+1)*w := by
  have digit := Nat.clog_le_of_le_pow (show cap+1 ≤ 2^w from fit)
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ (unordered_le_square d)) digit) _

/-- The exact common header used by evaluation, with an optional fixed zero tail. -/
def emittedHeader {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool) (raw : Broadcast a d cap)
    (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) (extra : ℕ) : List Bool :=
  JointHeader.padded (evaluation (List.ofFn profile ++ DeclarationBits.spelling raw) tally claims) extra

/-- All term-dependent bit values have the same declared physical width. -/
theorem emittedHeader_length {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool)
    (raw : Broadcast a d cap) (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) (extra : ℕ) :
    (emittedHeader profile raw tally claims extra).length =
      reserve + DeclarationBits.length a d cap + (1+teams*dim*tally+extra) := by
  simp only [emittedHeader,JointHeader.padded,List.length_append,List.length_replicate,evaluation_length,List.length_ofFn,DeclarationBits.spelling_length]
  omega

/-- The actual reference packet's bit allocation and subtotal-prefix estimate
also bound the machine word width, because the packet carries all extended
frame words. -/
theorem header_room_of_packet {w pin teams dim tally r rest : ℕ} (packet : ReferencePacket w pin)
    (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r) :
    w ≤ r ∧ 1+teams*dim*tally ≤ r := by
  have hw : w ≤ packet.bits.length := by
    rw [ReferencePacket.bits_length,ReferencePacket.offset]
    exact (Nat.le_mul_of_pos_right w (by omega)).trans (Nat.le_add_right _ _)
  rw [← Nat.mul_assoc] at room
  omega

/-- At each permitted length, the combined emitted bits fit the actual real
header budget for the links; the profile can use its full stated reservation. -/
def HeaderFitsAt (α : ℝ) (a n : ℕ) : Prop :=
  ∀ {r reserve teams dim tally extra w cap : ℕ}, 1 ≤ r →
    ((reserve+extra:ℕ):ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) → cap < 2^w → w ≤ r → 1+teams*dim*tally ≤ r →
    ∀ (profile : Fin reserve → Bool) (raw : Broadcast a (alphabet α n) cap) (claims : Fin teams → Fin dim → ℕ),
      ((emittedHeader profile raw tally claims extra).length:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ)

/-- A single threshold accommodates every admitted profile, cube declaration
and subtotal choice. The alphabet is the one the native label scan uses. -/
theorem eventually_emitted_headers (a : ℕ) {α : ℝ} (pos : 0 < α) (small : 8*α ≤ 19/20) :
    ∀ᶠ n : ℕ in atTop, HeaderFitsAt α a n := by
  let C := Nat.clog 2 (a+1)+(a+1)+2
  filter_upwards [eventually_labelCount_power pos 1 2,
    TeamScales.eventually_rpow_gap (by norm_num : (19/20:ℝ) < 24/25) C,eventually_ge_atTop 1]
    with n labels gap hn
  intro r reserve teams dim tally extra w cap hr profileFit capFit word subtotal profile raw claims
  let M := (n:ℝ)^(19/20:ℝ)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Mone : 1 ≤ M := Real.one_le_rpow nn (by norm_num)
  have room : 1 ≤ (r:ℝ)*M := one_le_mul_of_one_le_of_one_le rr Mone
  have sq : ((alphabet α n:ℕ):ℝ)^2 ≤ M := by
    have h : ((alphabet α n:ℕ):ℝ)^2 ≤ (n:ℝ)^(8*α) := by
      simpa only [labelCount,pow_one,Nat.cast_one,Nat.cast_ofNat,mul_one,show 4*α*2=8*α by ring] using labels
    exact h.trans (Real.rpow_le_rpow_of_exponent_le nn small)
  have declared := declaration_length_le_word a (alphabet α n) cap w capFit
  have decl : (DeclarationBits.length a (alphabet α n) cap:ℝ) ≤
      (Nat.clog 2 (a+1):ℝ) + ((alphabet α n:ℕ):ℝ)^2*((a+1:ℕ):ℝ)*(w:ℝ) := by exact_mod_cast declared
  have cut : (DeclarationBits.length a (alphabet α n) cap:ℝ) ≤
      ((Nat.clog 2 (a+1):ℝ)+((a+1:ℕ):ℝ))*((r:ℝ)*M) := by
    have ww : (w:ℝ) ≤ r := by exact_mod_cast word
    calc
      _ ≤ _ := decl
      _ ≤ (Nat.clog 2 (a+1):ℝ)*((r:ℝ)*M) + M*((a+1:ℕ):ℝ)*r := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) room
      _ = _ := by ring
  have tail : ((1+teams*dim*tally:ℕ):ℝ) ≤ (r:ℝ)*M :=
    (show ((1+teams*dim*tally:ℕ):ℝ) ≤ (r:ℝ) by exact_mod_cast subtotal).trans
      (le_mul_of_one_le_right (by positivity) Mone)
  rw [emittedHeader_length]
  push_cast only [Nat.cast_add] at profileFit cut tail ⊢
  have sum : (reserve:ℝ) + (DeclarationBits.length a (alphabet α n) cap:ℝ) +
      ((1:ℝ)+(teams*dim*tally:ℕ)+extra) ≤ (C:ℝ)*(r*M) := by
    dsimp only [C]; push_cast
    dsimp only [M] at *
    push_cast at *
    nlinarith only [profileFit,cut,tail]
  calc
    _ ≤ (C:ℝ)*(r*M) := by simpa only [Nat.cast_one,Nat.cast_mul] using sum
    _ = (r:ℝ)*(C*M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPlacedBanks

/-! # Reconstructing physical endpoint banks inside returning directory scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory

variable {w : ℕ} {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ}
variable {origin stride cutoff : ℕ} {pins : Pins.Layout}

/-- Read the unchanged lower memory at the actual prefix of this native return. -/
theorem PlacedImage.before_low (f : PlacedImage h d pp lp owner origin stride pins cutoff)
    {i : ℕ} (hi : i ≤ h.count) {a : ℕ} (ha : a < cutoff) :
    h.before i a = h.initial a :=
  tableMemory_protected h.rows h.team h.pub h.initial h.bits i a fun k hk => f.low k (hk.trans_le hi) a ha

/-- Earlier offsets of the selected current range also retain every lower address. -/
theorem PlacedImage.bit_low (f : PlacedImage h d pp lp owner origin stride pins cutoff)
    {i : ℕ} (hi : i < h.count) {mode : Role} (sel : (h.rows i).selected h.team = some (some mode))
    {j : ℕ} (hj : j ≤ (h.rows i).width.val) {a : ℕ} (ha : a < cutoff) :
    bitMemory h.rows h.team h.pub h.initial h.bits i mode j a = h.initial a := by
  unfold bitMemory
  rw [rangeMemory_eq_of_outside]
  · exact f.before_low hi.le ha
  · intro r hr
    have hb := (f.low i hi a ha mode sel r hr).1
    omega
  · intro r hr
    have hb := (f.low i hi a ha mode sel r hr).2
    omega

end RoutingISA.Transmission

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}
variable {u : Fin (R+1)}

/-- A real initialized processor tape and scheduled routing table remain valid after
a memory change confined to the banks above their fitted address intervals. -/
def TransferBank.atLowMemory (a : TransferBank G pin ext width w header u) (m : Memory w)
    (origin : ℕ) (low : ∀ i < origin, m i = a.mem i)
    (input : (G.processorFields u pin ext a.ibase a.hbase a.starbase).header.length ≤ origin)
    (table : scheduleCeiling (readings a.pub) (readings a.mem) (R+1) ≤ origin) :
    TransferBank G pin ext width w header u :=
  { a with
    mem := m
    physical := fun i hi => (low i (hi.trans_le input)).trans (a.physical i hi)
    schedule := a.schedule.of_keeps fun i hi => congrArg Fin.val (low i ((scheduleRead_lt_ceiling hi).trans_le table)) }

/-- The public arguments and memory of a physical bank at the start of a returning
history, together with the two scalar address bounds needed to move it to any bit. -/
structure HistoryBank (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (width : Fin (R+1) → Fin (R+1) → ℕ)
    (header : ℕ) (u : Fin (R+1)) (h : TeamHistory w) (origin : ℕ) where
  /-- The true input and scheduling snapshot at transmission entry. -/
  initial : TransferBank G pin ext width w header u
  /-- Native public argument values match the recorded return. -/
  args : initial.pub = h.pub
  /-- The bank refers to the actual starting RAM. -/
  memory : initial.mem = h.initial
  /-- The complete processor tape precedes the writable receiver arena. -/
  input : (G.processorFields u pin ext initial.ibase initial.hbase initial.starbase).header.length ≤ origin
  /-- Routing-table and frame cells all precede the receiver arena. -/
  table : scheduleCeiling (readings initial.pub) (readings initial.mem) (R+1) ≤ origin

variable {H : TeamHistory w} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → ℕ} {origin stride cutoff : ℕ} {pins : Pins.Layout}

/-- The executing team number agrees with its initialized routing frame. -/
theorem HistoryBank.team (a : HistoryBank G pin ext width header u H origin) : H.team.val = u.val := by
  have frame := a.initial.schedule.frame.1
  rw [a.args,a.memory] at frame
  simpa [TeamHistory.team,directoryFrame,frameField,Wiring.transferFrame,readings] using frame

/-- Reconstruct a valid physical bank at the sending team's actual prefix memory. -/
def HistoryBank.before (a : HistoryBank G pin ext width header u H cutoff)
    (f : PlacedImage H D pp lp owner origin stride pins cutoff) {i : ℕ} (hi : i ≤ H.count) :
    TransferBank G pin ext width w header u :=
  a.initial.atLowMemory (H.before i) cutoff (fun _ ha => (f.before_low hi ha).trans (congrFun a.memory.symm _))
    a.input a.table

/-- Reconstruct the receiving team's actual bank after the first offsets of its row.
The physical processor input and scheduled peer offsets survive at this instant. -/
def HistoryBank.bit (a : HistoryBank G pin ext width header u H cutoff)
    (f : PlacedImage H D pp lp owner origin stride pins cutoff) {i : ℕ} (hi : i < H.count)
    {mode : Role} (sel : (H.rows i).selected H.team = some (some mode)) {j : ℕ} (hj : j ≤ (H.rows i).width.val) :
    TransferBank G pin ext width w header u :=
  a.initial.atLowMemory (bitMemory H.rows H.team H.pub H.initial H.bits i mode j) cutoff
    (fun _ ha => (f.bit_low hi sel hj ha).trans (congrFun a.memory.symm _)) a.input a.table

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterAssignment

/-! # Assigning each physical packet bit to exactly one common list or private owner

Shared positions are indexed by the unordered pair of coordinate symbols, including
when both symbols have the same team owner. Local positions are indexed by the
owning team, retaining the complete physical identity of each bit within that team.
Unused slots of the rectangular packet banks have no bit index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Crossing Physical VPVNP.MotifBase
open scoped Classical

variable {n d blocks b h K s D : ℕ} {Team : Type*}

/-- One actual payload bit after fixing the selector tuple. Supply lanes use the
selector-dependent width, so unoccupied slots of the physical bank add no choices. -/
abbrev BitIndex (b s : ℕ) (u : Packet n d blocks → Selector n K h) :=
  SingleSlot n d blocks (h*b) ⊕ (Packet n d blocks × Ends n × Fin (h*b)) ⊕
    (Σ p : Packet n d blocks, Σ e : Edge (n+1), Fin (payload (onEdge s) (u p).2 e))

/-- A shared unordered symbol row or an executing private team. -/
abbrev Region (d : ℕ) (Team : Type*) := Sym2 (Fin d) ⊕ Team

/-- Select the abstract vertex at the appropriate end of an antipodal demand wire. -/
def endVertex (e : Ends n) : Vertex (n+1) := if e.2 then stop e.1 else start e.1

/-- Each bit has one routing destination. A crossing supply or singleton uses one common
list even if both endpoint groups belong to the same team. -/
def route {u : Packet n d blocks → Selector n K h} (i : Fin (n+1)) (owner : Fin d → Team) :
    BitIndex b s u → Region d Team
  | .inl z => if z.1.val.1 i = z.1.val.2 i then .inr (owner (z.1.val.1 i))
    else .inl (itemRow i (.inr z))
  | .inr (.inl (p,e,_)) => .inr (owner (vertexLabel p (endVertex e) i))
  | .inr (.inr ⟨p,e,_⟩) => if e.2 = i then .inl (itemRow i (.inl p : Item n d blocks (h*b)))
    else .inr (owner (vertexLabel p e.1 i))

/-- Payload supplied by each common row and private owner, with its exact finite physical indices. -/
abbrev Choices (b s : ℕ) (u : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (owner : Fin d → Team) :=
  (r : Region d Team) → {k : BitIndex b s u // route i owner k = r} → Bool

/-- The payload lookup always uses the unique owner of this physical bit. -/
def lookup {u : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {owner : Fin d → Team}
    (choices : Choices b s u i owner) (k : BitIndex b s u) : Bool :=
  choices (route i owner k) ⟨k,rfl⟩

/-- Distribute and recombine the finite bits without duplicating an assignment, also
when distinct group symbols or different packets have the same owner. -/
def bitEquiv (u : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (owner : Fin d → Team) :
    (BitIndex b s u → Bool) ≃ Choices b s u i owner where
  toFun f _ k := f k.val
  invFun := lookup
  left_inv _ := rfl
  right_inv f := by
    funext r ⟨k,hk⟩
    subst r
    rfl

/-- At a fixed selector tuple, flatten the singleton, demand and supply assignments
of a physical path into the disjoint sum of their true indices. -/
def payloadEquiv (u : Packet n d blocks → Selector n K h) :
    ((SingleSlot n d blocks (h*b) → Bool) × (Packet n d blocks → Ports (fun _ : Ends n => h*b)) ×
      (∀ p, (packetNetwork D b s (u p)).Assignment)) ≃ (BitIndex b s u → Bool) where
  toFun bits k := match k with
    | .inl z => bits.1 z
    | .inr (.inl (p,e,j)) => bits.2.1 p e j
    | .inr (.inr ⟨p,e,j⟩) => bits.2.2 p e j
  invFun f := (fun z => f (.inl z),fun p e j => f (.inr (.inl (p,e,j))),fun p e j => f (.inr (.inr ⟨p,e,j⟩)))
  left_inv _ := rfl
  right_inv f := by
    funext k
    rcases k with z | (⟨p,e,j⟩|⟨p,e,j⟩) <;> rfl

variable {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- The same choices as an entire physical path, with one selector per packet and one
payload bit at its routed common list or private team. The chosen coordinate depends
on the selectors, and the internal cell assignments are carried through unchanged. -/
abbrev DistributedPath (n d blocks b h K s : ℕ) (owner : Fin d → Team) :=
  (∀ c, N.InsideAssignment cell c) ×
    ((u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) owner)

/-- The same physical choices when the declaration and greedy group owners are
recomputed separately for each selector tuple. -/
abbrev AdaptiveDistributedPath (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :=
  (∀ c, N.InsideAssignment cell c) ×
    ((u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) (owners u))

/-- Bijection used in the global sum over passing computations. There is one choice of
all routed and local payloads for each selector tuple and physical path, and conversely. -/
def adaptivePathEquiv (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :
    Path N cell n d blocks b h K s ≃ AdaptiveDistributedPath N cell n d blocks b h K s owners where
  toFun a :=
    let u := a.2.2.2.1
    let f := (payloadEquiv (D := D) (b := b) (s := s) u) (a.2.1,a.2.2.1,a.2.2.2.2)
    (a.1,⟨u,bitEquiv u (chosen b s u) (owners u) f⟩)
  invFun a :=
    let u := a.2.1
    let z := (payloadEquiv (D := D) u).symm (lookup a.2.2)
    (a.1,z.1,z.2.1,⟨u,z.2.2⟩)
  left_inv a := rfl
  right_inv a := by
    rcases a with ⟨inside,u,bits⟩
    let W := payloadEquiv (D := D) (b := b) (s := s) u
    let R := bitEquiv (b := b) (s := s) u (chosen b s u) (owners u)
    change ((inside,⟨u,R (W (W.symm (R.symm bits)))⟩) : AdaptiveDistributedPath N cell n d blocks b h K s owners) = _
    rw [W.apply_symm_apply,R.apply_symm_apply]

/-- Specialization to a fixed grouping of symbols into physical teams. -/
def pathEquiv (n d blocks b h K s : ℕ) (owner : Fin d → Team) :
    Path N cell n d blocks b h K s ≃ DistributedPath N cell n d blocks b h K s owner :=
  adaptivePathEquiv N cell n d blocks b h K s (fun _ => owner)

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI

end
