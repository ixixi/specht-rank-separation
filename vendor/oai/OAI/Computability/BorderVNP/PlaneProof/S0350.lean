module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0301
public import OAI.Computability.BorderVNP.PlaneProof.S0340
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0341
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0281
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0322
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0342

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedBoundary

/-! # The admissible assigned boundary of the compiled site epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- All boundary route columns at the actual outer depth, including holes and active moves. -/
noncomputable abbrev Pins (start : ℕ) (shape : ℕ → Shape) (w t : ℕ) :=
  RouteRows.Pins (allowedMoves (Cube D) S.budget) (Fintype.card (Cube D)) (depth S start t+1)
    (shape t).sites (shape t).edges w

variable {S} {start : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {w : ℕ}

/-- The actual assigned route columns and the expanded physical record cap on each tile.
The witness keeps the same prior and payload fields when this pack enters a subdivision. -/
structure Good (budget : ℕ → ℕ) (t : ℕ) (a : State S start P bits shape (Pins S start shape w) t) : Prop where
  ready : RouteRows.Ready (factorEnum D) a.pack a.route a.rows a.dummy a.words
  expanded : ∃ r : RecordData a.pack.layout, ∀ tile, localRecords a.pack.layout true r.prior r.payload
    (fun v => reduceMove (depth S start t) (a.route.origin v) = tile) ≤ budget t

variable {budget : ℕ → ℕ} {t T : ℕ} (deep : S.floor+1+S.drop*T ≤ start)
    (ht : t<T) (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)

/-- Actual incoming fields, at the starting level used in the inner site execution. -/
theorem inputFields :
    ∃ fields : ∀ i, RecordData (c i).val.pack.layout, ∀ i tile, localRecords (c i).val.pack.layout true
      (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high (offset S start t)) ((routes deep ht c i).origin v) = tile) ≤ budget t := by
  choose fields within using fun i => (c i).property.expanded
  refine ⟨fields,fun i => ?_⟩
  let r := (c i).val.route
  let h := (levels S deep ht).2.2.symm
  exact RecordData.transfer_site_cap h.symm rfl (reindexRoutes_heq h r) (fields i) true (budget t) (within i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedBoxRate

/-! # Fixed common header and immutable body lengths for the original private tapes

The scalar field count of the body is linear in the initial fine-site and channel capacities.
Every wire operand is relative to this site. Its binary length therefore fits the ordinary
machine width uniformly in the number of processors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0301 (batch_mono)

/-- Capacity of the private one-copy tape's relative addresses and its stored fine factors.
The incoming bank counts both ends of each possible directed channel and the single grouped port. -/
noncomputable def seedBoxCapacity (n r q depth degree : ℕ) :=
  5*seedSiteCapacity n r q depth + GridHosts.inputBlockWidth r n q depth +
    2*degree*seedChannelWidth n r q depth

/-- The actual padded route budget controls all relative indices in the one-copy body. -/
theorem seedBoxCapacity_le (n r q depth degree : ℕ) :
    seedBoxCapacity n r q depth degree ≤ (11+2*degree)*seedChannelWidth n r q depth := by
  have h := seed_capacity_le n r q depth
  unfold seedBoxCapacity
  nlinarith only [Nat.mul_le_mul_left 5 h.2,h.1]

private theorem box_bounds {n r q depth degree : ℕ} (hn : 8 ≤ n) (hr : 1 ≤ r)
    (cap : seedBoxCapacity n r q depth degree ≤ n) :
    BottomGridBank.bodyBudget (seedBoxCapacity n r q depth degree) ≤
      (4*(1+19*(11+2*degree)))*(seedChannelWidth n r q depth+1)*logWidth r n := by
  let C := seedChannelWidth n r q depth
  let K := seedBoxCapacity n r q depth degree
  let L := logWidth r n
  have bits := (Nat.size_le_size (max_le hn cap)).trans (CellMacro.Generator.size_le_logWidth n r hr)
  have length : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hcap := seedBoxCapacity_le n r q depth degree
  change K ≤ (11+2*degree)*C at hcap
  have hbase : 1+19*K ≤ (1+19*(11+2*degree))*(C+1) := by nlinarith only [hcap]
  have hbits : 2*(max 8 K).size+2 ≤ 4*L := by change (max 8 K).size ≤ L at bits; omega
  exact (Nat.mul_le_mul hbase hbits).trans_eq (by ring)

/-- Instantiate the original tape rate with the actual length formula for the stored
one-copy Boolean factors and the three-field weighted-occurrence sidecar. Both the
individual two-processor delivery and the simultaneous storage of every original site
hold for one common width fixed solely by the dimensions. -/
theorem eventually_padded_seed_description {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q degree headerFactor : ℕ) [NeZero q] :
    ∃ ω B : ℝ, 0 < ω ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      let H := headerFactor*logWidth r n
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth H (BottomGridBank.bodyBudget cap)
      let V := GridHosts.tileCount q depth
      cap ≤ n ∧ (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^4 ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^4 ∧ dB ≤ literal α n/2 ∧
        ∀ K, K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,tapes⟩ := eventually_seed_tapes hα hα' hτ hτ' q 1
  let A := max headerFactor (4*(1+19*(11+2*degree)))
  obtain ⟨B,hB,rates⟩ := tapes A
  obtain ⟨v,hv,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget 3 (show (0:ℝ)<1/10 by norm_num)
  let ω := min (min u v) w
  let C : ℝ := (11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))
  have hg := eventually_rpow_gap (show 1/10+τ/20+1/10 < (1:ℝ) by linarith) C
  refine ⟨ω,B,lt_min (lt_min hu hv) hw,hB,?_⟩
  filter_upwards [rates,seed,poly,hg,eventually_ge_atTop 8] with n rateN seedN polyN absorb hn
  intro r hr rmax depth hd H cap dB V
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sm := (seedN r hr (batch_mono hn1 ((min_le_left _ _).trans (min_le_right _ _)) rmax) depth hd).1
  have log := polyN r hr (batch_mono hn1 (min_le_right _ _) rmax)
  have capBound : cap ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      (cap:ℝ) ≤ (11+2*(degree:ℝ))*seedChannelWidth n r q depth := by exact_mod_cast seedBoxCapacity_le n r q depth degree
      _ ≤ C*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(1/10:ℝ) := by
        apply (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ 11+2*(degree:ℝ))).trans
        dsimp only [C]
        calc
          _ = ((11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20))*(logWidth r n:ℝ)^3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left log (by positivity)
      _ = C*(n:ℝ)^(1/10+τ/20+1/10) := by rw [Real.rpow_add hn0 (1/10+τ/20) (1/10)]; ring
      _ ≤ _ := by simpa only [Real.rpow_one] using absorb
  have head : H ≤ A*(logWidth r n)^1 := by
    rw [pow_one]
    exact Nat.mul_le_mul_right _ (le_max_left ..)
  have body : BottomGridBank.bodyBudget cap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^1 := by
    rw [pow_one]
    exact (box_bounds hn hr capBound).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have run := rateN r hr (batch_mono hn1 ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd H
    (BottomGridBank.bodyBudget cap)
  have one := run 1 head body
  exact ⟨capBound,one.1,one.2.1,one.2.2.1,fun K => (run K head body).2.2.2⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorBudget

/-! # Valid sparse exterior bursts obey the original native square-root and tape budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open Filter TeamScales CellMacro CellMacro.Generator CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0330 (compact_digits small_width)

/-- Word count and true transition cutoff for each physical compressed external burst. -/
def PrivateCallsAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w p U : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0<w → w≤n →
    ∀ (D : Directory) (f : Field), f.width+f.tail.length ≤ E → Ordered f.width 0 f.spans →
    (∀ z ∈ f.spans, 0<z.bits.length) →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
    (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
    (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
    (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ width n (1/2) ∧ clock w D p f ≤ n^25

private theorem spans_size (ss : List Span) (width pos : ℕ) (ordered : Ordered width pos ss) :
    pos+(ss.map (fun s => s.bits.length)).sum ≤ width := by
  induction ss generalizing pos with
  | nil => simpa [Ordered] using ordered
  | cons s ss ih =>
    have h := ih s.stop ordered.2
    have start := ordered.1
    simp only [List.map_cons,List.sum_cons,Span.stop] at h ⊢
    omega

private theorem span_count (ss : List Span) (positive : ∀ s ∈ ss, 0<s.bits.length) :
    ss.length ≤ (ss.map fun s => s.bits.length).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have a := positive s List.mem_cons_self
    have b := ih (fun x hx => positive _ (List.mem_cons_of_mem _ hx))
    simp; omega

/-- Per-cell compact payload, using the binary width of actual gaps and avoiding
an extra factor of the external RAM word width on the square-root probe bound. -/
theorem Field.bytes_le (e : Field) {E L : ℕ} (bound : e.width+e.tail.length ≤ E) (digits : e.width.size ≤ L)
    (ordered : Ordered e.width 0 e.spans) (positive : ∀ s ∈ e.spans, 0<s.bits.length) :
    e.bytes.length ≤ 8*(E+1)*(L+1) := by
  have length := encode_length e.tail e.spans ordered (Nat.lt_size_self e.width)
  have total := spans_size e.spans e.width 0 ordered
  have count := (span_count e.spans positive).trans (by simpa only [Nat.zero_add] using total)
  have product := Nat.mul_le_mul (show 2*e.width.size+4 ≤ 4*(L+1) by omega)
    (show e.spans.length+1 ≤ E+1 by omega)
  have paid : E ≤ (E+1)*(L+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  change (encode e.width e.tail 0 e.spans).length ≤ _
  rw [show 4*(L+1)*(E+1)=4*((E+1)*(L+1)) by ring] at product
  rw [Nat.mul_assoc]
  omega

/-- With the genuine typed-directory compiler and RLE restorer installed,
the same uniform `n^(1/2)` word and `n^25` transition bounds follow from the
local expanded dimensions. This covers arbitrary gap positions and report bits. -/
theorem eventually_private_cell (A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p U : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      M ≤ width n (1/5) → E ≤ width n (1/4) → 0<w → w≤n →
      ∀ (D : Directory) (f : Field), f.width+f.tail.length ≤ E → Ordered f.width 0 f.spans →
      (∀ s ∈ f.spans, 0<s.bits.length) →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
      (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ width n (1/2) ∧ clock w D p f ≤ n^25 := by
  obtain ⟨K,g,_,_,compile⟩ := CellPrivate.translateClock_physical A T B j 10 1 H R k
  let e := max 1 (max j g)
  let W := B+2
  let P := (8*A+4)*(4*W+4)+9
  let C := K+42*P+140
  obtain ⟨ω,hω,physical⟩ := eventually_compiled_load_log A C e
  refine ⟨ω,hω,?_⟩
  filter_upwards [physical,eventually_ge_atTop 1] with n budget hn
  intro r M E w p U hr batch hM hE hw hwn D f he order positive static compact rec report mass raw rawDigits fmt tabs widths
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := logWidth r n+1
  have x1 : 1≤X := by dsimp [X]; omega
  have l1 : 1≤L := by dsimp [L]; omega
  have y1 : 1≤Y := by dsimp [Y]; omega
  have pow1 : 1 ≤ L^e := Nat.one_le_pow _ _ l1
  have powL : L ≤ L^e := by simpa using Nat.pow_le_pow_right l1 (le_max_left 1 (max j g))
  have hJ := Nat.pow_le_pow_right l1 ((le_max_left j g).trans (le_max_right 1 _))
  have hG : L^g ≤ L^e := Nat.pow_le_pow_right l1 ((le_max_right j g).trans (le_max_right 1 _))
  have mn := hM.trans (small_width hn _ (by norm_num))
  have en := hE.trans (small_width hn _ (by norm_num))
  have cubic := compact_digits hr mn en
  have work := compile D p M E U (4*X^3) L l1 static mass raw rawDigits compact (by simpa only [pow_one,X,L] using cubic) fmt tabs widths
  have tr := work.trans (Nat.mul_le_mul (Nat.mul_le_mul_left K (Nat.pow_le_pow_right x1 (show 63≤96 by decide))) hG)
  have scalar (v : ℕ) (hv : v ∈ Packet.words D p) : v.size ≤ W*L^e := by
    have lim := Packet.words_bounded _ _ raw v hv
    rcases max_choice 3 U with h|h
    · rw [h] at lim
      have b : (3:ℕ).size ≤ W := by change 2≤B+2; omega
      exact (Nat.size_le_size lim).trans (b.trans (Nat.le_mul_of_pos_right _ pow1))
    · rw [h] at lim
      exact (Nat.size_le_size lim).trans ((Nat.le_succ _).trans (rawDigits.trans (Nat.mul_le_mul (Nat.le_add_right ..) hJ)))
  have pay := Packet.input_length_from_static D p f.bytes static mass scalar
  have digits : f.width.size ≤ logWidth r n := (Nat.size_le_size ((Nat.le_add_right ..).trans (he.trans en))).trans (size_le_logWidth n r hr)
  have ext := f.bytes_le he digits order positive
  change f.bytes.length ≤ 8*(E+1)*L at ext
  have large : E+1 ≤ Y := by dsimp [Y]; omega
  have pp : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have p1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 large) powL
  have pf : 4*(W*L^e)+4 ≤ (4*W+4)*L^e := by rw [Nat.add_mul (4*W) 4, Nat.mul_assoc 4 W]; omega
  have mp := Nat.mul_le_mul (Nat.mul_le_mul_left (8*A+4) pp) pf
  have yz : 1 ≤ Y*L^e := y1.trans (Nat.le_mul_of_pos_right _ pow1)
  have hpay : (Packet.input D p f.bytes).length ≤ P*(Y*L^e) := by
    change _ ≤ (8*A+4)*(M+1)^2*(4*(W*L^e)+4)+1+f.bytes.length at pay
    rw [show (8*A+4)*Y*((4*W+4)*L^e)=(8*A+4)*(4*W+4)*(Y*L^e) by ring] at mp
    have exBound := ext.trans p1
    rw [Nat.mul_assoc 8] at exBound
    dsimp only [P]; rw [Nat.add_mul]; omega
  have sc := Private.restore_cost_le f.width 0 f.tail f.spans order positive
  change f.restoreCost ≤ _ at sc
  have xp := Nat.pow_le_pow_right x1 (show 3≤96 by decide)
  have root : f.width+f.tail.length+1 ≤ X := by dsimp [X]; omega
  have re := sc.trans (Nat.mul_le_mul_left 100 ((Nat.pow_le_pow_left root 3).trans xp))
  have scale := Nat.le_mul_of_pos_right (X^96) pow1
  have yx := (Nat.pow_le_pow_left (show M+1≤X by dsimp [X]; omega) 2).trans (Nat.pow_le_pow_right x1 (by decide : 2≤96))
  have lin : X ≤ X^96 := by simpa using Nat.pow_le_pow_right x1 (by decide : 1≤96)
  have ex : E ≤ X := by dsimp [X]; omega
  have scale1 := x1.trans (lin.trans scale)
  have yg : Y ≤ 3*X^96 := by dsimp [Y]; omega
  have metaBound : (Packet.bits D p).length ≤ (Packet.input D p f.bytes).length := by simp [Packet.input,RationalHitting.StackLanguage.codeWord_length]; omega
  have mt := metaBound.trans (hpay.trans (Nat.mul_le_mul_left P (Nat.mul_le_mul_right (L^e) yg)))
  have length := expand_length f.tail f.spans order
  have dense : f.values.length ≤ E := by change (expand _ _ _ _).length ≤ _; omega
  have paid : f.restoreCost+CellPrivate.translateClock D p+14*(Packet.bits D p).length+12*f.values.length+22 ≤ C*X^96*L^e := by
    have regroup (p x l : ℕ) : p*(3*x*l)=3*(p*(x*l)) := by ring
    rw [regroup] at mt
    rw [Nat.mul_assoc K] at tr
    have combine (k p x l : ℕ) : (k+42*p+140)*x*l=k*(x*l)+42*(p*(x*l))+140*(x*l) := by ring
    rw [show C=K+42*P+140 from rfl,combine]
    omega
  obtain ⟨q,h⟩ := budget r M E w p hr batch hM hE hw hwn D static compact rec report _ _
    (by simpa only [Nat.mul_assoc,L,Y] using hpay.trans (Nat.mul_le_mul_right _ (show P≤C by dsimp [C]; omega))) paid
  refine ⟨q,?_⟩
  dsimp only [clock]
  have eq := CompactPacket.packet_work D p (f.restoreCost+CellPrivate.translateClock D p) f.values
  dsimp only at eq
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkRound

/-! # Arithmetic widths of the actual selected sewing step

The previous full extents are the work fields of retained sites. Origin,
terminal and paid sites instead receive the intrinsic work of their accepted
histogram. The same fixed circuit works for every physical stage and every
selected branch in its rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open InheritedProfile BankJoint ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s n ne np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
variable (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)
variable (oldID : p.layout.Site ↪ Fin s)
local notation3 "G₀" => (output e p bin perm positive first q).layout
variable (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

local notation3 "installed" => roundSites e p bin perm positive first q binName position (siteRows e p oldID seed)
  edgeID portID old cuts

/-- For every physical site, its program's literal work prefix is exactly the
routed previous extent or the template work computed from this histogram. -/
theorem installed_work (v : (G₀).Site) : (installed v).work =
    Sum.elim (fun t => (old t).size) (fun z => intrinsicWork e (blocks p.layout bin perm m z.1) (q z.1).val z.2) v := by
  rcases v with t | ⟨a,⟨⟩ | t | ⟨i,t⟩⟩
  · rfl
  · exact (work_profile e _ _ (profileCounts_total e _ q a) (.inl ())).symm
  · exact (work_profile e _ _ (profileCounts_total e _ q a) (.inr t)).symm
  · exact (PaidSite.raw_work e i t _ _).symm

variable {σ : Type*} [Fintype σ] (prev : Frame σ (Fin s × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))

/-- Construct the actual work table using only the previous extent words and
the current matched/profile count words. The gates precede every choice of
physical pack, saved histogram, cut ordering and installed site program. -/
theorem exists_round :
    ∃ f : Frame σ (Fin (siteCapacity e s n) × Fin w),
      f.size ≤ prev.size + counts.size + 2 + Fintype.card A * birthNodes e * (100*(w+1)^2) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
        (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
        (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ) (oldID : p.layout.Site ↪ Fin s)
        {ne np : ℕ} (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
        (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice) (x : σ → Bool),
        let state := roundSites e p bin perm positive first q binName position (siteRows e p oldID seed)
          edgeID portID old cuts
        Covers oldID (fun v => (old v).size) prev x →
        (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
        (∀ v, (state v).size < 2^w) → Covers (siteRows e p oldID seed) (fun v => (state v).work) f x := by
  obtain ⟨born,hs,hborn⟩ := exists_birth e counts
  refine ⟨route e seed prev born,?_,?_⟩
  · have h := route_size e seed prev born
    omega
  · intro P _ bits p bin perm positive first q binName position oldID ne np edgeID portID old cuts x state hp hc room
    let newWork (a : A) (v : TemplateSite e) := intrinsicWork e (blocks p.layout bin perm m a) (q a).val v
    have hwork (v) : (state v).work = Sum.elim (fun t => (old t).size) (fun z => newWork z.1 z.2) v :=
      installed_work e seed p bin perm positive first q binName position oldID edgeID portID old cuts v
    have hnew (a : A) (v : TemplateSite e) : value (fun j => born.eval x ((a,v),j)) = newWork a v := by
      have h := hborn x a v
      dsimp only [Function.comp_def] at h
      simp only [hc,Option.elim_none,Option.elim_some] at h
      apply h
      have hwork' := hwork (.inr ⟨a,v⟩)
      change (state (.inr ⟨a,v⟩)).work = newWork a v at hwork'
      exact hwork'.symm.trans_lt ((Nat.le_add_right _ _).trans_lt (room (.inr ⟨a,v⟩)))
    exact (funext hwork).symm ▸ route_covers e seed prev born p oldID x (fun t => (old t).size) newWork hp hnew

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkDirectory

/-! # Shared permanent work and extent columns

One shared work circuit and one virtual endpoint scan feed all row additions.
Their old-work outputs are retained directly alongside the computed extent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork Word
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0341 (operands)
open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : Fields s m n C d k w σ) (work : Frame σ (Fin s × Fin w))

/-- The current generation stores the work prefix and full extent in each
named site row. The work gates and incidence scan are run only once. -/
theorem exists_directory :
    ∃ f : Frame σ (Fin s × Bool × Fin w),
      f.size ≤ work.size + (Views.frame F).size + 1 + s*3*(100*(w+1)^2) ∧
      (∀ x i j, f.eval x (i,false,j) = work.eval x (i,j)) ∧
      ∀ x i, let a := value (fun j => work.eval x (i,j))
        let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
        a+b < 2^w → value (fun j => f.eval x (i,true,j)) = a+b := by
  let args := operands F work
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  obtain ⟨add,hs,hf⟩ := exists_words (Frame.initial (id : Fin s × Bool × Fin w → _)) id (fun _ => expr)
  let pick (z : Fin s × Bool × Fin w) : (Fin s × Bool × Fin w) ⊕ (Fin s × Fin w) :=
    if z.2.1 then .inr (z.1,z.2.2) else .inl z
  let f := (add.withInput.select pick).subst args
  have cost : add.size ≤ 1+s*3*(100*(w+1)^2) := by simpa [expr,WidthExpr.nodes] using hs
  refine ⟨f,?_,?_,?_⟩
  · simp only [f,args,operands,Frame.subst_size,Frame.select_size,Frame.withInput_size,parallelFrame_size]
    omega
  · intro x i j
    simp [f,pick,args,operands]
  · intro x i a b fit
    let env (t : Bool) := value (fun j => args.eval x (i,t,j))
    have ha : env false = a := by simp [env,args,a,operands]
    have hb : env true = b := by simp [env,args,b,operands]
    have he : expr.eval env = a+b := by simp [expr,WidthExpr.eval,Op.apply,ha,hb]
    have h := hf (args.eval x) i
    simp only [Frame.initial_eval,id_eq] at h
    have hg : expr.Fits w env := ⟨value_lt _,value_lt _,he.trans_lt fit⟩
    simpa only [f,pick,Frame.subst_eval,Frame.select_eval,ite_true,Frame.withInput_eval_inr] using (h hg).trans he

/-- Read the two stored fields as separate gate outputs without recompiling them. -/
noncomputable def column (f : Frame σ (Fin s × Bool × Fin w)) (extent : Bool) : Frame σ (Fin s × Fin w) :=
  f.select fun z => (z.1,extent,z.2)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Live and vacant words of both columns agree with the actual sparse site
program and physical endpoints. -/
theorem directory_covers {x : σ → Bool} (rep : Views.EndpointData N F siteID edgeID portID x)
    (state : N.Site → Site) (hin : ∀ v, (state v).incoming = incoming N v)
    (old : Covers siteID (fun v => (state v).work) work x) (room : ∀ v, (state v).size < 2^w)
    (f : Frame σ (Fin s × Bool × Fin w)) (hw : ∀ i j, f.eval x (i,false,j) = work.eval x (i,j))
    (he : ∀ i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,true,j)) = a+b) :
    Covers siteID (fun v => (state v).work) (column f false) x ∧
      Covers siteID (fun v => (state v).size) (column f true) x := by
  constructor
  · constructor
    · intro v; simpa only [column,Frame.select_eval,hw] using old.live v
    · intro i hi; simpa only [column,Frame.select_eval,hw] using old.hole i hi
  · exact extent_covers N F siteID edgeID portID work rep state hin old room (column f true)
      (by simpa only [column,Frame.select_eval] using he)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankDenseRoundModels

/-! # Exact installed sparse sites on a normalized public crossing step

The selected stage sorts the parallel rectangular cable rows. A stage receipt
certifies their common capacity and occupied ordinals, so each child's program
retains the same incidence order on the normalized input. The physically ordered
layer, new birth programs and subsequent stable save all realize their actual
field tables on every assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening

/-- Reading an identically numbered public directory at an equal rectangle capacity preserves all local values. -/
theorem Site.Models.numbered {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {R : Type*} [AddCommMonoid R] (p : Pack D P bits R)
    (old : p.layout.Edge ↪ Fin m) (new : p.layout.Edge ↪ Fin n) (portID : P ↪ Fin np)
    (v : p.layout.Site) (s : Site) (hs : s.incoming = Inherited.incoming p.layout v)
    (weight : List (Bool × Option ℕ) → R) (hcap : n = m) (hnum : ∀ z, (new z).val = (old z).val)
    (model : s.Models p.layout old portID v hs weight p.table) : s.Models p.layout new portID v hs weight p.table := by
  subst n
  obtain rfl : new = old := DFunLike.ext _ _ fun z => Fin.ext (hnum z)
  exact model

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Shortening Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical

variable {D m k d d' E np : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] [Fintype P] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E) (portID : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (programs : ∀ i, (child i).pack.layout.Site → Site)
    (incomingChild : ∀ i v, (programs i v).incoming = incoming (child i).pack.layout v)
    (values : ℕ → K)
    (models : ∀ i v, (programs i v).Models (child i).pack.layout (rows i) portID v
      (incomingChild i v) (fieldWeight values) (child i).pack.table)

local notation3 "nextPorts" => Parallel.portRows k portID
local notation3 "oldRows" => CutCircuit.denseRows (raw child).layout s.slot

include hcap hslot models in
/-- Parallel embedding and stable dense save preserve the child model at every physically numbered input site. -/
theorem input_models (i : Fin k) (v : (child i).pack.layout.Site) :
    (programs i v).Models s.input.layout oldRows nextPorts ⟨i,v⟩
      ((incomingChild i v).trans (s.input_incoming i v).symm) (fieldWeight values) s.input.table := by
  let t := programs i v
  have hp := Site.Models.parallelPacks (fun j => (child j).pack) rows portID i v t
    (incomingChild i v) (fieldWeight values) (models i v)
  have hin := (incomingChild i v).trans (Parallel.incoming_eq (fun j => (child j).pack.layout) i v).symm
  have hp' := Site.Models.numbered (raw child) (parallelName rows) s.slot nextPorts ⟨i,v⟩ t hin
    (fieldWeight values) hcap hslot hp
  exact Site.Models.densePack (raw child) s.slot nextPorts ⟨i,v⟩ t hin (fieldWeight values) hp'

variable (e : PaidIdentity K D m) (q : s.Index e) (binName : ((I → Deck (d'+1)) × B) → ℕ)
    (position : e.Entry → ℕ) (paid : ∀ i, values (position i) = e.entry i)
    {ns ne : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns) (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (localChild : ∀ i v, (programs i v).Local)

local notation3 "actualCuts" => fun v => Layer.orderedCuts s.input oldRows nextPorts v e s.label s.perm binName s.orient (0,false) q edgeID
local notation3 "install" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts
  (fun v => programs v.1 v.2) actualCuts

include incomingChild localChild in
/-- Finite locality of all actually installed sites in the stable public descriptor order. -/
theorem installed_local (v : (s.result e q).pack.layout.Site) : (install v).Local :=
  roundSites_local e s.input s.label s.perm s.orient (0,false) q binName position oldRows siteID edgeID nextPorts
    _ actualCuts (fun u => (incomingChild u.1 u.2).trans (s.input_incoming u.1 u.2).symm) (fun u => localChild u.1 u.2)
    (fun u => Layer.ordered_perm s.input oldRows nextPorts u e s.label s.perm binName s.orient (0,false) q edgeID) v

include hcap hslot models localChild paid in
/-- Exact physical field table at every site of the selected branch, after the
children were embedded in their actual parallel slots and sorted before crossing. -/
theorem installed_models (v : (s.result e q).pack.layout.Site) :
    let hs := roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts _ actualCuts v
    (install v).Models (s.result e q).pack.layout edgeID nextPorts v hs (fieldWeight values) (s.result e q).pack.table :=
  roundSites_models e s.input s.label s.perm s.orient (0,false) q binName position oldRows siteID edgeID nextPorts
    _ actualCuts (fun u => (incomingChild u.1 u.2).trans (s.input_incoming u.1 u.2).symm) (fun u => localChild u.1 u.2)
    (fun u => Layer.ordered_perm s.input oldRows nextPorts u e s.label s.perm binName s.orient (0,false) q edgeID)
    values paid (fun u => s.input_models rows portID hcap hslot programs incomingChild values models u.1 u.2) v

include hcap hslot models localChild paid in
/-- Saving the attained output at its stable sparse rows preserves the complete
installed programs and their physical local values for the following stage. -/
theorem installed_saved_models (v : (s.result e q).pack.layout.Site) :
    let p := (s.result e q).pack
    let saved := DirectoryCircuit.densePack p edgeID
    let hs := (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts _ actualCuts v).trans
      (dense_incoming p.layout edgeID v).symm
    (install v).Models saved.layout (CutCircuit.denseRows p.layout edgeID) nextPorts v hs (fieldWeight values) saved.table :=
  Site.Models.densePack (s.result e q).pack edgeID nextPorts v (install v) _ (fieldWeight values)
    (s.installed_models rows portID hcap hslot programs incomingChild values models e q binName position paid siteID edgeID localChild v)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenBirthFields

/-! # Scalar locations of the immutable main birth records

The count at word zero precedes the payload. A record's first scalar follows
all words of the preceding records, and its finite column selects the exact
relocation tag and expression from the immutable template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open BankPacket BankJoint Word CellSparse Shortening.StaticRows Crossing ParseBatchSort
open scoped Classical

private theorem tape_split {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) :
    tape rs = .const rs.length :: ((rs.take r.val).flatMap RecordCode.words ++
      (rs[r].words ++ (rs.drop (r.val+1)).flatMap RecordCode.words)) := by
  have h := congrArg (List.flatMap RecordCode.words) (List.take_append_drop r.val rs).symm
  rw [List.flatMap_append,List.drop_eq_getElem_cons r.isLt,List.flatMap_cons] at h
  exact congrArg (List.cons (.const rs.length)) h

/-- Word index of the indicated scalar in the full length-prefixed main-packet tape. -/
def wordIndex {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) (i : Fin rs[r].words.length) :
    Fin (tape rs).length :=
  ⟨((rs.take r.val).flatMap RecordCode.words).length+i.val+1,by
    rw [tape_split rs r]
    simp only [List.length_cons,List.length_append]
    have := i.isLt
    omega⟩

/-- This finite index reads the indicated word of that record, with every prefix and tag included. -/
theorem wordIndex_read {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) (i : Fin rs[r].words.length) :
    (tape rs)[wordIndex rs r i] = rs[r].words[i] := by
  apply Option.some.inj
  change some (tape rs)[(wordIndex rs r i).val] = some rs[r].words[i.val]
  rw [←List.getElem?_eq_getElem (wordIndex rs r i).isLt,←List.getElem?_eq_getElem i.isLt]
  change (tape rs)[((rs.take r.val).flatMap RecordCode.words).length+i.val+1]? = rs[r].words[i.val]?
  rw [tape_split rs r,List.getElem?_cons_succ,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left i.isLt]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    (S : Type*) [Fintype S]

/-- All record slots of the immutable main bank at each seed site. -/
noncomputable abbrev Row := Σ sv : S × TemplateSite e, Fin (rows e first sv.2).length

/-- The single stored record expression at its finite template row. -/
noncomputable def code (r : Row e first S) : RecordCode (Operands e r.1.2) := (rows e first r.1.2)[r.2]

/-- Enumeration of each site's main records in source order, within one complete seed rectangle. -/
noncomputable def rowList : List (Row e first S) :=
  (List.ofFn (Fintype.equivFin (S × TemplateSite e)).symm).flatMap
    (fun z => List.ofFn (fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Row e first S)))

/-- Relocation roles are fixed by the actual immutable seed schema. -/
noncomputable def fieldTags (r : Row e first S) : List Kind := (markedCode (code e first S r)).map Prod.fst

omit [Fintype S] in
private theorem columns (r : Row e first S) : (fieldTags e first S r).length = (code e first S r).words.length := by
  rw [← markedCode_words (code e first S r),List.length_map,fieldTags,List.length_map]

/-- Select exactly the emitted binary scalar of this immutable record. -/
noncomputable def scalar (r : Row e first S) (i : Fin (fieldTags e first S r).length) : Output e first :=
  ⟨r.1.2,wordIndex (rows e first r.1.2) r.2 (Fin.cast (columns e first S r) i)⟩

/-- The frozen record is stored at the exact original compiler word indices. -/
noncomputable def schema (w : ℕ) : Schema (Row e first S) (S × Output e first × Fin w) where
  rows := rowList e first S
  tags := fieldTags e first S
  width _ := w
  pin r i b := (r.1.1,scalar e first S r i,b)

/-- Every scalar selected from the public word frame has its correct fixed relocation role. -/
theorem read {w d : ℕ} (x : Pins (Row e first S) (S × Output e first × Fin w) d → Bool)
    (raw : S → Raw e → ℕ) (h : ∀ a z, value (fun j => x (.inr (a,z,j))) =
      (Packet.fieldList Packet.record (emitted e first (raw a) z.1))[z.2.val]?.getD 0)
    (r : Row e first S) :
    (schema e first S w).read x r =
      marked ((code e first S r).read (fun i => word e (raw r.1.1) (pin e r.1.2 i))) := by
  let vals := fun i => word e (raw r.1.1) (pin e r.1.2 i)
  let c := code e first S r
  let codes := markedCode c
  rw [← markedCode_eval]
  unfold Schema.read
  apply List.ext_getElem
  · simp [schema,fieldTags]
  · intro i hi hj
    let j : Fin (fieldTags e first S r).length := ⟨i,by simpa [schema] using hi⟩
    let k := Fin.cast (columns e first S r) j
    let z := scalar e first S r j
    have hh := (h r.1.1 z).trans (expr_packet e first (raw r.1.1) z).symm
    have hc : expr e first z = c.words[k] := wordIndex_read _ _ _
    have hw : c.words[k] = (codes[i]'(by simpa only [List.length_map,codes,c] using hj)).2 := by
      have hmap := markedCode_words c
      simpa [codes,k,j] using (List.getElem_of_eq hmap.symm (i := i) (by exact k.isLt))
    have hs : value (fun b => x (.inr (r.1.1,z,b))) = (codes[i]'(by simpa only [List.length_map,codes,c] using hj)).2.eval vals :=
      hh.trans (congrArg (WidthExpr.eval vals) (hc.trans hw))
    rw [List.getElem_ofFn,List.getElem_map]
    apply Prod.ext
    · simp [schema,fieldTags]
    · exact hs

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionPrivatePrograms

/-! # Installing every physical private program of an equality-subdivided pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Carry the earlier birth program and its complete observation fibers across the
actual first-hop, last-hop and exterior-port copies at this site. -/
noncomputable def originalLineage (prior : Site.Lineage (incoming N v)) :
    Site.Lineage (incoming (N.subdivide route) (.inl v)) :=
  ⟨prior.birth,originalProgram N route v oldID newID portID prior.program,
    originalRetention N route v oldID newID portID prior.retention prior.size,rfl⟩

/-- The subdivided pack installs the original endpoint programs at retained sites
and the one-row equality program at every actual intermediate hop. -/
noncomputable def subdividePrivatePrograms (prior : Site.Programs N) : Site.Programs (N.subdivide route)
  | .inl v => originalLineage N route v oldID newID portID (prior v)
  | .inr j => relayLineage N route newID portID j

/-- Every retained original site still points to its own original birth program. -/
theorem subdivide_birth (prior : Site.Programs N) :
    (subdividePrivatePrograms N route oldID newID portID prior (.inl v)).birth = (prior v).birth := rfl

/-- Both the inherited birth program and each new equality relay are local. -/
theorem subdivide_birth_local (prior : Site.Programs N) (locality : ∀ v, (prior v).birth.Local)
    (z : (N.subdivide route).Site) :
    (subdividePrivatePrograms N route oldID newID portID prior z).birth.Local := by
  rcases z with v | j
  · exact locality v
  · exact relay_local N route newID portID j

/-- Every new program models exactly its site in the genuine subdivided network,
including the signed and tagged observations of each retained prior program. -/
theorem subdivide_models {R : Type*} [AddCommMonoid R] [One R] (t : N.Tables R)
    (weight : List (Bool × Option ℕ) → R) (unit : weight [] = 1) (prior : Site.Programs N)
    (locality : ∀ v, (prior v).birth.Local)
    (models : ∀ v, (prior v).program.Models N oldID portID v (prior v).size weight t)
    (z : (N.subdivide route).Site) :
    let next := subdividePrivatePrograms N route oldID newID portID prior z
    next.program.Models (N.subdivide route) newID portID z next.size weight (N.subdivideTables route t) := by
  rcases z with v | j
  · exact original_models N route v oldID newID portID t (prior v).program (prior v).size
      ((prior v).retention.locality (locality v)) weight (models v)
  · exact relay_models N route newID portID j weight unit t

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryFlatPrivateSites

/-! # Full private programs on the actual flat ports of an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {K : Type*} {P : Type} [Fintype P] {bits : P → ℕ} {X : Type*} (leaf : X → Pack D P bits K)

/-- Present the initial private banks in the nested child order of the actual history. -/
noncomputable def nestedPrivatePrograms :
    (n : ℕ) → (flat : Fin (k^n) → X) → (∀ i, Site.Programs (leaf (flat i)).layout) →
    Site.Programs (parallelLeaves leaf n (leavesEquiv k _ n flat)).layout
  | 0, _, initial => fun v => (initial 0 v).castWidth (incoming_instances _ _)
  | n+1, flat, initial => fun ⟨j,v⟩ => by
    let sub := fun i : Fin k => fun z => flat (copyIndex k n (i,z))
    let children := fun i : Fin k => (parallelLeaves leaf n (leavesEquiv k _ n (sub i))).layout
    let prior := nestedPrivatePrograms n (sub j) (fun z => initial (copyIndex k n (j,z))) v
    exact prior.castWidth ((Inherited.Parallel.incoming_eq children j v).symm.trans (incoming_instances _ _))

/-- The nested original site names resolve to the original private bank of that flat leaf. -/
theorem nestedPrivatePrograms_birth (n : ℕ) (flat : Fin (k^n) → X)
    (initial : ∀ i, Site.Programs (leaf (flat i)).layout)
    (v : (parallelLeaves leaf n (leavesEquiv k _ n flat)).layout.Site) :
    let u := originalNames leaf n flat v
    (nestedPrivatePrograms leaf n flat initial v).birth = (initial u.1 u.2).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨j,v⟩
    exact ih (fun z => flat (copyIndex k n (j,z))) (fun z => initial (copyIndex k n (j,z))) v

namespace Program

variable {m rounds : ℕ} [NeZero D] {K : Type} [Field K] {I : Type} [Fintype I]
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
    (flat : Fin (k^rounds) → A 0) (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)

/-- The completed inner history's site programs, on the flattened ports of this output epoch. -/
noncomputable def flatPrivatePrograms : Site.Programs (flattenPack rounds (F.terminal flat q).pack).layout := by
  let src := nestedPrivatePrograms (fun z => (view 0 z).pack) rounds flat initial
  let final := F.replayPrivatePrograms store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q
  exact fun v => (final v).castWidth ((incoming_instances _ _).trans (Flat.incoming_eq rounds (F.terminal flat q).pack v).symm)

/-- The flat retained site of each original leaf still executes the private work fiber
of that leaf's very own birth program. -/
theorem flatPrivatePrograms_birth (j : Fin (k^rounds)) (v : (view 0 (flat j)).pack.layout.Site) :
    (F.flatPrivatePrograms store rows number flat initial q
      ((normalizedHosts F (namesStorage F store) flat q).site ⟨j,v⟩)).birth = (initial j v).birth := by
  let leaf := fun z => (view 0 z).pack
  let old := (originalNames leaf rounds flat).symm ⟨j,v⟩
  let src := nestedPrivatePrograms leaf rounds flat initial
  have saved : F.siteStorage store = namesStorage F store := rfl
  have h := F.replayPrivatePrograms_birth store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q old
  rw [saved] at h
  refine h.trans ?_
  have hb := nestedPrivatePrograms_birth leaf rounds flat initial old
  exact hb.trans (congrArg (fun u : (parallelPacks fun i => leaf (flat i)).layout.Site => (initial u.1 u.2).birth)
    ((originalNames leaf rounds flat).apply_symm_apply ⟨j,v⟩))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedHookCode

/-! # Word template for a terminal-side clipped-hook record

One arithmetic record takes the looked-up matched count, a live interval's
ordinal and span, and its canonical virtual wire start. It is exactly the
compressed equality of the terminal's immutable sparse program. Empty spans
retain their encoded ordinal, while no bit is read at that ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open scoped Classical

/-- The four live numeric operands of one hook equality. -/
inductive Arg where | matched | span | ordinal | wire
  deriving DecidableEq

instance : Fintype Arg := ⟨{.matched,.span,.ordinal,.wire},by intro i; cases i <;> simp⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The terminal original row's start per matched block. -/
noncomputable def originalScale := (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin e.count) (.inr (.inl ()))).val *
  (Nat.clog 2 e.count+2*m)

/-- The generated record word tape for one candidate, with exact copy and lane strides. -/
noncomputable def code : RecordCode Arg :=
  let stage := WidthExpr.binary .add (PoolCircuit.scaleExpr .matched (originalScale e)) (.field .ordinal)
  let work := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)
  let cable := WidthExpr.binary .add (PoolCircuit.scaleExpr .matched work) (.field .wire)
  .equal (.const 1) (.field .span) ⟨stage,.const 0,.const 1⟩ ⟨cable,.const 0,.const 1⟩

/-- The compressed tag, copy and span fields and the two three-word ports occupy nine words. -/
theorem code_length : (code e).words.length = 9 := rfl

/-- Fixed straight-line node count for the nine payload fields. -/
noncomputable def nodes := ∑ j : Fin 9, ((code e).words[j.val]'(j.isLt.trans_eq (code_length e).symm)).nodes

/-- The two address additions are the only arithmetic which needs headroom beyond the four inputs. -/
theorem words_fit (w : ℕ) (x : Arg → ℕ) (h : ∀ i,x i < 2^w) (hone : 1 < 2^w)
    (hstage : originalScale e*x .matched+x .ordinal < 2^w)
    (hwire : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*x .matched+x .wire < 2^w) :
    ∀ expr ∈ (code e).words,expr.Fits w x := by
  have hs := PoolCircuit.scale_fits w x .matched (originalScale e) (h _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hstage)
  have hc := PoolCircuit.scale_fits w x .matched (Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m))
    (h _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hwire)
  change ∀ expr ∈ ([WidthExpr.const 1,.const 1,.field .span,
    .binary .add (PoolCircuit.scaleExpr .matched (originalScale e)) (.field .ordinal),.const 0,.const 1,
    .binary .add (PoolCircuit.scaleExpr .matched (Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)))
      (.field .wire),.const 0,.const 1] : List (WidthExpr Arg)),expr.Fits w x
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    WidthExpr.Fits,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply]
  exact ⟨hone,hone,h _,⟨hs,h _,hstage⟩,Nat.two_pow_pos _,hone,⟨hc,h _,hwire⟩,Nat.two_pow_pos _,hone⟩

/-- The mathematical four-field row for a clipped hook whose physical destination owns the terminal. -/
def fields (j span ordinal wire : ℕ) : Arg → ℕ
  | .matched => j | .span => span | .ordinal => ordinal | .wire => wire

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S) {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (binName : S → ℕ) (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) (src : Bool)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "edge₀" => seedHook e p bin perm a d z src

/-- At the actual live matched cable this word template decodes to the physical
terminal-side hook equality, including its original row ordinal and the true
incident word start. -/
theorem read_record :
    let desc := descriptor p.layout bin perm m binName z (some (d,true))
    let v := (G₀).dst edge₀
    let wire := wireStart G₀ edgeID portID v ⟨edge₀,.inr rfl⟩
    (code e).read (fields j₀ desc.span desc.ordinal wire) =
      terminalHook e p bin perm positive first q a id work₀ siteID edgeID portID binName d z src := by
  intro desc v wire
  let t := (d,if src then positive z.val else !(positive z.val))
  let node := seedSite e p bin perm positive first q a (.inr (.inl t))
  have hv : v = node := (hook_fields e p bin perm positive first q binName a d z src).2.1
  have off : CellAddresses.siteBase G₀ id v siteID work₀ ⟨v,rfl⟩ = 0 :=
    (congrArg (fun u => CellAddresses.siteBase G₀ id u siteID work₀ ⟨u,rfl⟩) hv).trans
      (profile_start e p bin perm positive first q a siteID (.inr t))
  have hn : ∀ u : Incident G₀ v, (G₀).src u.val ≠ (G₀).dst u.val :=
    hv.symm ▸ profile_noLoop e p bin perm positive first q a (.inr t)
  have hwire := singleton_wire G₀ v work₀ edgeID portID hn ⟨edge₀,.inr rfl⟩
  let L := terminalLayout j₀ m (q a).val
  have stride := terminalStride j₀ m (q a).val (profileCounts_total e _ q a)
  have base : (L.port (.inr (.inl ()))).base = originalScale e*j₀ := by
    simp only [L,BankLayout.port,stride,originalScale]
    ac_rfl
  have work : work₀ v = Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀ := by
    rw [hv]
    change BankCharges.volume e j₀ (q a).val (.inr (.inl t)) = _
    simp only [BankCharges.volume,stride]
    ac_rfl
  simp only [code,RecordCode.read,PortCode.read,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply,fields]
  change _ = Record.equal 1 desc.span
    (desc.terminalPort ⟨CellAddresses.siteBase G₀ id v siteID work₀ ⟨v,rfl⟩+(L.port (.inr (.inl ()))).base,0,1⟩)
    ⟨CellAddresses.wireBase G₀ id v edgeID portID work₀ ⟨v,rfl⟩ ⟨edge₀,.inr rfl⟩,0,1⟩
  rw [off,zero_add,base,hwire,work]
  simp [CutDescriptor.terminalPort,CutDescriptor.slice,wire]

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCompilerRows

/-! # Public and private row bounds fixed by one paid crossing identity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The row shapes needed by the actual packet compiler. Their two size
constants depend only on the chosen paid identity. -/
def Site.CompilerRows (s : Site) : Prop :=
  s.Schema ∧ s.RowBound (16*(e.count+1)) ∧ s.TableBound (tableLimit e)

/-- The degree-three initial table and scalar bottom row bounds instantiate
the joint invariant for any fixed paid identity. -/
theorem Site.CompilerRows.of_initial {s : Site} (h : s.Schema) (hr : s.RowBound 9) (ht : s.TableBound 8) :
    s.CompilerRows e :=
  ⟨h,fun r hx => (hr r hx).trans (by omega),Site.TableBound.of_eight e ht⟩

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- One actual crossing transition preserves the joint compiler bounds,
including the histogram checks, the newly born paid sites, and all staged
old inputs. -/
theorem roundSites_compilerRows (h : ∀ v, (old v).CompilerRows e)
    (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).CompilerRows e :=
  ⟨roundSites_schema e p bin perm positive first q binName position siteID edgeID portID old cuts (fun j => (h j).1) v,
   roundSites_rowBound e p bin perm positive first q binName position siteID edgeID portID old cuts le_rfl
     (fun j => (h j).2.1) v,
   roundSites_tableBound e p bin perm positive first q binName position siteID edgeID portID old cuts
     (fun j => (h j).2.2) v⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
