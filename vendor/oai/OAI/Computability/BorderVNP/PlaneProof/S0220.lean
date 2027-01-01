module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0193
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0213
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0172
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.BorderVNP.PlaneProof.S0189

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBankSitePhysicalHooks

/-! # Terminal hook tests on the canonical sewn assignment

The terminal-side equality descriptors use the true hook cable starts in the
owning cell. Their destination staging area is the terminal bank's original
input row. Thus the tested word is the concatenation in the sewn table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse BankCircuit BankJoint
open scoped Classical

private theorem stage_direct (d : CutDescriptor) (off base stride wire : ℕ) (boxes : List (List Factor))
    (bank : ℕ → Bool) :
    (d.hookRow false 1 ⟨off+base,0,1⟩ ⟨wire,0,1⟩).Valid boxes bank ↔
      (directHook d ⟨wire,0,1⟩ ((⟨base,stride,1⟩ : Port).shift off)).Valid boxes bank := by
  constructor <;> intro h i hi k hk <;> obtain rfl : i = 0 := by omega
  all_goals
    simpa [Port.atBit,CutDescriptor.terminalPort,CutDescriptor.slice,Port.shift] using (h 0 Nat.zero_lt_one k hk).symm

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)
private noncomputable abbrev J := blocks p.layout bin perm m a
variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
variable (aux : (G e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)
variable (W : CellBanks (G e p bin perm positive first q) cell aux)
private noncomputable abbrev raw := physicalRaw e p bin perm positive first q a cell aux siteID edgeID portID boxID

variable (binName : S → ℕ) (siteName : p.layout.Site → ℕ)
private abbrev Old (d : Fin D) := {z : p.layout.Edge // bin z = some (perm d a)}
private noncomputable abbrev tSite (t : Fin D × Bool) := seedSite e p bin perm positive first q a (.inr (.inl t))
private noncomputable abbrev loc := (terminalLayout (J p bin perm (m := m) a) m (q a).val).port (.inr (.inl ()))

/-- The actual incident equality row of the physical hook at its terminal end. -/
noncomputable def terminalHook (d : Fin D) (z : Old p bin perm a d) (src : Bool) : Record :=
  let G := G e p bin perm positive first q
  let u := seedHook e p bin perm a d z src
  let v := incidentSite G u false
  let row := descriptor p.layout bin perm m binName z (some (d,true))
  stagedHookRecord G cell (cell v) edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire G u false) row false
    (loc e p bin perm q a).base

/-- A terminal's own physical hook equalities fill every gathered lane from its
actual network assignment, for arbitrary internal, staged, and supplied bits. -/
theorem terminal_hook_reads (t : Fin D × Bool) (boxes : List (List Factor)) :
    let v := tSite e p bin perm positive first q a t
    let y := W.wires edgeID portID v
    let x := raw e p bin perm positive first q a cell aux siteID edgeID portID boxID
    (∀ d z src, let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
      (d,r.side) = t → (terminalHook e p bin perm positive first q a cell aux siteID edgeID portID binName d z src).Valid
        boxes (W.read v)) ↔
      ∀ k, W.read v ((gatheredPort e x (J p bin perm (m := m) a) (q a).val t).atBit 0 k.val) =
        (bundle p.layout bin perm m positive a).gather (cuts e p bin perm positive first q a y) t k := by
  intro v y x
  let G := G e p bin perm positive first q
  let h (d : Fin D) (z : Old p bin perm a d) (src : Bool) : Port :=
    ⟨cableBase G cell aux edgeID portID (seedHook e p bin perm a d z src) false,0,1⟩
  let atTerm := gatheredPort e x (J p bin perm (m := m) a) (q a).val
  let b := cuts e p bin perm positive first q a y
  have owner (d : Fin D) (z : Old p bin perm a d) (src : Bool) :
      let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
      (d,r.side) = t → incidentSite G (seedHook e p bin perm a d z src) false = v := by
    intro r ht
    exact (hook_fields e p bin perm positive first q binName a d z src).2.1.trans
      (congrArg (tSite e p bin perm positive first q a) ht)
  have hr (d : Fin D) (z : Old p bin perm a d) (src : Bool) :
      let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
      (d,r.side) = t → ∀ k, W.read v ((h d z src).atBit 0 k.val) = hookBit p.layout bin perm m a b d z src k := by
    intro r ht k
    let u := seedHook e p bin perm a d z src
    have hw : G.width u = (layout p.layout bin perm m).width (z.val,some (d,true)) := by cases src <;> rfl
    have read := cable_read G cell aux W edgeID portID u false (Fin.cast hw.symm k)
    rw [owner d z src ht] at read
    change W.read v ((⟨cableBase G cell aux edgeID portID u false,0,1⟩ : Port).atBit 0 k.val) = _
    simp only [Port.atBit,zero_mul,add_zero,mul_one]
    apply read.trans
    cases src <;> rfl
  rw [← directHooksOne_iff p.layout bin perm m binName siteName positive a b h atTerm t boxes (W.read v) hr]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro z
  apply forall_congr'
  intro src
  apply imp_congr_right
  intro ht
  let u := seedHook e p bin perm a d z src
  let r := descriptor p.layout bin perm m binName z (some (d,true))
  let slot := (loc e p bin perm q a).base
  let w := cableBase G cell aux edgeID portID u false
  let pos (s : G.Site) := CellAddresses.siteBase G cell (cell s) siteID aux ⟨s,rfl⟩
  change (r.hookRow false 1 ⟨pos (incidentSite G u false)+slot,0,1⟩ ⟨w,0,1⟩).Valid boxes (W.read v) ↔
    (directHook r ⟨w,0,1⟩ ((⟨slot,m,1⟩ : Port).shift (pos v))).Valid boxes (W.read v)
  rw [owner d z src ht]
  exact stage_direct r (pos v) slot m w boxes (W.read v)

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSegmentJoin

/-!
# Sparse reconstruction of charged cable rows from stable site pointers

All cable endpoints are joined to the site table in one sort-and-scan. Each
row then reads a geometric type and its enabled bit. The output forwards the
original site and width fields and both joined endpoints, so the downstream
pack-motion and histogram circuits share the same public join.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Crossing Cover Epoch Catalog PackMotions PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BigOperators

/-- Stable public cable charge flags together with the original site/cable arrays. -/
abbrev Raw (Data : Type*) (V E k w : ℕ) := Fin E ⊕ PublicEndpoints.Inputs Data V E k w

/-- Joined site fields and the original stable charge flags. -/
abbrev Expanded (Data : Type*) (V E k w : ℕ) := Fin E ⊕ PublicEndpoints.Outputs Data V E k w

/-- Output wires for all actual or reserved rows, with the complete expanded input. -/
abbrev Classified (Data T : Type*) (V E k w : ℕ) :=
  Expanded Data V E k w ⊕ Fin E × (Unit ⊕ T)

variable {Data X T : Type*} [Fintype Data] [Fintype X] [Fintype T] {V E k w : ℕ}

/-- One shared endpoint lookup, with the charge flags forwarded to every local row. -/
noncomputable def expand (Data : Type*) [Fintype Data] {V E k : ℕ} (w : ℕ) (fit : V ≤ 2^k) :
    Frame (Raw Data V E k w) (Expanded Data V E k w) :=
  parallelFrame (Frame.initial Sum.inl) ((PublicEndpoints.join Data w fit).subst (Frame.initial Sum.inr))

/-- Projection from the batched public join to the ordered pair of endpoint records.
Other site fields, including private table pointers, remain in the expanded output. -/
def pairAt (field : X → Data) (i : Fin E) (z : Bool × X) : Expanded Data V E k w :=
  .inr (.inr ((i,z.1),field z.2))

/-- An endpoint-derived type and activity bit at every padded cable row. -/
theorem batch_frames (field : X → Data) (f : Frame (Bool × X) T) (fit : V ≤ 2^k) :
    ∃ g : Frame (Raw Data V E k w) (Classified Data T V E k w),
      g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
        (1+E*(f.size+2*Fintype.card T+3)) ∧
      ∀ x, let y := (expand Data w fit).eval x
        (∀ j, g.eval x (.inl j) = y j) ∧ ∀ i j, g.eval x (.inr (i,j)) =
          (markRow f).eval (Sum.elim (fun _ => x (.inl i)) (y ∘ pairAt field i)) j := by
  let grab (i : Fin E) : Unit ⊕ Bool × X → Expanded Data V E k w :=
    Sum.elim (fun _ => .inl i) (pairAt field i)
  let row (i : Fin E) := (markRow f).subst (Frame.initial (grab i))
  obtain ⟨bank,hb,he⟩ := exists_parallelFrames row
  let all := (bank.select fun ij : Fin E × (Unit ⊕ T) => ⟨ij.1,ij.2⟩).withInput
  refine ⟨all.subst (expand Data w fit),?_,?_⟩
  · have hbank : bank.size ≤ 1 + E*(markRow f).size := by simpa [row] using hb
    have hjoin := PublicEndpoints.join_size (cables := E) Data w fit
    simp only [all, Frame.subst_size,Frame.withInput_size,Frame.select_size,expand,parallelFrame_size,
      Frame.initial_size,zero_add]
    exact Nat.add_le_add hjoin (hbank.trans (Nat.add_le_add_left (Nat.mul_le_mul_left E (markRow_size f)) 1))
  · intro x y
    refine ⟨fun j => ?_,fun i j => ?_⟩
    · simp [all,y,Frame.subst_eval,Frame.withInput_eval_inl]
    · have hr : (Frame.initial (grab i)).eval y = Sum.elim (fun _ => x (.inl i)) (y ∘ pairAt field i) := by
        funext z
        cases z <;> simp [grab,y,expand]
      simp only [Frame.subst_eval,all,Frame.withInput_eval_inr,Frame.select_eval,he,row,hr,y]

/-- Site-field and width values of the shared expansion. -/
theorem expand_join (fit : V ≤ 2^k) (x : Raw Data V E k w → Bool)
    (j : PublicEndpoints.Outputs Data V E k w) :
    (expand Data w fit).eval x (.inr j) = (PublicEndpoints.join Data w fit).eval (x ∘ Sum.inr) j := by
  have hx : (Frame.initial (Sum.inr : PublicEndpoints.Inputs Data V E k w → Raw Data V E k w)).eval x =
      x ∘ Sum.inr := funext fun _ => by simp
  simp [expand,Frame.subst_eval,hx]

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable (pos : N.Site → SurfaceHost (Cube D) (d+1)) (valid : ∀ v, relative d (pos v) ∈ S)
variable (field : FieldBit (↥S) (Cube D) (d+1) → Data)
variable (x : Raw Data V E k w → Bool) (fit : V ≤ 2^k)
variable (names : PublicEndpoints.Represents N site rows dummy (x ∘ Sum.inr))
variable (payload : ∀ v j, x (.inr (.inl (site v,field j))) = siteBits (pos v) (valid v) j)

set_option maxHeartbeats 1000000

include names payload

/-- For a live cable, both looked-up endpoint records are exactly the canonical
geometry of its ordered ends, including their tie-resolved tile addresses. -/
theorem expanded_occupied (e : N.Edge) : (expand Data w fit).eval x ∘ pairAt field (rows e) =
    endpointBits (pos (N.src e)) (pos (N.dst e)) (valid _) (valid _) := by
  have hj := PublicEndpoints.join_occupied N site rows dummy fit names e
  funext z
  rcases z with ⟨side,j⟩
  cases side
  · change (expand Data w fit).eval x (.inr (.inr ((_,false),field j))) = siteBits _ _ j
    rw [expand_join, hj.2.1 (field j)]
    exact payload _ j
  · change (expand Data w fit).eval x (.inr (.inr ((_,true),field j))) = siteBits _ _ j
    rw [expand_join, hj.1 (field j)]
    exact payload _ j

/-- An unused cable has two reads of the same reserved site, independently
of the stored charge bit. The type reader therefore emits no segment there. -/
theorem expanded_unused (i : Fin E) (hi : i ∉ Set.range rows) :
    let v := dummy (Packing.Names.rowSlot i)
    (expand Data w fit).eval x ∘ pairAt field i = endpointBits (pos v) (pos v) (valid v) (valid v) := by
  have hj := PublicEndpoints.join_unused N site rows dummy fit names i hi
  funext z
  rcases z with ⟨side,j⟩
  cases side
  · change (expand Data w fit).eval x (.inr (.inr ((_,false),field j))) = siteBits _ _ j
    rw [expand_join, hj.2.1 (field j)]
    exact payload _ j
  · change (expand Data w fit).eval x (.inr (.inr ((_,true),field j))) = siteBits _ _ j
    rw [expand_join, hj.1 (field j)]
    exact payload _ j

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeUnitStartup

/-! # Joining the actual startup, broadcast and unit selector

The finite table boots its public frame, gathers the processor advice, installs the
extended frame and checks the common header. On a zero tag every returning path
then runs the unit check. Even when the other branch calls private machines, each
return here has empty choice tapes, zero burst charges and positive sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The three fixed startup fragments preceding the first exterior broadcast. -/
def unitStartup : Code := .block [bootFrame,readLiteralAdvice,ExtendedFrame.install]

/-- The true startup and broadcast followed by the selected body. Instantiating
the evaluation body with the static evaluator gives its assembled program. -/
def withStartup (eval : Code) : Code :=
  .block [bootFrame,readLiteralAdvice,ExtendedFrame.install,readBroadcast,select eval]

/-- The generic evaluation body uses the exact assembler order. -/
theorem withStartup_evaluate (epochs groups arguments occurrences : Code) :
    withStartup (evaluate epochs groups arguments occurrences) =
      assemble ExtendedFrame.install epochs groups arguments occurrences := rfl

private theorem linked_iff {eval : Code} {s m es t mt} :
    Runs pub mac (withStartup eval) s m es t mt ↔
      Runs pub mac (.seq unitStartup (.seq readBroadcast (select eval))) s m es t mt :=
  Runs.block_append_iff (a := [bootFrame,readLiteralAdvice,ExtendedFrame.install])
    (b := [readBroadcast,select eval]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private theorem withoutAccept {eval : Code} (he : eval.withoutAccept = true) :
    (withStartup eval).withoutAccept = true := by
  have h : (withStartup unit).withoutAccept = true := by decide
  simpa only [withStartup,select,Code.block,Code.withoutAccept,he,
    show unit.withoutAccept = true by decide] using h

/-- An actual completed startup followed by the physical broadcast and unit test has
the indicated bounded successful run exactly on that test. -/
theorem startup_unit_test (f : BroadcastFrame) (L : Layout) (eval : Code)
    {s m fs a ma} (startRun : Runs pub mac unitStartup s m fs a ma) {ct : ℕ} (cost : traceCost fs ≤ ct)
    (image : f.At (readings pub) (readings ma)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings ma)) (zero : readings ma (f.addr f.partner 0) = 0)
    (frame : Frame L (readings pub) (readings ma)) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (room : L.width ≤ L.count) (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase)
    (pins : L.team = 0 → IdentityFits L w) :
    TestRun pub mac (withStartup eval) s m (ct+(f.readTicks+(2+unitBudget f L)))
      (UnitTest f L ma) (fun z => z.mem = f.copied (readings ma) f.header) := by
  have tail := broadcast_unit f L eval pub mac a ma image fit bits zero frame hs hc room apart pins
  constructor
  · intro ok
    obtain ⟨gs,z,mz,body,bc,image'⟩ := tail.complete ok
    exact ⟨fs++gs,z,mz,linked_iff.mpr (startRun.seq body),
      (Transmission.cost_append fs gs).trans_le (Nat.add_le_add cost bc),image'⟩
  · intro es z mz r
    obtain ⟨t,mt,_,_,_,start,body⟩ := Runs.seq_iff.mp (linked_iff.mp r)
    obtain ⟨_,rfl,rfl⟩ := start.unique_of_deterministic (by decide) startRun
    exact tail.sound body

/-- For the zero reference tag the complete assembled table has exactly the same
returns as replacing its unused evaluation branch by the unit check. -/
theorem startup_zero_runs_iff (f : BroadcastFrame) (eval : Code)
    {s m fs a ma} (startRun : Runs pub mac unitStartup s m fs a ma)
    (image : f.At (readings pub) (readings ma)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings ma)) (zero : readings ma (f.addr f.partner 0) = 0)
    {es z mz} :
    Runs pub mac (withStartup eval) s m es z mz ↔ Runs pub mac (withStartup unit) s m es z mz := by
  have pass (e e' : Code) (run : Runs pub mac (withStartup e) s m es z mz) :
      Runs pub mac (withStartup e') s m es z mz := by
    obtain ⟨t,mt,xs,ys,joined,first,tail⟩ := Runs.seq_iff.mp (linked_iff.mp run)
    obtain ⟨_,ht,hm⟩ := first.unique_of_deterministic (by decide) startRun
    subst t
    subst mt
    obtain ⟨u,mu,bs,qs,tails,bc,branch⟩ := Runs.seq_iff.mp tail
    obtain ⟨_,stable,copy⟩ := (readBroadcast_test f pub mac a ma image fit bits).sound bc
    have at0 : (mu f.dst).val = 0 := by
      change readings mu f.dst = _
      change readings mu = f.copied (readings ma) f.header at copy
      rw [copy,←Nat.add_zero f.dst,f.copied_at _ fit.branch,zero]
    obtain ⟨gs,eq,inside⟩ := (select_iff f e u mu stable).mp branch
    have same : Runs pub mac (select e') u mu qs z mz :=
      (select_iff f e' u mu stable).mpr ⟨gs,eq,by simpa only [at0,ite_true] using inside⟩
    exact linked_iff.mpr (Runs.seq_iff.mpr ⟨_,_,xs,ys,joined,first,
      Runs.seq_iff.mpr ⟨_,_,bs,qs,tails,bc,same⟩⟩)
  exact ⟨pass eval unit,pass unit eval⟩

private theorem noBurst {es : List (TeamRAM.Event w)} (h : traceCost es = es.length) :
    ∀ e ∈ es, e.action.extra = 0 := by
  change RAMBuckets.cost _ es = es.length at h
  rw [RAMBuckets.cost_eq_length_add_probes] at h
  have zero : RAMBuckets.probeCount (fun e : TeamRAM.Event w => e.action.extra) es = 0 := by omega
  clear h
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [RAMBuckets.probeCount,Nat.add_eq_zero_iff] at zero
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact zero.1
    · exact ih zero.2 f hf

private theorem positiveWeight {es : List (TeamRAM.Event w)} (h : ∀ e ∈ es, e.sign = .plus) :
    pathWeight es = 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change e.sign.value * pathWeight es = 1
    rw [h e (by simp),ih (fun e he => h e (by simp [he]))]
    rfl

/-- Every accepting trace of the zero-tag unit path obeys the genuine native cutoffs:
the proved tick bound, no external bursts, and zero private choice bits. Its integer
weight is one. -/
theorem startup_unit_effects (eval : Code) {s m ct} {ok : Prop} {P : NatState → Prop}
    (test : TestRun pub mac (withStartup eval) s m ct ok P)
    (zero : ∀ {es z mz}, Runs pub mac (withStartup eval) s m es z mz →
      Runs pub mac (withStartup unit) s m es z mz)
    (x : Returns (withStartup eval) pub mac s m) : Within ct 0 0 x.val.1 ∧ pathWeight x.val.1 = 1 := by
  have r := zero x.property
  obtain ⟨ys,t,mt,run,cap,_⟩ := test.complete (test.sound x.property).1
  have same := (r.unique_of_deterministic (by decide) (zero run)).1
  have unsigned := r.unsigned_events (by decide)
  refine ⟨⟨same ▸ cap,fun e he => ?_,fun e he => ?_⟩,positiveWeight (fun e he => (unsigned e he).2)⟩
  · exact (noBurst (r.deterministic_cost (by decide)) e he).le
  · rw [(unsigned e he).1]; rfl

/-- With a genuine zero-tag dispatch, the signed charged machine value on its actual
processor-header initialization is the zero-one indicator of its complete test. -/
theorem startup_unit_nativeValue {L : Layout} (fields : ProcessorFields L) (eval : Code)
    (hc : eval.withoutAccept = true) (s : Bank w) {ct ticks burst clock : ℕ} (tickFit : ct ≤ ticks) {ok : Prop} [Decidable ok]
    {P : NatState → Prop}
    (test : TestRun pub mac (withStartup eval) s (processorMemory fields w) ct ok P)
    (zero : ∀ {es z mz}, Runs pub mac (withStartup eval) s (processorMemory fields w) es z mz →
      Runs pub mac (withStartup unit) s (processorMemory fields w) es z mz) :
    nativeValue (processorMachine (withStartup eval) pub mac s fields) ticks burst clock =
      if ok then 1 else 0 := by
  let T := Returns (withStartup eval) pub mac s (processorMemory fields w)
  have lim (x : T) : Within ticks burst clock x.val.1 := by
    have h := (startup_unit_effects eval test zero x).1
    exact ⟨h.cost.trans tickFit,fun e he => (h.length e he).trans (Nat.zero_le _),
      fun e he => (h.choices e he).trans (Nat.zero_le _)⟩
  have sub : Subsingleton T := by
    constructor
    intro x y
    obtain ⟨he,ht,hm⟩ := (zero x.property).unique_of_deterministic (by decide) (zero y.property)
    exact Subtype.ext (Prod.ext he (Prod.ext ht hm))
  let := Fintype.ofFinite T
  rw [nativeValue_eq_return_sum (withStartup eval) pub mac s fields ticks burst clock (withoutAccept hc) lim]
  change (∑ x : T, pathWeight x.val.1) = _
  simp only [(fun x : T => (startup_unit_effects eval test zero x).2),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  by_cases yes : ok
  · obtain ⟨es,t,mt,r,_,_⟩ := test.complete yes
    let : Unique T := ⟨⟨⟨(es,t,mt),r⟩⟩,fun _ => Subsingleton.elim _ _⟩
    simp [yes,Fintype.card_unique]
  · have : IsEmpty T := ⟨fun x => yes (test.sound x.property).1⟩
    simp [yes]

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w R r t d link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)

/-- On a genuine wired processor input whose reference branch tag is zero, a returning
concrete startup that installed H* and retained the input and frame suffices to compute
the charged value of the complete table. The surviving path tests every incident wire and
the true secondary pin. All counts are at the indicated physical word and clock widths. -/
theorem Wiring.startup_unit_value (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ct ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let initial := processorMemory F w
    ∀ {es a ma}, Runs pub mac unitStartup s initial es a ma → traceCost es ≤ ct →
      F.ContainsInput ma → (∀ i : Fin d, ma (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat) →
      f.At (readings pub) (readings ma) → Frame L (readings pub) (readings ma) → f.Fits w (pub 0).val →
      readings initial (f.addr f.partner 0) = 0 → L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
      (L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) → (L.team = 0 → IdentityFits L w) →
      ct+(f.readTicks+(2+unitBudget f L)) ≤ ticks →
      nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
        if LocalUnit u pin advised ext then 1 else 0 := by
  intro f L F initial es a ma startRun cost physical reference image frame fit initZero hs hc room apart pins tickFit
  have hw : 0 < w := by by_contra! hz; obtain rfl := Nat.eq_zero_of_le_zero hz; have := fit.frame; have := fit.out; simp at *; omega
  have partner := f.partner_spec fit.three
  let v : Fin (R+1) := ⟨f.partner,partner.2⟩
  have ne : u ≠ v := fun eq => partner.1 (congrArg Fin.val eq.symm)
  have bits : f.ReferenceBits (readings ma) := by
    intro j hj
    have cap := hj.trans_le fit.cap
    let pos : Fin (r*link) := ⟨j,by simpa [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using cap⟩
    exact (G.read_exterior_val hw u v ne pin ext ibase hbase starbase ma physical pos).trans_lt (Bool.toNat_lt _)
  have zero : readings ma (f.addr f.partner 0) = 0 := by
    have hi := f.addr_lt_input fit partner.2 partner.1 (fit.branch.trans_le fit.cap)
    have lt : f.addr f.partner 0 < F.header.length := by
      rw [F.header_length]
      simpa [f,F,Wiring.transferFrame,Wiring.pinLayout,Layout.stride,Layout.offset,BroadcastFrame.stride,
        Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hi
    exact (congrArg Fin.val ((physical _ lt).trans ((F.containsInput_initial w) _ lt).symm)).trans initZero
  have check := startup_unit_test f L eval startRun cost image fit bits zero frame hs hc room apart pins
  have logical := check.mono le_rfl (G.unitTest_iff u pin advised ext header dst ibase hbase starbase
    ma physical reference hw room) (fun _ h => h)
  exact startup_unit_nativeValue F eval fallsThrough s tickFit logical
    (fun run => (startup_zero_runs_iff f eval startRun image fit bits zero).mp run)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRealizedColumn

/-! # The concrete row expansion and live-column target for the fixed processor

Both equalities refer to the same programmed literals and physical wiring.
Every term records each selected parameter bit and the multiplicity of every
original scalar table position, even if that position contains zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResiduePins ResidueBox MvPolynomial
open scoped Classical BigOperators

variable {E Gadget Edge : Type} [Field E] [Fintype Gadget] [Fintype Edge]
variable {p d k s H Q pin : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]

/-- Output required of the physical processor construction. The same placed
and programmed wiring computes the live universal-machine counts and the
numbered table polynomial. -/
structure RealizedBranchColumn (B : Module.Basis (Fin d) (ZMod p) E) (hQ : 0 < Q)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (pairedTableParameters (k+1) s) →
      MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E)
    (values : Gadget → E) (hd : d ≤ 2^pin) (hH : 2*H < 2^pin)
    (star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H)
    (teamsPred r t link inner : ℕ) (Edge : Type) [Fintype Edge] where
  /-- Literal bits and every real wire index of the programmed processor input. -/
  wiring : TeamContraction.Wiring teamsPred r t ((pairedTableParameters (k+1) s+2)*pin)
    link inner (k+1) Edge
  /-- Choices left free after fixing the substituted pin. -/
  Path : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H → Type
  [pathFinite : ∀ i, Fintype (Path i)]
  /-- Powers and table occurrences seen on each physical assignment. -/
  assigned : ∀ i, Path i → Tally (Fin (teamsPred+1)) (Fin (pairedTableParameters (k+1) s))
    Gadget (Nat.clog 2 (r*(2*k+1)+1))
  /-- Equation (11.2) on the substituted pin. -/
  expansion : ∀ i, numberedSubstituted E k s ord wiring.slot
    ((boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode i) =
      ∑ j, monomial (assigned i j).exponents ((assigned i j).coefficient values)
  /-- Equation (11.3) on the live pin, evaluated by the same literal program. -/
  column : ∀ j, (signedContraction wiring.slot
      ((boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode j) : ZMod p) =
      (if j = star then 1 else 0) + ∑ i, ∑ a, entryWeight p B H Q hQ g
        (assigned i a).exponents i j ((assigned i a).coefficient values)

attribute [instance] RealizedBranchColumn.pathFinite

/-- A realized column would contradict the actual arithmetic branch at its
distinguished pin. The fixed processor must supply both displayed equalities
for this very wiring in order to invoke the contradiction. -/
theorem RealizedBranchColumn.contradiction
    {B : Module.Basis (Fin d) (ZMod p) E} {hQ : 0 < Q}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {g : Fin (pairedTableParameters (k+1) s) →
      MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E}
    {values : Gadget → E} {hd : d ≤ 2^pin} {hH : 2*H < 2^pin}
    {star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H}
    {teamsPred r t link inner : ℕ}
    (col : RealizedBranchColumn B hQ ord g values hd hH star teamsPred r t link inner Edge)
    (fail : ColumnFailure (Pin := Fin ((pairedTableParameters (k+1) s+2)*pin))
      (Wire := Layout.Wire teamsPred r link Edge) B H Q hQ (teamsPred+1) r k s ord g star) : False := by
  obtain ⟨j,hj⟩ := fail col.wiring.slot (boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode
    col.Path (fun i a => (col.assigned i a).exponents)
    (fun i a => (col.assigned i a).coefficient values) col.expansion
  exact hj (col.column j)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMLeadSum

/-! # The lead team's signed native sum and burst-accounted tick cost -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
variable {w : ℕ} {S : Type*}

private def unsigned : TeamRAM.Instr w S → Bool
  | .call .. => false
  | .localStep _ z => z == .plus
  | _ => true

private theorem plain_action (i : TeamRAM.Instr w S) (h : unsigned i = true)
    {a b vs t sign} (ha : i.action = some a) (ht : i.advance b vs = some (t,sign)) :
    a.extra = 0 ∧ sign = .plus := by
  cases i with
  | accept | reject | call => contradiction
  | localStep s z =>
    simp [TeamRAM.Instr.action] at ha
    subst a
    cases b <;> cases vs <;> try contradiction
    simp [TeamRAM.Instr.advance] at ht
    simp_all [unsigned, TeamTranscript.Action.extra]
  | choose f =>
    simp [TeamRAM.Instr.action] at ha; subst a
    cases b with
    | nil => contradiction
    | cons x xs =>
      cases xs <;> cases vs <;> try contradiction
      simp [TeamRAM.Instr.advance] at ht
      simp [ht.2.symm,TeamTranscript.Action.extra]
  | load | store =>
    simp [TeamRAM.Instr.action] at ha; subst a
    cases b <;> try contradiction
    cases vs with
    | nil => contradiction
    | cons x xs =>
      cases xs <;> try contradiction
      simp [TeamRAM.Instr.advance] at ht
      simp [ht.2.symm,TeamTranscript.Action.extra]

private theorem plain_prefix {P : S → TeamRAM.Instr w S} (hp : ∀ s, unsigned (P s) = true)
    {s m es z mz} (r : NativePrefix P s m es z mz) :
    traceCost es = es.length ∧ signedWeight es = 1 := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s m a bits t sign es z mz ha ht _ ih =>
    have hh := plain_action (P s) (hp s) ha ht
    simp [traceCost, VPVNP.RAMBuckets.cost,signedWeight,hh.1,hh.2,TeamRAM.Sign.value] at ih ⊢
    exact ⟨by rw [ih.1, Nat.add_comm],ih.2⟩

/-- Every ordinary signed-team program with only native opcodes uses one
ordinary tick per event and contributes sign plus on each returning path. -/
theorem plain_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (c : Code)
    (hc : ∀ pc, c.program.tag pc = .native) {s m es z mz} (r : Runs pub mac c s m es z mz) :
    traceCost es = es.length ∧ signedWeight es = 1 := by
  apply plain_prefix _ (at_last r)
  intro q
  simp only [TeamOpcode.Program.fetch,hc]
  split
  · cases ((c.program.base.code q.pc).resize w).runLogged pub q.logged <;> try rfl
    rename_i a
    cases a <;> rfl
  · rfl

/-- Reduction of the lead team's count, with the deterministic other-team
branch represented by its one physical trace. -/
theorem lead_card (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    Nat.card (LeadReturns pub mac s m) =
      if m (pub 0).val = 0 then Nat.card (StagedPaths pub mac (leadBank pub s m) m) else 1 := by
  split
  next h => exact (Nat.card_congr (leadZeroEquiv s m h)).symm
  next h => exact lead_other_card s m h

/-- The lead fragment has finitely many returns. The finite reader proof is
needed only for team zero, since every other team follows its single unit path. -/
theorem lead_finite (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (h : m (pub 0).val = 0 → Finite (StagedPaths pub mac (leadBank pub s m) m)) :
    Finite (LeadReturns pub mac s m) := by
  by_cases zero : m (pub 0).val = 0
  · let _ := h zero
    exact Finite.of_equiv _ (leadZeroEquiv s m zero)
  · exact Nat.finite_of_card_ne_zero (by rw [lead_other_card s m zero]; decide)

/-- With any finite enumeration of actual returning event histories the
signed sum is the residue path count on team zero and the integer one on
every other team. -/
theorem lead_signed (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    [Fintype (LeadReturns pub mac s m)] :
    (∑ z : LeadReturns pub mac s m, signedWeight z.val) =
      if m (pub 0).val = 0 then (Nat.card (StagedPaths pub mac (leadBank pub s m) m) : ℤ) else 1 := by
  have one (p : LeadReturns pub mac s m) : signedWeight p.val = 1 := by
    obtain ⟨_,_,r⟩ := p.property
    exact (plain_return leadEntry (by decide) r).2
  simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card,
    lead_card pub mac s m, Nat.cast_ite, Nat.cast_one]

/-- The nonzero team has exactly seven charged ticks. -/
theorem lead_other_ticks {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es z mz}
    (team : m (pub 0).val ≠ 0) (r : Runs pub mac leadEntry s m es z mz) :
    traceCost es = 7 ∧ signedWeight es = 1 := by
  have hr := (lead_other_iff s m team).mp r
  have eq := plain_return leadEntry (by decide) r
  exact ⟨eq.1.trans (hr.1 ▸ rfl),eq.2⟩

variable {u v k : ℕ}

/-- Exact charged clock and private choices of every accepting lead-team
path, including staging and the six actual team-ID checks. -/
theorem lead_zero_ticks (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : VPVNP.BooleanTranscript.Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub mem dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map wordBits))
    (hsrc : ∀ i, mem (src i) = wordBit w (x i)) (team : mem (pub 0).val = 0)
    {es z mz} (r : Runs pub mac leadEntry s mem es z mz) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧ es.flatMap TeamRAM.Event.choices = List.ofFn y ∧
      traceCost es = 6 + (prepareTicks u k w + ticks k v) ∧ signedWeight es = 1 := by
  obtain ⟨tail,he,rt⟩ := (lead_iff s mem).mp r
  rw [ite_eq_left team] at rt
  obtain ⟨y,hy,ht⟩ := staged_trace pub mac (leadBank pub s mem) mem base start dense src c x L hpub hframe
    hbits hsrc ⟨tail,rt.execute⟩
  have tr := (leadPrefix_trace pub mem).append ht
  rw [← he] at tr
  have hc := plain_return leadEntry (by decide) r
  exact ⟨y,hy,tr.2.1,hc.1.trans tr.1,hc.2⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketLoop

/-! # The native scan of a cell's sparse source descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Scan exactly the half-open interval of descriptors for the selected cell. -/
def chunksLoop : Code := .whileLt 2 3 oneChunk

/-- Runtime for the descriptor loop, with one terminal guard and eight non-encoding
ticks per range for reading the descriptor and testing the guard. -/
def chunksCost (w : ℕ) : List Chunk → ℕ
  | [] => 1
  | c::cs => 1+(7+c.work w)+chunksCost w cs

/-- Exact memory effect of the chunk scan. -/
def chunkResult (s : Bank w) (m : Memory w) (cs : List Chunk) (a dst : ℕ) (z : NatState) : Prop :=
  Persistent (readings s) z.reg ∧ z.reg 2 = a+3*cs.length ∧
  z.reg 20 = dst+(tags true (cs.flatMap Chunk.bits)).length ∧
  z.mem = putDigits (readings m) dst (tags true (cs.flatMap Chunk.bits))

/-- Scratch writes preserve a physical descriptor array that ends before the scratch. -/
theorem WordsAt.putDigits {mem : ℕ → ℕ} {a dst : ℕ} {xs : List ℕ} (h : WordsAt mem a xs)
    (bound : a+xs.length ≤ dst) (bs : List Bool) : WordsAt (putDigits mem dst bs) a xs := by
  intro i
  rw [putDigits_outside _ _ _ _ (.inl (by have := i.isLt; omega))]
  exact h i

/-- The physical word machine reads only the descriptors in this cell. Each chunk's
source is taken from memory, with the true length of each private box parsed from its
opaque header. The resulting scratch interval is the concatenated pair-tagged stream. -/
theorem chunks_run (cs : List Chunk) (s : Bank w) (m : Memory w) (a dst : ℕ)
    (hc : Constants (readings s)) (cursor : readings s 2 = a)
    (limit : readings s 3 = a+3*cs.length) (write : readings s 20 = dst)
    (table : WordsAt (readings m) a (descriptors cs))
    (source : ∀ c ∈ cs, c.Stored (readings m))
    (apart : ∀ c ∈ cs, c.endSource ≤ dst) (tableEnd : a+3*cs.length ≤ dst)
    (fit : dst+(tags true (cs.flatMap Chunk.bits)).length < 2^w) :
    BoundedRun pub macros chunksLoop s m (chunksCost w cs) (chunkResult s m cs a dst) := by
  induction cs generalizing s m a dst with
  | nil =>
    have guard : ¬ s 2 < s 3 := show ¬ readings s 2 < readings s 3 by simp [cursor,limit]
    apply loop_done guard
    simpa only [chunkResult,List.length_nil,Nat.mul_zero,Nat.add_zero,List.flatMap_nil,tags_nil,
      putDigits,NatState.ofWords] using
      (show Persistent (readings s) (readings s) ∧ readings s 2 = a ∧ readings s 20 = dst ∧ readings m = readings m
        from ⟨fun _ _ => rfl,cursor,write,rfl⟩)
  | cons c cs ih =>
    let part := tags true c.bits
    let rest := tags true (cs.flatMap Chunk.bits)
    have split : tags true ((c::cs).flatMap Chunk.bits) = part++rest := by
      simp [part,rest]
    have len : c.descriptor.length = 3 := by cases c <;> rfl
    change WordsAt (readings m) a (c.descriptor++descriptors cs) at table
    rw [split,List.length_append] at fit
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at limit tableEnd
    have guard : s 2 < s 3 := show readings s 2 < readings s 3 by omega
    have first := oneChunk_run (pub := pub) (macros := macros) c s m a cursor hc table.left
      (source c (by simp)) (by omega) (write ▸ apart c (by simp)) (by change readings s 20+part.length<2^w; omega)
    apply loop_step guard first
    rintro t mt ⟨per,cur,advance,mem⟩
    change readings t 2 = a+3 at cur
    change readings t 20 = readings s 20 + part.length at advance
    change readings mt = putDigits (readings m) (readings s 20) part at mem
    rw [write] at advance mem
    have end' : readings t 3 = a+3+3*cs.length := by
      change (NatState.ofWords t mt).reg 3 = _
      rw [per 3 (by decide)]; omega
    have table' : WordsAt (readings mt) (a+3) (descriptors cs) := by
      rw [mem]
      apply WordsAt.putDigits
      · simpa only [len] using table.right
      · rw [descriptors_length]; omega
    have source' : ∀ b ∈ cs, b.Stored (readings mt) := by
      intro b hb
      rw [mem]
      exact (source b (List.mem_cons_of_mem _ hb)).putDigits (apart b (List.mem_cons_of_mem _ hb)) part
    have run := ih t mt (a+3) (dst+part.length) (per.constants hc) cur end' advance table' source'
      (fun b hb => (apart b (List.mem_cons_of_mem _ hb)).trans (Nat.le_add_right _ _)) (by omega)
      (by change dst+part.length+rest.length < 2^w; omega)
    apply run.mono le_rfl
    rintro z ⟨fixed,pos,dest,out⟩
    refine ⟨per.trans fixed,?_,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · rw [split,List.length_append]
      change z.reg 20 = dst+part.length+rest.length at dest
      omega
    · rw [split,putDigits_append,←mem]
      exact out

/-- The loop charge is additive in the compact descriptors, even when their encoded
box records specify arbitrary copy multiplicities. -/
theorem chunksCost_eq (w : ℕ) (cs : List Chunk) :
    chunksCost w cs = 1+8*cs.length+(cs.map (Chunk.work w)).sum := by
  induction cs with
  | nil => simp [chunksCost]
  | cons c cs ih =>
    simp only [chunksCost,ih,List.length_cons,Nat.mul_add,Nat.mul_one,List.map_cons,List.sum_cons]
    omega

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketFinishPack

/-! # Packing the completed sparse envelope on the physical RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The unframed external suffix follows the self-delimiting command packet. -/
def envelope (p ext : List Bool) := codeWord p ++ ext

/-- Splitting the scratch interval at the cursor reached by the chunk loop. -/
theorem envelope_eq (p ext : List Bool) : envelope p ext = pairWord p ++ ([true]++ext) := by
  simp only [envelope,codeWord_pair,List.append_assoc]

/-- Scratch cells occupied by the marker and external assignments after the chunk loop. -/
def suffixMemory (m : Memory w) (cursor : ℕ) (ext : List Bool) : Memory w :=
  putWords m cursor (([true]++ext).map fun b => DiagonalResidueRAM.word w b.toNat)

/-- Join an already initialized bit interval to the chronological suffix stores. -/
theorem source_append_stores {m m' : Memory w} (src : ℕ) (xs ys : List Bool)
    (left : CompactWrite.Source m src xs)
    (right : readings m' = putDigits (readings m) (src+xs.length) ys) :
    CompactWrite.Source m' src (xs++ys) := by
  intro i hi
  change readings m' (src+i) = _
  rw [right]
  by_cases h : i < xs.length
  · rw [putDigits_outside _ _ _ _ (Or.inl (by omega)),List.getElem_append_left h]
    exact left i h
  · have hi' : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    rw [show src+i = src+xs.length+(i-xs.length) by omega, List.getElem_append_right (by omega)]
    exact putDigits_read _ _ _ ⟨i-xs.length,hi'⟩

/-- Fill the four compact-writer input registers from the enclosing packet controls. -/
def packSetup : Code := .block [.copy 2 8, .copy 3 6, .binary .sub 4 20 6, .copy 5 7]

private theorem packSetup_run (s : Bank w) (m : Memory w) (src dst n : ℕ)
    (width : readings s 8 = w) (source : readings s 6 = src) (destination : readings s 7 = dst)
    (cursor : readings s 20 = src+n) :
    BoundedRun pub macros packSetup s m 4 (fun z =>
      z.reg 2 = w ∧ z.reg 3 = src ∧ z.reg 4 = n ∧ z.reg 5 = dst ∧ z.mem = readings m) := by
  have safe : packSetup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [packSetup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat, Code.safeReadOnly, addressOpFits, NatState.ofWords, source, cursor]
  apply (packSetup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [packSetup, Code.block, Code.fixedEval, Code.evalNat,
    addressOp, NatState.ofWords, width,source,destination,cursor]

/-- The native packed-word writer retains the width, payload size and final burst base. -/
theorem pack_run (s : Bank w) (m : Memory w) (src dst : ℕ) (bs : List Bool) (hw : 0 < w)
    (width : readings s 8 = w) (source : readings s 6 = src) (destination : readings s 7 = dst)
    (cursor : readings s 20 = src+bs.length) (digits : CompactWrite.Source m src bs)
    (apart : CompactWrite.Disjoint src bs.length dst (CompactFrame.pack w bs).length)
    (srcFit : src+bs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w bs).length ≤ 2^w) :
    BoundedRun pub macros (.seq packSetup CompactWrite.writer) s m
      (4+(CompactWrite.setup.slots+(CompactWrite.step.slots+1)*bs.length+2)) (fun z =>
        z.reg 2 = w ∧ z.reg 4 = bs.length ∧ z.reg 5 = dst ∧
        z.mem = readings (putWords m dst (CompactFrame.pack w bs))) := by
  apply (packSetup_run (pub := pub) (macros := macros) s m src dst bs.length width source destination cursor).seq
  rintro t mt ⟨h2,h3,h4,h5,hm⟩
  have memory : mt = m := funext fun i => Fin.ext (congrFun hm i)
  subst mt
  obtain ⟨es,v,r,cost⟩ := CompactWrite.writer_runs (pub := pub) (macros := macros) t m bs hw
    h2 h3 h4 h5 digits apart srcFit dstFit
  exact ⟨es,v,_,r,cost,(congrArg Fin.val (r.keepsReg (k := 2) (by decide))).trans h2,
    (congrArg Fin.val (r.keepsReg (k := 4) (by decide))).trans h4,
    (congrArg Fin.val (r.keepsReg (k := 5) (by decide))).trans h5,rfl⟩

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentStream

/-! # The public sparse incoming-fragment stream

The two geometry passes visit all source endpoints and then all destination
endpoints. The third pass visits the populated placement rows. Private
description slots lie beyond the supplied interval. Every emitted quadruple
uses the cell's actual absolute bank pointer and relative supplied offset.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA RoutingISA.SparseExterior Packing.Directory BorderVNP.Cube
open VPVNP.BurstRAM

/-- The four scalar operands passed to the stable per-cell bucketer. -/
structure Quad where
  /-- Destination cell in the sparse geometry. -/
  cell : ℕ
  /-- Logical lane offset in the supplied cell input. -/
  start : ℕ
  /-- First physical source address. -/
  source : ℕ
  /-- Number of consecutive source words. -/
  width : ℕ
  deriving DecidableEq

/-- Concrete RAM words in source-stream order. -/
def Quad.words (q : Quad) := [q.cell,q.start,q.source,q.width]

/-- The corresponding three-word per-cell descriptor and genuine supplied data. -/
def Quad.span (q : Quad) (data : ℕ → ℕ → Bool) : Span :=
  ⟨q.start,q.source,List.ofFn fun j : Fin q.width => data q.cell (q.start+j.val)⟩

@[simp] theorem Quad.span_words (q : Quad) (data : ℕ → ℕ → Bool) :
    (q.span data).words = [q.start,q.source,q.width] := by simp [Quad.span,Span.words]

/-- The remaining absolute address is the native cell-table base plus its
relative supplied offset. -/
def cable (l : HostScatter.Layout) (m : ℕ → ℕ) (side : Bool) (i : ℕ) : Option Quad :=
  if l.cell m i false = l.cell m i true ∨ l.width m i = 0 then none else
    some ⟨l.cell m i side,m (l.relative+2*i+side.toNat),l.dest m i side,l.width m i⟩

/-- A populated data row contributes exactly when its destination begins
inside the supplied interval. Private descriptions begin after it. -/
def live (supplied base : ℕ → ℕ) (r : Row) : Option Quad :=
  if r.slot < supplied r.cell ∧ 0 < r.width then some ⟨r.cell,r.slot,base r.cell+r.slot,r.width⟩ else none

/-- The finite sequence emitted by the two cable loops and the actual
compact seven-word raw delivery loop. -/
def stream (l : HostScatter.Layout) (m : ℕ → ℕ) (supplied : ℕ → ℕ) (rows : List Row) : List Quad :=
  (List.range l.count).filterMap (cable l m false) ++ (List.range l.count).filterMap (cable l m true) ++
    rows.filterMap (live supplied fun c => m (l.cells+2*c+1))

/-- At most two rows per sparse cable ID and one per populated delivery. -/
theorem stream_length (l : HostScatter.Layout) (m supplied : ℕ → ℕ) (rows : List Row) :
    (stream l m supplied rows).length ≤ 2*l.count+rows.length := by
  have a := List.length_filterMap_le (l := List.range l.count) (f := cable l m false)
  have b := List.length_filterMap_le (l := List.range l.count) (f := cable l m true)
  have c := List.length_filterMap_le (l := rows) (f := live supplied fun c => m (l.cells+2*c+1))
  simp only [stream,List.length_append,List.length_range] at *
  omega

/-- No source quadruple contains a blank interval or names an address in a
different consumer's physical bank. -/
theorem stream_located (l : HostScatter.Layout) (m supplied : ℕ → ℕ) (rows : List Row)
    (q : Quad) (hq : q ∈ stream l m supplied rows) :
    0 < q.width ∧ q.source = m (l.cells+2*q.cell+1)+q.start := by
  simp only [stream,List.mem_append,List.mem_filterMap] at hq
  rcases hq with (⟨i,_,hi⟩ | ⟨i,_,hi⟩) | ⟨r,_,hr⟩
  · unfold cable at hi
    split at hi <;> simp_all [HostScatter.Layout.dest]
    subst q
    exact ⟨by change 0 < l.width m i; omega,rfl⟩
  · unfold cable at hi
    split at hi <;> simp_all [HostScatter.Layout.dest]
    subst q
    exact ⟨by change 0 < l.width m i; omega,rfl⟩
  · unfold live at hr
    split at hr <;> simp_all
    subst q
    exact ⟨(show r.slot < supplied r.cell ∧ 0 < r.width by assumption).2,rfl⟩

/-- The stable subsequence for one cell, read as the compact writer's real
source descriptors. -/
def spans (qs : List Quad) (data : ℕ → ℕ → Bool) (c : ℕ) := (qs.filter (·.cell = c)).map (·.span data)

/-- Monotone true occupied intervals induce the exact encoder ordering after
stable bucketing. Unused slots and a trailing gap need no row. -/
theorem spans_ordered {qs : List Quad} {c cap : ℕ} (data : ℕ → ℕ → Bool)
    (order : qs.Pairwise fun a b => a.cell = c → b.cell = c → a.start+a.width ≤ b.start)
    (fits : ∀ q ∈ qs, q.cell = c → q.start+q.width ≤ cap) : Ordered cap 0 (spans qs data c) := by
  suffices aux : ∀ (pos : ℕ), pos ≤ cap → (∀ q ∈ qs, q.cell = c → pos ≤ q.start) →
      Ordered cap pos (spans qs data c) by exact aux 0 (Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
  induction qs with
  | nil => exact fun _ h _ => h
  | cons a «as» ih =>
    intro pos hp bound
    have tail := ih order.tail (fun b hb => fits b (List.mem_cons_of_mem _ hb))
    by_cases ha : a.cell = c
    · have hpos := bound a List.mem_cons_self ha
      have hcap := fits a List.mem_cons_self ha
      simp only [spans,List.filter_cons,ha,decide_true,ite_true,List.map_cons]
      refine ⟨hpos,?_⟩
      change Ordered cap (a.span data).stop (spans «as» data c)
      rw [show (a.span data).stop = a.start+a.width by simp [Quad.span,Span.stop]]
      exact tail _ hcap fun b hb hbc => (List.pairwise_cons.mp order).1 b hb ha hbc
    · simp only [spans,List.filter_cons,ha]
      exact tail pos hp fun b hb hbc => bound b (List.mem_cons_of_mem _ hb) hbc

/-- Each descriptor reads precisely its interval of received bits. -/
theorem Quad.span_reads {w : ℕ} (q : Quad) (data : ℕ → ℕ → Bool) (m : Memory w)
    (read : ∀ j : Fin q.width, (m (q.source+j.val)).val = (data q.cell (q.start+j.val)).toNat) :
    (q.span data).Reads m := by
  intro i hi
  have h : i < q.width := by simpa [Quad.span] using hi
  simpa [Quad.span] using read ⟨i,h⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorNative

/-! # Native serialization of a cell's sorted live exterior intervals

Registers 21 and 22 delimit the consecutive three-word descriptors. Register
23 holds the logical supplied width, registers 24 and 25 delimit the report
tail by base and length, and register 20 addresses the next output bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode

/-- The quotient loop writes a prefix-free gap count in little-endian order. -/
def gap : Code := .seq (.whileLt 0 16 (digit false)) CellPacketCopy.appendOne

/-- The live data is a prefix-free word even when it is empty. -/
def value : Code := .seq (CellPacketCopy.copy true) CellPacketCopy.appendOne

/-- Read one actual descriptor, determine the gap since the previous interval,
advance the descriptor address, and remember the new exclusive logical end. -/
def loadSpan : Code := .block [.load 27 21,.binary .add 21 21 1,.load 14 21,
  .binary .add 21 21 1,.load 28 21,.binary .add 21 21 1,.binary .add 15 14 28,
  .binary .sub 16 27 26,.binary .add 26 27 28]

/-- Emit one continuation marker, one gap and one actual live interval. -/
def span : Code := .seq loadSpan (.seq (emit false 1) (.seq gap value))

/-- Address the raw report tail and compute the final gap count. -/
def loadTail : Code := .block [.copy 14 24,.binary .add 15 24 25,.binary .sub 16 23 26]

/-- Terminate the interval list and transport the report bits in their original order. -/
def finish : Code := .seq loadTail (.seq (emit false 0) (.seq gap (CellPacketCopy.copy false)))

/-- Initialize the constants and empty logical prefix. -/
def initRegs : Code := .block [.constant 0 0,.constant 1 1,.constant 18 2,.constant 26 0]

/-- The complete exterior pass for one owned cell. -/
def write : Code := .seq initRegs (.seq (.whileLt 21 22 span) finish)

/-- The writer returns to its caller and performs ordinary unsigned steps only. -/
theorem ordinary : write.deterministic=true ∧ write.withoutAccept=true := by decide

/-- The outer scan can retain all of its state in the upper registers. -/
theorem keeps_high : ∀ j : Reg, 40 ≤ j.val → write.keeps j=true := by decide

/-- Exact effect of appending an uncompressed list of encoded output bits. -/
structure Output (input : NatState) (bits : List Bool) (z : NatState) : Prop where
  /-- Exclusive write position. -/
  cursor : z.reg 20 = input.reg 20 + bits.length
  /-- All of shared memory, including preservation outside the output interval. -/
  memory : z.mem = putDigits input.mem (input.reg 20) bits

theorem Output.append {u v z : NatState} {bs cs : List Bool} (hu : Output u bs v)
    (hv : Output v cs z) : Output u (bs++cs) z :=
  ⟨by rw [hv.cursor,hu.cursor,List.length_append,Nat.add_assoc],
   by rw [hv.memory,hu.memory,hu.cursor,putDigits_append]⟩

/-- The output interval remains disjoint from a later source interval when it
is split into a prefix and a suffix. -/
theorem split_apart {a n b k l : ℕ} (h : CompactWrite.Disjoint a n b (k+l)) :
    CompactWrite.Disjoint a n b k ∧ CompactWrite.Disjoint a n (b+k) l := by
  rcases h with h | h
  · exact ⟨Or.inl h,Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

/-- Source words in a disjoint interval survive every emitted prefix. -/
theorem Output.unchanged {u z : NatState} {bs : List Bool} (effect : Output u bs z)
    {a n i : ℕ} (apart : CompactWrite.Disjoint a n (u.reg 20) bs.length) (hi : i<n) :
    z.mem (a+i)=u.mem (a+i) := by
  rw [effect.memory,putDigits_outside _ _ _ _ (by rcases apart with h | h <;> omega)]

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end
