module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0240
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0167

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedStaging

/-! # Unique staging for an inherited interval layer

The old site can still have its own nondeterministic private choices. For each
such choice and each current physical input there is exactly one extension
to the added old incidence slots. Summing the actual sparse interpreter over
the larger bank therefore recovers its old table on the reconstructed words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- A complete site-local finite bank, extended by zero outside its allocated extent. -/
def bits {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (k : ℕ) : Bool :=
  if h : k < a+b then Fin.append work input ⟨k,h⟩ else false

private theorem bits_left {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (i : Fin a) :
    bits work input i.val = work i := by
  rw [bits,dite_eq_left (i.isLt.trans_le (Nat.le_add_right _ _))]
  exact Fin.append_left work input i

private theorem bits_right {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (i : Fin b) :
    bits work input (a+i.val) = input i := by
  rw [bits,dite_eq_left (Nat.add_lt_add_left i.isLt a)]
  exact Fin.append_right work input i

/-- Evidence that the static interval list copies precisely the named old input from
the new incidence array. Many lanes can share one compressed record. -/
structure Covers (old next : ℕ) (cuts : List Slice) (read : Fin old → Fin next) : Prop where
  /-- Each clipped interval stays inside the old input. -/
  oldFit : ∀ p ∈ cuts, p.oldStart+p.width ≤ old
  /-- Each canonical source slice stays inside the new input. -/
  newFit : ∀ p ∈ cuts, p.newStart+p.width ≤ next
  /-- Every lane in the interval denotes the specified physical source. -/
  agrees : ∀ p (hp : p ∈ cuts) (i : Fin p.width),
    (read ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (oldFit p hp)⟩).val = p.newStart+i.val
  /-- Every old lane occurs in at least one emitted row. -/
  covers : ∀ k : Fin old, ∃ p ∈ cuts, ∃ i : Fin p.width, p.oldStart+i.val = k.val

/-- The site's complete observable behavior depends only on its own finite bank.
This locality is preserved when more sparse layers are added. -/
def Site.Local (s : Site) : Prop :=
  ∀ (a b : ℕ → Bool), (∀ i < s.size, a i = b i) → s.observe a = s.observe b

private theorem tie_iff (s : Site) {n : ℕ} (p : Slice)
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (p.record s).Valid s.boxes (bits (Fin.append g old) new) ↔
      ∀ i : Fin p.width,
        old ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩ =
        new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩ := by
  have left (i : Fin p.width) :
      bits (Fin.append g old) new (s.work + (p.oldStart+i.val)) =
      old ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩ := by
    let j : Fin s.incoming := ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩
    exact (bits_left (Fin.append g old) new (j.natAdd s.work)).trans (Fin.append_right g old j)
  have right (i : Fin p.width) :
      bits (Fin.append g old) new (s.size + (p.newStart+i.val)) =
      new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩ :=
    bits_right (Fin.append g old) new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩
  constructor
  · intro h i
    have he := h 0 (by decide) i i.isLt
    simp only [Port.atBit,zero_mul,add_zero,mul_one,Nat.add_assoc] at he
    exact (left i).symm.trans (he.trans (right i))
  · intro h copy hcopy k hk
    let i : Fin p.width := ⟨k,hk⟩
    simpa only [Slice.record,Port.atBit,mul_zero,add_zero,mul_one,Nat.add_assoc] using
      (left i).trans ((h i).trans (right i).symm)

/-- The genuine interval checks uniquely determine all added staging bits. -/
theorem ties_iff (s : Site) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (∀ p ∈ cuts, (p.record s).Valid s.boxes (bits (Fin.append g old) new)) ↔ old = new ∘ read := by
  constructor
  · intro h
    funext k
    obtain ⟨p,hp,i,hk⟩ := cover.covers k
    have ht := (tie_iff s p (cover.oldFit p hp) (cover.newFit p hp) g old new).mp (h p hp) i
    let o : Fin s.incoming := ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (cover.oldFit p hp)⟩
    have he : o = k := Fin.ext hk
    have hn : read o = ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (cover.newFit p hp)⟩ := Fin.ext (cover.agrees p hp i)
    exact (congrArg old he).symm.trans (ht.trans ((congrArg new hn).symm.trans (congrArg (new ∘ read) he)))
  · rintro rfl p hp
    apply (tie_iff s p (cover.oldFit p hp) (cover.newFit p hp) g _ new).mpr
    intro i
    exact congrArg new (Fin.ext (cover.agrees p hp i))

/-- A correctly staged site has exactly the old observation, while any incorrect
extension is rejected by the actual interval records. -/
theorem observe_layer (s : Site) (locality : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (g : Fin s.work → Bool) (old : Fin s.incoming → Bool)
    (new : Fin n → Bool) :
    (s.retain n cuts).observe (bits (Fin.append g old) new) =
      if old = new ∘ read then s.observe (bits g old) else none := by
  rw [s.observe_retain]
  have he := ties_iff s cuts read cover g old new
  by_cases h : old = new ∘ read
  · rw [ite_eq_left (he.mpr h),ite_eq_left h]
    apply locality
    intro i hi
    change i < s.work + s.incoming at hi
    rw [bits_left (Fin.append g old) new ⟨i,hi⟩,bits,dite_eq_left hi]
  · simp only [ite_eq_right (fun y => h (he.mp y)),ite_eq_right h]

/-- The older checks, observations, and new incidence equalities all remain local to the enlarged bank. -/
theorem Site.local_retain (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) : (s.retain n cuts).Local := by
  intro a b h
  have old := loc a b (fun i hi => h i (hi.trans_le (Nat.le_add_right _ _)))
  have agrees (p : Slice) (hp : p ∈ cuts) : (p.record s).Valid s.boxes a ↔ (p.record s).Valid s.boxes b := by
    change (∀ c < 1, ∀ k < p.width, a _ = a _) ↔ (∀ c < 1, ∀ k < p.width, b _ = b _)
    apply forall_congr'; intro c
    apply imp_congr_right; intro _
    apply forall_congr'; intro k
    apply imp_congr_right; intro hk
    have h₁ := (Nat.add_lt_add_left hk p.oldStart).trans_le (cover.oldFit p hp)
    have h₂ := (Nat.add_lt_add_left hk p.newStart).trans_le (cover.newFit p hp)
    simp only [Port.atBit,mul_zero,add_zero,mul_one,Nat.add_assoc]
    rw [h _ ((Nat.add_lt_add_left h₁ s.work).trans_le (Nat.le_add_right s.size n)),h _ (Nat.add_lt_add_left h₂ s.size)]
  simp only [Site.observe_retain,old]
  congr 1
  exact propext (forall_congr' fun p => forall_congr' fun hp => agrees p hp)

/-- Local table read after summing its own private choices. Signed and tagged values
can interpret the same successful observation sequence. -/
noncomputable def Site.value {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) : R :=
  ∑ work : Fin s.work → Bool, (s.observe (bits work input)).elim 0 weight

/-- The physical value of a retained sparse site is exactly its former table on the
reconstructed old wires. The equality holds for all exterior assignments and arbitrary
commutative additive target values. -/
theorem value_retain {R : Type*} [AddCommMonoid R] (s : Site) (loc : s.Local) {n : ℕ}
    (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read)
    (weight : List (Bool × Option ℕ) → R) (new : Fin n → Bool) :
    (s.retain n cuts).value weight new = s.value weight (new ∘ read) := by
  classical
  let term (work : Fin (s.work+s.incoming) → Bool) := ((s.retain n cuts).observe (bits work new)).elim 0 weight
  change (∑ work, term work) = _
  rw [← (Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp term,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  change (∑ old, ((s.retain n cuts).observe (bits (Fin.append g old) new)).elim 0 weight) = _
  simp_rw [observe_layer s loc cuts read cover]
  rw [Finset.sum_eq_single (new ∘ read)]
  · simp
  · intro old _ h; simp [h]
  · simp

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicParallelFrame

/-!
# Merging public tables from a fixed group of successor packs

Child site and cable rows occupy disjoint rectangles. Site payloads, charge
bits and width words are copied by wires. Each endpoint pointer is increased
by the start of its child's site rectangle with one binary addition. No scan
of possible sites or private payloads is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints Crossing Packing.Word ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {B : Type*} [Fintype B] {copies V E w : ℕ}

/-- Uniform numbering of one rectangular row block per child. -/
def flat (i : Fin copies) (r : Fin V) : Fin (copies*V) := finProdFinEquiv (i,r)

/-- Row offset in the actual increasing integer order. -/
theorem flat_val (i : Fin copies) (r : Fin V) : (flat i r).val = r.val + V*i.val := rfl

/-- Inverting the stable name recovers the child and the original row. -/
theorem unflat_flat (i : Fin copies) (r : Fin V) : finProdFinEquiv.symm (flat i r) = (i,r) :=
  finProdFinEquiv.symm_apply_apply _

/-- All columns read by a parallel merge. The pointer statement applies to
every well-sized address, including those on reserved hole records. -/
structure MergeRows (f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) : Prop where
  /-- Every public bit at every site is passed through, including any auxiliary payload columns. -/
  site : ∀ x i r j, f.eval x (.inr (.inl (flat i r,j))) = x (i,.inr (.inl (r,j)))
  /-- The child charge bits pass through at the corresponding global cable names. -/
  mask : ∀ x i r, f.eval x (.inl (flat i r)) = x (i,.inl r)
  /-- The complete width words pass through bit by bit. -/
  width : ∀ x i r j, f.eval x (.inr (.inr (flat i r,.inl j))) = x (i,.inr (.inr (r,.inl j)))
  /-- A well-sized endpoint address is translated to its child's site rectangle. -/
  address : ∀ x i r side,
    let ptr := PublicEndpoints.address (fun j => x (i,.inr j)) r side
    ptr + V*i.val < 2^w →
      PublicEndpoints.address ((f.eval x) ∘ Sum.inr) (flat i r) side = ptr + V*i.val

private def plus (a : ℕ) : WidthExpr Unit := .binary .add (.field ()) (.const a)

/-- One shared word-adder per source or destination pointer. The bound is
linear in the number of child cable records and quadratic in word width,
independently of the number of other site or cable bits. -/
theorem merge_frames (B : Type*) [Fintype B] (copies V E w : ℕ) :
    ∃ f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w),
      f.size ≤ 1 + copies*E*600*(w+1)^2 ∧ MergeRows f := by
  let Lane := Fin copies × Fin E × Bool
  let get (z : Lane) (j : Unit × Fin w) : Fin copies × Raw B V E w w :=
    (z.1,.inr (.inr (z.2.1,.inr (z.2.2,j.2))))
  let add (z : Lane) := ((plus (V*z.1.val)).frame w).subst (Frame.initial (get z))
  obtain ⟨bank,hs,he⟩ := exists_parallelFrames add
  let read (p : Raw B (copies*V) (copies*E) w w) : (Fin copies × Raw B V E w w) ⊕ (Σ _ : Lane, Fin w) :=
    match p with
    | .inl u => let r := finProdFinEquiv.symm u; .inl (r.1,.inl r.2)
    | .inr (.inl (u,j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inl (r.2,j)))
    | .inr (.inr (u,.inl j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inr (r.2,.inl j)))
    | .inr (.inr (u,.inr (side,j))) => let r := finProdFinEquiv.symm u; .inr ⟨(r.1,r.2,side),j⟩
  let f := bank.withInput.select read
  refine ⟨f,?_,⟨?_,?_,?_,?_⟩⟩
  · have bound (z : Lane) : (add z).size ≤ 3*(100*(w+1)^2) := by
      simpa only [add,Frame.subst_size,Frame.initial_size,zero_add,plus,WidthExpr.nodes] using (plus (V*z.1.val)).frame_size w
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => bound i)
    simp only [Finset.sum_const,Finset.card_univ,Lane,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_id] at h
    apply (show f.size = bank.size by simp [f]).le.trans
    apply hs.trans (Nat.add_le_add_left (h.trans_eq ?_) 1)
    ring
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r side ptr fits
    let z : Unit × Fin w → Bool := fun j => x (i,.inr (.inr (r,.inr (side,j.2))))
    have readWord : (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) =
        ((plus (V*i.val)).frame w).eval z := by
      funext j
      simp only [f,read,Frame.select_eval,unflat_flat,Frame.withInput_eval_inr,he,add,Frame.subst_eval]
      exact congrArg (fun y => ((plus (V*i.val)).frame w).eval y j) (funext fun k => Frame.initial_eval _ _ _)
    change value (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) = _
    rw [readWord]
    have hfit : (plus (V*i.val)).Fits w (fun t => value (fun j => z (t,j))) := by
      change ptr < 2^w ∧ V*i.val < 2^w ∧ ptr + V*i.val < 2^w
      omega
    exact (plus (V*i.val)).frame_value w z hfit

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionJointPacket

/-! # Boot, physical packet gather and extended-frame installation before the signed selector -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The actual signed-entry verifier, its query-address list, the 81 extended-frame
words, and its selected H* index in one canonical packet. -/
def ReferencePacket.ofCircuit {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) : ReferencePacket w d :=
  ⟨DiagonalResidueRAM.payload w base start c src, extension, star⟩

/-- The certificate charge counts six header words, three words per shared gate, one
word per public query address, 81 extension words, and one bit per reference position. -/
theorem ReferencePacket.certificate_charge {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) :
    (ReferencePacket.ofCircuit base start c src extension star).bits.length =
      w*(6+3*gates+q+81)+d := by
  rw [ReferencePacket.bits_length, ReferencePacket.offset]
  change w*((DiagonalResidueRAM.payload w base start c src).length+81)+d = _
  rw [DiagonalResidueRAM.payload_length]

/-- A word-space budget for all three fixed startup fragments, in actual charged ticks. -/
def jointBudget (count w : ℕ) : ℕ :=
  126+(literalAdviceSetup.slots+count*(literalAdviceBit.slots+1)+1)+(ExtendedFrame.setup.slots+8*81*(w+1)+8)

/-- Both the literal bits and the real boot/gather/install ticks have one common
explicit charge, linear in gate count, query arity and pin width at a fixed RAM width. -/
theorem ReferencePacket.joint_charge_le {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) :
    let bits := (ReferencePacket.ofCircuit base start c src extension star).bits.length
    jointBudget bits w + bits ≤ 4096*(w+1)*(gates+q+d+1) := by
  intro bits
  have count : bits = w*(6+3*gates+q+81)+d := ReferencePacket.certificate_charge ..
  have setup : literalAdviceSetup.slots ≤ 100 := by decide
  have copy : literalAdviceBit.slots+1 ≤ 16 := by decide
  have frame : ExtendedFrame.setup.slots ≤ 64 := by decide
  have ht := Nat.mul_le_mul_left bits copy
  unfold jointBudget
  rw [count] at ht ⊢
  nlinarith

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3500 in
/-- Starting in the actual RAM initialized by the contracted processor tapes, the three
native fragments install the public scalar frame, preserve the original processor inputs,
deliver the packed residue certificate, and keep the true reference H* available.
Only the specified scalar operands and numeric memory bounds are assumed at entry. -/
theorem jointPacket_run_coreWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      (∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
      ∀ i : Fin 31, mt ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) := by
  intro G L F p initial scalar physicalRoom adviceRoom frameRoom offset count star
  let mb := bootMemory pub initial 31
  obtain ⟨bs,b,boot,bc⟩ := bootFrame_run pub mac s initial (by have := frameRoom.frameBound; omega)
  have bootFields : PacketFrame L f A p.entry.length w (readings pub) (readings mb) :=
    scalar.congr (boot_field pub initial)
  have inputRoom : F.header.length ≤ (pub 0).val := by
    rw [F.header_length, scalar.input_extent]
    exact physicalRoom.input
  have bootInput : F.ContainsInput mb := (F.containsInput_initial w).boot pub 31 inputRoom
  have gather := gather_adviceWith physical P (S.withPacket pack) d link n e fit u pin ext ibase hbase starbase pub mac b mb f A
    bootFields.broadcast bootFields.pins bootInput bootFields.advice physicalRoom adviceRoom offset
  obtain ⟨gs,z,mz,gatherRun,gc,image,readSite⟩ := gather.complete trivial
  change readings mz = A.copied f (readings mb) A.count at image
  have gatheredFields : PacketFrame L f A p.entry.length w (readings pub) (readings mz) := by
    apply bootFields.congr
    intro i hi
    exact (congrFun image _).trans (A.copied_outside f (readings mb) (adviceRoom.frameDisjoint i hi))
  have gatheredInput : F.ContainsInput mz := by
    intro j hj
    apply Fin.ext
    exact (congrFun image j).trans ((A.copied_outside f (readings mb)
      (adviceRoom.sourceDisjoint j (by rwa [← scalar.input_extent,←F.header_length]))).trans
        (congrArg Fin.val (bootInput j hj)))
  have procs : f.processors = r := bootFields.broadcast.2.2.1.symm.trans bootFields.pins.processors
  have all (i : ℕ) (hi : i < p.bits.length) : (mz (A.dst+i)).val = (p.bits[i]?.getD false).toNat := by
    have hi' := hi.trans_le count
    let j : Fin r := ⟨i,procs ▸ hi'.trans_le adviceRoom.count⟩
    have h := readSite j hi'
    change (mz (A.dst+i)).val = (TeamTapeInputEmit.word w (p.bits[i]?.getD false).toNat).val at h
    have small : (p.bits[i]?.getD false).toNat < 2^w :=
      (Bool.toNat_le _).trans_lt (by have := frameRoom.frameBound; omega)
    exact h.trans (Nat.mod_eq_of_lt small)
  obtain ⟨entryBits,extBits,refBits⟩ := p.word_banks mz A.dst all
  obtain ⟨is,y,install,ic,_⟩ := ExtendedFrame.install_run pub mac z mz A.dst p.entry.length p.extension
    gatheredFields.extension frameRoom extBits
  let mt := ExtendedFrame.installed mz (pub 0).val p.extension
  have outside (j : ℕ) (h : j < (pub 0).val+31 ∨ (pub 0).val+112 ≤ j) : mt j = mz j :=
    ExtendedFrame.installed_outside mz (pub 0).val p.extension j h
  have run : Runs pub mac Evaluator.unitStartup s initial (bs++(gs++is)) y mt := boot.seq (gatherRun.seq install)
  refine ⟨_,_,_,run,?_,run.unsigned_events (by decide),?_,?_,ExtendedFrame.installed_at mz (pub 0).val p.extension,?_,?_,?_⟩
  · rw [show traceCost (bs++(gs++is)) = traceCost bs + traceCost (gs++is) from RAMBuckets.cost_append ..,
      show traceCost (gs++is) = traceCost gs + traceCost is from RAMBuckets.cost_append ..]
    unfold jointBudget
    omega
  · intro j hj
    exact (outside j (.inl (by omega))).trans (gatheredInput j hj)
  · apply gatheredFields.congr
    intro i hi
    exact congrArg Fin.val (outside ((pub 0).val+i) (.inl (by omega)))
  · apply DiagonalTallyBits.words_congr mz mt A.dst w _ entryBits
    · intro bs h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact length_wordBits x
    · intro j hj _
      exact outside j (.inr (frameRoom.separate.trans hj))
  · intro i
    rw [star,outside _ (.inr (by have := frameRoom.separate; omega))]
    apply Fin.ext
    exact (refBits i).trans (Nat.mod_eq_of_lt ((Bool.toNat_le _).trans_lt
      (by have := frameRoom.frameBound; omega))).symm
  · intro i
    rw [outside _ (.inl (Nat.add_lt_add_left i.isLt _))]
    apply Fin.ext
    have gatherKept := (congrFun image ((pub 0).val+i.val)).trans
      (A.copied_outside f (readings mb) (adviceRoom.frameDisjoint i.val i.isLt))
    have orig := boot_field pub initial i.val i.isLt
    simpa only [frameField,zero_add,operand,readings] using gatherKept.trans orig

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_run_core (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      (∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
      ∀ i : Fin 31, mt ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) :=
  jointPacket_run_coreWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A

set_option maxRecDepth 3500 in
/-- The startup interface used by the unit and residue evaluators, with the pin,
certificate, extension and scalar fields needed by their native continuations. -/
theorem jointPacket_runWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      ∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat := by
  intro G L F p initial scalar room advice extended offset count star
  obtain ⟨es,t,mt,run,cost,events,input,fields,extension,entry,reference,_⟩ :=
    jointPacket_run_coreWith physical P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A
      scalar room advice extended offset count star
  exact ⟨es,t,mt,run,cost,events,input,fields,extension,entry,reference⟩

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_run (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      ∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat :=
  jointPacket_runWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryDirectory

/-! # Dynamic chunk descriptors from sorted public-word positions

The first sort computes the rank of every public word. The public chunk descriptor
can therefore use the actual RAM address of its first word and the distance to its
last word, even as sites move across cells. The descriptor sort uses the same
evaluated input frame and retains all the original validity and word outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word

/-- Upstream public word rows, the cell keys of the descriptor rows, numerical
operand wires such as received site bases, and a profile validity wire. -/
abbrev Columns (p d k w : ℕ) (E : Type*) :=
  Stable.Input p k w ⊕ ((Fin (2^d) × Fin k) ⊕ ((E × Fin w) ⊕ Unit))

private abbrev Prepared (p d k w : ℕ) (E : Type*) := Columns p d k w E ⊕ (Bank p × Fin w)

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

/-- First public RAM payload address, measured from the start of the sorted array. -/
def addressExpr (dest : ℕ) (first : Fin (2^p)) : WidthExpr (E ⊕ Fin (2^p)) :=
  .binary .add (.const dest) (.field (.inr first))

/-- Inclusive number of public words in a nonempty part. -/
def extentExpr (first last : Fin (2^p)) : WidthExpr (E ⊕ Fin (2^p)) :=
  .binary .add (.binary .sub (.field (.inr last)) (.field (.inr first))) (.const 1)

/-- The three expression fields of a public word chunk in the second sort. -/
def publicDescriptor (dest : ℕ) (first last : Fin (2^p)) : Fin 3 → WidthExpr (E ⊕ Fin (2^p)) :=
  ![.const 0,addressExpr dest first,extentExpr first last]

/-- A private chunk descriptor exposes just the geometry's absolute slot address
and common length-header width. -/
def privateDescriptor (slot : E) (header : ℕ) : Fin 3 → WidthExpr (E ⊕ Fin (2^p)) :=
  ![.const 1,.field (.inl slot),.const header]

private def pin (r : (E ⊕ Fin (2^p)) × Fin w) : Prepared p d k w E :=
  r.1.elim (fun e => .inl (.inr (.inr (.inl (e,r.2))))) (fun i => .inr (.inr i,r.2))

private noncomputable def valuesFrame (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    Frame (Prepared p d k w E) (Fin (2^d) × Fin w) :=
  let one := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  ((Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) one).choose).select
    fun ij => ⟨ij.1,ij.2⟩

private theorem valuesFrame_size (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    (valuesFrame (k := k) (w := w) expr).size ≤ 1 + (∑ i, (expr i).nodes)*(100*(w+1)^2) := by
  let leaf := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  have hs := (Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) leaf).choose_spec.1
  have hl (i) : (leaf i).size ≤ (expr i).nodes*(100*(w+1)^2) := by
    simpa only [leaf,Frame.subst_size,Frame.initial_size,zero_add] using (expr i).frame_size w
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [← Finset.sum_mul] at hsum
  exact hs.trans (Nat.add_le_add_left hsum 1)

private theorem valuesFrame_eval (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (z : Prepared p d k w E → Bool) (i : Fin (2^d)) :
    let h := fun r => value fun j => z (pin (r,j))
    (expr i).Fits w h → value (fun j => (valuesFrame expr).eval z (i,j)) = (expr i).eval h := by
  intro h fit
  let leaf := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  have get := (Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) leaf).choose_spec.2
  have hw (j) : (valuesFrame expr).eval z (i,j) = ((expr i).frame w).eval (fun r => z (pin r)) j := by
    rw [valuesFrame,Frame.select_eval,get]
    simp only [leaf,Frame.subst_eval]
    congr 1
    funext r
    exact Frame.initial_eval _ _ _
  simp only [hw]
  exact (expr i).frame_value w (fun r => z (pin r)) fit

private noncomputable def pre (source : Frame σ (Columns p d k w E)) : Frame σ (Prepared p d k w E) :=
  (((sortedFrame p k w).subst (Frame.initial Sum.inl)).withInput).subst source

private noncomputable def descRows (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    Frame (Prepared p d k w E) (Stable.Input d k w) :=
  (valuesFrame expr).withInput.select fun r => r.2.elim
    (fun j => .inl (.inl (.inr (.inl (r.1,j))))) (fun j => .inr (r.1,j))

/-- Global output order consists of the two public word banks, then the two chunk
descriptor banks. Each pair holds sorted payload and inverse position. -/
abbrev Total (p d : ℕ) := (2^p+2^p)+(2^d+2^d)

/-- Fixed joint frame. The public word sort is evaluated once, before any chunk
address is formed. Its payload and both banks of marker positions survive. -/
noncomputable def joint (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) : Frame σ (Outputs (Total p d) w) :=
  let second := (sortedFrame d k w).subst (descRows expr)
  let read (i : Outputs (Total p d) w) : Prepared p d k w E ⊕ (Bank d × Fin w) :=
    i.elim (fun r => (finSumFinEquiv.symm r.1).elim
      (fun j => .inl (.inr (finSumFinEquiv.symm j,r.2))) (fun j => .inr (finSumFinEquiv.symm j,r.2)))
      (fun _ => .inl (.inl (.inr (.inr (.inr ())))))
  (second.withInput.select read).subst (pre source)

/-- Two Batcher frames and one arithmetic expression of constant size per
descriptor word suffice. All incoming geometry gates are charged exactly once. -/
theorem joint_size (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    (joint source expr).size ≤ source.size + (sortedFrame p k w).size + (sortedFrame d k w).size +
      1 + (∑ i, (expr i).nodes)*(100*(w+1)^2) := by
  have hs := valuesFrame_size (k := k) (w := w) expr
  simp only [joint,Frame.subst_size,Frame.select_size,Frame.withInput_size,pre,
    Frame.initial_size,zero_add,descRows]
  omega

/-- Public operand values and actual returned rank words of the first sort. -/
def operands (up : Columns p d k w E → Bool) (π : Equiv.Perm (Fin (2^p))) :
    E ⊕ Fin (2^p) → ℕ :=
  Sum.elim (fun e => value fun j => up (.inr (.inr (.inl (e,j))))) (fun i => (π.symm i).val)

/-- Each bank is located at its static offset in the dense native output array. -/
def outputIndex (r : Bank p ⊕ Bank d) : Fin (Total p d) :=
  finSumFinEquiv (r.map finSumFinEquiv finSumFinEquiv)

private theorem pre_value (source : Frame σ (Columns p d k w E)) (x : σ → Bool) (pnt : Bank p × Fin w) :
    (pre source).eval x (.inr pnt) = (sortedFrame p k w).eval (fun i => source.eval x (.inl i)) pnt := by
  simp only [pre,Frame.subst_eval,Frame.withInput_eval_inr]
  congr 1
  funext i
  exact Frame.initial_eval _ _ _

private theorem pre_input (source : Frame σ (Columns p d k w E)) (x : σ → Bool) (pnt : Columns p d k w E) :
    (pre source).eval x (.inl pnt) = source.eval x pnt := by simp [pre]

/-- The retained validation wire belongs to the upstream geometry frame. -/
theorem joint_valid (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool) :
    (joint source expr).eval x (.inr ()) = source.eval x (.inr (.inr (.inr ()))) := by
  simp [joint,pre_input]

private theorem joint_first (source : Frame σ (Columns p d k w E)) (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (x : σ → Bool) (r : Bank p) (j : Fin w) :
    (joint source expr).eval x (.inl (outputIndex (.inl r),j)) =
      (sortedFrame p k w).eval (fun i => source.eval x (.inl i)) (r,j) := by
  simp [joint,outputIndex,pre_value]

private theorem joint_second (source : Frame σ (Columns p d k w E)) (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (x : σ → Bool) (r : Bank d) (j : Fin w) :
    (joint source expr).eval x (.inl (outputIndex (.inr r),j)) =
      (sortedFrame d k w).eval ((descRows expr).eval ((pre source).eval x)) (r,j) := by
  simp [joint,outputIndex]

/-- Both actual sorting permutations, payload banks and returned-position banks of
the single shared circuit. The descriptor values use the real first-sort positions. -/
theorem joint_values (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool)
    (hp : 2^p ≤ 2^w) (hd : 2^d ≤ 2^w) :
    let up := source.eval x
    let raw := fun i => up (.inl i)
    let key := fun (i : Fin (2^d)) => value fun j => up (.inr (.inl (i,j)))
    let read := fun r => value fun j => (joint source expr).eval x (.inl (outputIndex r,j))
    ∃ π : Equiv.Perm (Fin (2^p)), Monotone (fun u => 2*Stable.key raw (π u)*2^p+(π u).val) ∧
      (∀ u, read (.inl (.inl u)) = Stable.weight raw (π u)) ∧
      (∀ u, read (.inl (.inr u)) = (π.symm u).val) ∧
      ((∀ i, (expr i).Fits w (operands up π)) → ∃ τ : Equiv.Perm (Fin (2^d)),
        Monotone (fun u => 2*key (τ u)*2^d+(τ u).val) ∧
        (∀ u, read (.inr (.inl u)) = (expr (τ u)).eval (operands up π)) ∧
        ∀ u, read (.inr (.inr u)) = (τ.symm u).val) := by
  intro up raw key read
  obtain ⟨π,rank,words,ranks⟩ := sortedFrame_values raw hp
  have first (r : Bank p) : read (.inl r) = value (fun j => (sortedFrame p k w).eval raw (r,j)) :=
    congrArg value (funext fun j => joint_first source expr x r j)
  refine ⟨π,rank,fun u => (first _).trans (words u),fun u => (first _).trans (ranks u),?_⟩
  intro fit
  let z := (pre source).eval x
  let input := (descRows expr).eval z
  have heq : (fun r => value fun j => z (pin (r,j))) = operands up π := by
    funext r
    cases r with
    | inl e => simp [pin,z,operands,pre_input,up]
    | inr i =>
      simp only [pin,Sum.elim_inr,z,pre_value,operands]
      exact ranks i
  have keys (i) : Stable.key input i = key i := by
    simp [Stable.key,input,descRows,z,pre_input,key,up]
  have nums (i) : Stable.weight input i = (expr i).eval (operands up π) := by
    have fit' := heq.symm ▸ fit i
    simpa [Stable.weight,input,descRows,heq] using valuesFrame_eval expr z i fit'
  obtain ⟨τ,order,word,rank'⟩ := sortedFrame_values input hd
  have second (r : Bank d) : read (.inr r) = value (fun j => (sortedFrame d k w).eval input (r,j)) :=
    congrArg value (funext fun j => joint_second source expr x r j)
  exact ⟨τ,by simpa only [keys] using order,fun u => (second _).trans ((word u).trans (nums _)),
    fun u => (second _).trans (rank' u)⟩

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridVerifierFactors

/-! # Initial sparse factors for prewired Boolean verifiers

The verifier already has its interior variables on the hidden side of its input type.
The private descriptor treats its ordinary sites as Boolean tables and checks the use
reported at each designated power site against the bit on its physical incidence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse BorderVNP.ParseBatch VPVNP.BooleanTranscript
open scoped Classical

variable {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
variable {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W)
variable (weight : J → Bool → R) (report : J → Port)

/-- The descriptor classifies a site of any prewired weighted Boolean verifier. -/
noncomputable def verifierRule (v : (BooleanLayout.layout c weighted).Site) :
    Rule (BooleanLayout.layout c weighted).network v :=
  if hw : ∃ j, BooleanLayout.weightSite c weighted j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge c weighted j
    .unary (.inl ⟨⟨edge,Or.inr ((BooleanLayout.weightEdge_dst c weighted j).trans hw.choose_spec)⟩,0⟩)
      (report j)
  else
    .truth (fun read => decide (CellBox.localRow (BooleanLayout.layout c weighted).network
      ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight)) v read = 1))

/-- On a true power site the descriptor compares the submitted use for that very index
with the distinguished physical wire. Every declared power source has its own site. -/
theorem verifierRule_at_weight (j : J) (read) (use : Port → Bool) :
    (verifierRule c weighted weight report (BooleanLayout.weightSite c weighted j)).passes read use =
      (read (.inl ⟨⟨BooleanLayout.weightEdge c weighted j,Or.inr (BooleanLayout.weightEdge_dst ..)⟩,0⟩) ==
        use (report j)) := by
  have hw : ∃ i, BooleanLayout.weightSite c weighted i = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
  have he : hw.choose = j := (BooleanLayout.weightSite c weighted).injective hw.choose_spec
  simp only [verifierRule,hw,dite_true,Rule.passes,he]

/-- With correctly supplied uses, successful ordinary factors contribute one, and
the recorded bit of a weight site contributes exactly its specified field or polynomial
entry. Rejected ordinary rows have value zero. -/
theorem verifierRule_value (v : (BooleanLayout.layout c weighted).Site)
    (read : CellBox.Lane (BooleanLayout.layout c weighted).network v → Bool) (use : Port → Bool)
    (correct : ∀ (j : J) (hv : BooleanLayout.weightSite c weighted j = v),
      read (.inl ⟨⟨BooleanLayout.weightEdge c weighted j,Or.inr ((BooleanLayout.weightEdge_dst ..).trans hv)⟩,0⟩) =
        use (report j)) :
    (if (verifierRule c weighted weight report v).passes read use then
      if hw : ∃ j, BooleanLayout.weightSite c weighted j = v then weight hw.choose (use (report hw.choose))
      else 1 else 0) = CellBox.localRow (BooleanLayout.layout c weighted).network
        ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight)) v read := by
  by_cases hw : ∃ j, BooleanLayout.weightSite c weighted j = v
  · obtain ⟨j,rfl⟩ := hw
    let h : ∃ i, BooleanLayout.weightSite c weighted i = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
    have he : h.choose = j := (BooleanLayout.weightSite c weighted).injective h.choose_spec
    rw [verifierRule_at_weight,dite_eq_left h,he]
    simp [CellBox.localRow,BooleanLayout.weight_table,correct j rfl]
  · have h := BooleanLayout.other_tables_zero_one c weighted weight v
      (fun j h => hw ⟨j,h.symm⟩) (fun e i => read (.inl ⟨e,i⟩)) (fun p i => read (.inr ⟨p,i⟩))
    rcases h with h | h <;> simp [verifierRule,hw,Rule.passes,CellBox.localRow,h]
    exact Eq.symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallySidecar

/-!
# Compact immutable metadata for the unary powers at an original site

The sidecar begins after the reserved one-copy box body. It lists only weighted
positions, in that box's fixed order. The relative report lane is local to the original
box, while the absolute address of each occurrence is assigned by the actual bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TallySidecar

open VPVNP.BurstRAM VPVNP.TapeWord DiagonalResidueRAM

/-- An original weighted position, with no field for a placement-dependent address. -/
structure Position where
  /-- Parameter number in the batch coefficient map. -/
  parameter : ℕ
  /-- Binary place of the corresponding unary power. -/
  place : ℕ
  /-- One-copy lane tied to the external use report by the cell's public equality record. -/
  stagedReportRel : ℕ
  deriving DecidableEq

/-- The three fixed-width metadata words for one original position. -/
def Position.fields (x : Position) : List ℕ := [x.parameter,x.place,x.stagedReportRel]

/-- The initial count is followed by the fixed three-word rows in source order. -/
def fields (ps : List Position) : List ℕ := ps.length :: ps.flatMap Position.fields

/-- Fixed-width least-significant-first words in the delivered string. -/
def words (H : ℕ) (ps : List Position) : List (List Bool) :=
  (fields ps).map fun k => wordBits (word H k)

/-- The literal sidecar that is placed after the common body reservation. -/
def bits (H : ℕ) (ps : List Position) : List Bool := (words H ps).flatten

/-- All fields fit in the declared site-word width. -/
def Fits (H : ℕ) (ps : List Position) : Prop := ∀ k∈fields ps, k<2^H

/-- Each stored metadata word decodes to exactly the original number. -/
theorem words_values (H : ℕ) (ps : List Position) (hf : Fits H ps) :
    (words H ps).map value = fields ps := by
  rw [words,List.map_map]
  apply List.map_congr_left (g := id) (l := fields ps) (by
    intro k hk
    simp [value_wordBits,word_val _ _ (hf k hk)]) |>.trans
  exact List.map_id _

theorem fields_length (ps : List Position) : (fields ps).length=1+3*ps.length := by
  have h : (ps.flatMap Position.fields).length=3*ps.length := by
    induction ps with
    | nil => rfl
    | cons x xs ih => simp [Position.fields,ih,Nat.mul_succ,Nat.add_comm]; omega
  simp [fields,h,Nat.add_comm]

/-- Exact delivery overhead for one site, including its empty-list encoding. -/
theorem bits_length (H : ℕ) (ps : List Position) : (bits H ps).length = H*(1+3*ps.length) := by
  simp [bits,words,List.length_flatten,List.map_map,Function.comp_def,List.map_const',
    fields_length,Nat.mul_comm]

/-- Reserving a common body capacity and a common bound on the number of marked
positions yields a finite fixed delivery width independent of the chosen profile. -/
theorem description_cap (H bodyCap maxMarked : ℕ) (body : List Bool) (ps : List Position)
    (hbody : body.length≤bodyCap) (hmarked : ps.length ≤ maxMarked) :
    H+body.length+(bits H ps).length ≤ H+bodyCap+H*(1+3*maxMarked) := by
  rw [bits_length]
  exact Nat.add_le_add (Nat.add_le_add_left hbody H) (Nat.mul_le_mul_left H (by omega))

private theorem bitsAt_of_values {w : ℕ} (m : Memory w) (p : ℕ) (xs : List Bool)
    (h : ∀ j, (hj : j<xs.length) → (m (p+j)).val=xs[j].toNat) : DiagonalTallyBits.BitsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih (p+1) ?_⟩
    · have hh := h 0 (by simp)
      rw [Nat.add_zero] at hh
      exact hh
    intro j hj
    have a := h j.succ (by simpa using hj)
    rw [List.getElem_cons_succ] at a
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using a

/-- Reading a flat bit string as an ordered list of fields loses neither addresses nor bits. -/
theorem wordsAt_of_flat {w : ℕ} (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ j, (hj : j<xs.flatten.length) → (m (p+j)).val=xs.flatten[j].toNat) :
    DiagonalTallyBits.WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    simp only [List.flatten_cons,List.length_append] at h
    refine ⟨bitsAt_of_values m p b ?_,ih (p+b.length) ?_⟩
    · intro j hj
      have hh := h j (by omega)
      simpa [List.getElem_append_left hj] using hh
    · intro j hj
      have hh := h (b.length+j) (by omega)
      simpa [List.getElem_append_right (by omega : b.length ≤ b.length+j),Nat.add_assoc] using hh

/-- The genuine delivered site string supplies exactly these field words at its
profile-independent offset, while retaining the opaque box's original bytes. -/
theorem delivered_words {description w : ℕ} (m : Memory w) (slot H capacity : ℕ)
    (fs : List CellSparse.Factor) (ps : List Position)
    (hbox : (CellSparse.Packet.Source.boxBody fs).length≤capacity)
    (hsize : H+capacity+(bits H ps).length≤description)
    (received : ∀ j : Fin description, (m (slot+j.val)).val=
      (CellSparse.Packet.Source.siteWithTally H capacity fs (bits H ps) j).toNat) :
    DiagonalTallyBits.WordsAt m (slot+H+capacity) (words H ps) := by
  have tail := (CellSparse.Packet.Source.siteWithTally_read (fun a => (m a).val) slot H capacity fs
    (bits H ps) hbox hsize received).2
  apply wordsAt_of_flat
  intro j hj
  simpa only [bits,Nat.add_assoc] using tail ⟨j,hj⟩

end TallySidecar

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterTeamClock

/-! # Charging the native host scatter to the physical team budget of Section 8.2

A cable can charge both ends to one team. The public owner table assigns those
ends to coordinate symbols, and the native group schedule charges one millionth
of each padded raw wire to the corresponding symbol. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical directed bins and stored owner words associated with the host cable rows. -/
structure Layout.ScheduledCables (l : Layout) (before : ℕ → ℕ) {n d : ℕ}
    (capacity : ℕ) (axis : Fin (n+1)) (owner : Fin d → ℕ) where
  /-- Directed endpoint labels of the cables in their actual row order. -/
  pair : Fin l.count → Label (n+1) d × Label (n+1) d
  /-- The total live cable width of a bin fits its padded block interval. -/
  binFit : ∀ p, Physical.load pair (l.liveWidth before) p ≤ capacity
  /-- For every positive-width crossing cable the physical cell owners agree with the schedule. -/
  owners : ∀ j : Fin l.count, l.width before j ≠ 0 → l.cell before j false ≠ l.cell before j true →
    l.owner before j false = owner ((pair j).1 axis) ∧ l.owner before j true = owner ((pair j).2 axis)

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- Actual owned endpoint incidence is at most twice the exterior limit in integer
millionths, using the stored load of the team executing this frame. -/
theorem Layout.incident_le_teamLimit (l : Layout) (before : ℕ → ℕ)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (teamEq : l.team = team.val)
    (rows : l.ScheduledCables before (blocks*(h*b)) D.1 (fun u : Fin g.groups => assigned (teams.owners+u.val)))
    (X : ℕ) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    l.incident before ≤ 2*(1000000*X/256) := by
  have raw := l.incident_le_raw before D.1 rows.pair
    (fun u : Fin g.groups => assigned (teams.owners+u.val)) rows.binFit rows.owners
  rw [teamEq] at raw
  have stored := TeamRowClock.ownedRaw_le_stored schedule image team
  have limit := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).2 cap
  exact raw.trans (Nat.mul_le_mul_left 2 (stored.trans limit))

/-- A successful native budget guard supplies the exact rational cap on its stored
team-total word. This also covers equality at the rounded integer threshold. -/
theorem teamCap_of_budget_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (budget : TeamBudget.Layout) (s : Bank w) (m : Memory w)
    (fields : budget.Fields (readings pub 0) (readings m)) (fit : budget.Fits (readings pub 0) w)
    {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (run : Runs pub macros TeamBudget.check s m es t mt) (team : Fin budget.teams) :
    TeamNative.unscale (readings m (budget.totals+team.val)) ≤ (budget.X₀ : ℚ)/256 := by
  have passed := ((TeamBudget.check_test pub macros budget s m fields fit).sound run).1
  exact (budget.le_teamLimit _).1 (passed.1 team.val team.isLt)

/-- The complete decoded-frame scatter executes within the physical exterior clock,
including the setup and the two endpoint tests for every public cable row. -/
theorem run_fromFrame_teamClock {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X : ℕ)
    (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    l.team = team.val → l.ScheduledCables before (blocks*(h*b)) D.1 (fun u : Fin g.groups => assigned (teams.owners+u.val)) →
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w →
    BoundedRun pub macros program s m (68+82*l.count+44*(1000000*X/256)) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  intro before base l teamEq rows fit frameFit headerFit
  have bound := l.incident_le_teamLimit before schedule image team teamEq rows X cap
  apply (run_fromFrame pub macros s m fit frameFit headerFit).mono _ (fun _ hz => hz)
  change 68+82*l.count+22*l.incident before ≤ 68+82*l.count+44*(1000000*X/256)
  omega

/-- A team that returns from the actual budget guard can start the scatter in the
guard's resulting register bank and memory, with no separate assumption on its load. -/
theorem run_after_budget_check {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (schedule : GroupWeights.ScheduleResult g teams orig (readings m))
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X : ℕ) {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (guard : Runs pub macros TeamBudget.check s m es t mt) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    let budget := TeamBudget.Layout.mk (teams.r+1) X teams.totals
    budget.Fields base before → budget.Fits base w → l.team = team.val →
    l.ScheduledCables before (blocks*(h*b)) D.1 (fun u : Fin g.groups => before (teams.owners+u.val)) →
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w →
    BoundedRun pub macros program t mt (68+82*l.count+44*(1000000*X/256)) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  intro before base l budget fields budgetFit teamEq rows fit frameFit headerFit
  have cap := teamCap_of_budget_run pub macros budget s m fields budgetFit guard team
  have preserved : readings mt = readings m :=
    ((TeamBudget.check_test pub macros budget s m fields budgetFit).sound guard).2
  have eq : mt = m := funext fun a => Fin.ext (congrFun preserved a)
  subst mt
  exact run_fromFrame_teamClock pub macros t m schedule image team X cap teamEq rows fit frameFit headerFit

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end
