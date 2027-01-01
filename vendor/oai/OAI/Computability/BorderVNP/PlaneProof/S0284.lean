module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0274
public import OAI.Computability.BorderVNP.PlaneProof.S0230
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0235
public import OAI.Computability.BorderVNP.PlaneProof.S0265
public import OAI.Computability.BorderVNP.PlaneProof.S0190
public import OAI.Computability.BorderVNP.PlaneProof.S0199
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0224
public import OAI.Computability.BorderVNP.PlaneProof.S0146
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0206
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalUnitTracePacket

/-! # Accepted unit traces from the assembled physical input

The boot, literal-advice gather, reference-column lookup, broadcast and zero-tag
selector yield the exact local trace fiber. Private returns may take any field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w R r t d link inner n m g : ℕ} {Edge Q Γ : Type} {K : Type*} [Field K]
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)

/-- At a physically selected unit tag the full table has precisely the path for
the incident link and column tests, and its field weight is one. -/
theorem Wiring.startup_unit_trace (pub : Arg → Word w)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8)
    (fuel : ℕ) (s : Bank w)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ct ticks burst clock : ℕ) :
    let mac := TeamSiteEvents.macros lib fuel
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
      let M := processorMachine (withStartup eval) pub mac s F
      Nonempty (NativePath M ticks burst clock ≃ PLift (LocalUnit u pin advised ext)) ∧
        ∀ path : NativePath M ticks burst clock,
          FieldProcessor.pathProduct (withStartup eval).program pub lib ret fuel ⟨0,s⟩ path.val = 1 := by
  intro mac f L F initial es a ma startRun cost physical reference image frame fit initZero hs hc room apart pins tickFit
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
  exact FiniteDiagonal.unitTrace_of_test F pub s eval fallsThrough lib ret fuel tickFit logical
    (fun run => (startup_zero_runs_iff f eval startRun image fit bits zero).mp run)

end TeamContraction

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- A genuine advised packet on the zero tag produces the complete local unit trace
index and its exact multiplicative field weight. -/
theorem jointPacket_unit_trace (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) {Q' Γ' : Type} {K : Type*} [Field K] {m' g' : ℕ}
    (nativeLib : Fin 8 → TeamSite.Macro Q' Γ' m' g') (ret : FieldProcessor.Returns Q' Γ' K m' 8)
    (fuel : ℕ) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let mac := TeamSiteEvents.macros nativeLib fuel
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings (processorMemory F w) (f.addr f.partner 0) = 0 →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
    packetUnitBudget A.count w f L ≤ ticks →
    let M := processorMachine (withStartup eval) pub mac s F
    Nonempty (NativePath M ticks burst clock ≃ PLift (LocalUnit u pin p.reference ext)) ∧
      ∀ path : NativePath M ticks burst clock,
        FieldProcessor.pathProduct (withStartup eval).program pub nativeLib ret fuel ⟨0,s⟩ path.val = 1 := by
  intro mac G L F f p scalar physical advice extended off count star zero stride cap room apart pins allowance
  obtain ⟨es,b,mb,run,cost,_,input,frame,_,_,ref⟩ := jointPacket_run P lib S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar physical advice extended off count star
  exact G.startup_unit_trace u pin p.reference ext header dst ibase hbase starbase pub nativeLib ret fuel s eval
    fallsThrough (jointBudget A.count w) ticks burst clock run cost input ref frame.broadcast frame.pins
    physical zero stride cap room apart (fun eq => pins (Fin.ext eq)) allowance

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCellTraceCopied

/-! # Connecting repeated field boxes to one private wire-guess prefix

The repeated box addresses each copy's interior and exterior wires together.
The private interpreter instead guesses one contiguous prefix. Guess the entire
repeated wire interval and use one strided equality record to tie every exterior
position to its delivered literal. The actual bit-major joint report follows
the delivered exterior bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse FieldDirectory VPVNP.RAMSerialization
open scoped Classical BigOperators

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits)

/-- The private edge lanes of one copy. -/
abbrev Internal := Σ e : N.Edge, Fin (N.width e)
/-- The supplied port lanes of one copy. -/
abbrev Supplied (bits : P → ℕ) := Σ p : P, Fin (bits p)

private noncomputable def index {copies : ℕ} (i : Fin copies) (wire : Wire N) : Fin (Copies.width N copies) :=
  finProdFinEquiv (i,wireNumber N wire)

/-- Every initial guessed bit is an interior or exterior lane of exactly one copy. -/
noncomputable def guessedEquiv (copies : ℕ) :
    (Fin copies → N.Assignment) × (Fin copies → Ports bits) ≃ (Fin (Copies.width N copies) → Bool) where
  toFun pair j :=
    let i := finProdFinEquiv.symm j
    match (wireNumber N).symm i.2 with
    | .inl ⟨e,k⟩ => pair.1 i.1 e k
    | .inr ⟨p,k⟩ => pair.2 i.1 p k
  invFun f := (fun i e k => f (index N i (.inl ⟨e,k⟩)), fun i p k => f (index N i (.inr ⟨p,k⟩)))
  left_inv := by
    rintro ⟨a,y⟩
    apply Prod.ext <;> funext i v k <;> simp only [index,Equiv.symm_apply_apply]
  right_inv := by
    intro g
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨u,rfl⟩ := (wireNumber N).surjective k
    cases u <;> simp [index]

/-- Supplied lanes arrive in copy order, then the directory's exterior-bit order. -/
noncomputable def publicBits {copies : ℕ} (x : Fin copies → Ports bits) : List Bool :=
  List.ofFn fun j : Fin (copies * Fintype.card (Supplied bits)) =>
    let i := finProdFinEquiv.symm j
    let p := (Fintype.equivFin (Supplied bits)).symm i.2
    x i.1 p.1 p.2

variable {F : Type*} [Fintype F]

/-- Same payload as the single-tape field scalar multiplier. -/
def reportBits {w : ℕ} (c : Fin (Fintype.card F) → Fin w → Bool) :=
  Burst.payload fun i j => c j i

private theorem reportBits_eq {w : ℕ} (c : Fin (Fintype.card F) → Fin w → Bool) :
    reportBits c = List.ofFn fun j : Fin (w*Fintype.card F) =>
      c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := by
  rw [List.ofFn_mul]
  unfold reportBits Burst.payload
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  symm
  simpa only [finProdFinEquiv,Equiv.coe_fn_mk,Nat.add_comm,Nat.mul_comm] using
    congrArg (fun z : Fin w × Fin (Fintype.card F) => c z.2 z.1) (finProdFinEquiv.symm_apply_apply (i,j))

/-- The native external literal stack includes the delivered boundary and joint subtotal. -/
noncomputable def external {copies w : ℕ} (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :=
  publicBits x ++ reportBits c

/-- Source and destination of the repeated equality row tying each guessed exterior lane. -/
noncomputable def guessedPort : CellSparse.Port :=
  ⟨Fintype.card (Internal N),Fintype.card (Wire N),1⟩

/-- Beginning and stride of the corresponding delivered exterior lane. -/
noncomputable def deliveredPort (copies : ℕ) : CellSparse.Port :=
  ⟨Copies.width N copies,Fintype.card (Supplied bits),1⟩

/-- Both repetitions use a single stored table list and a single stored tie
record for all exterior lanes, independent of the multiplicity. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) : Directory :=
  let original := Copies.directory N sites table copies w
  { original with
    records := .equal copies (Fintype.card (Supplied bits)) (guessedPort N) (deliveredPort N copies) :: original.records
    reportedCounts := original.reportedCounts.map (List.map (copies * Fintype.card (Supplied bits) + ·)) }

private theorem lookupPrefix {k : ℕ} (f : Fin k → Bool) (tail : List Bool) (i : Fin k) :
    CellSparse.lookup (List.ofFn f ++ tail) i.val = f i := by
  simp only [CellSparse.lookup,List.head?_drop,List.getElem?_append_left (by simp : i.val < (List.ofFn f).length),
    List.getElem?_ofFn,dite_eq_left i.isLt,Fin.eta,Option.getD_some]

private theorem lookupSuffix {k : ℕ} (f : Fin k → Bool) (tail : List Bool) (i : ℕ) :
    CellSparse.lookup (List.ofFn f ++ tail) (k+i) = CellSparse.lookup tail i := by
  simp only [CellSparse.lookup,List.head?_drop,List.getElem?_append_right (by simp : (List.ofFn f).length ≤ k+i),
    List.length_ofFn,Nat.add_sub_cancel_left]

/-- Every physical wire address in the interpreter's stack agrees with the
repeated field-box bank. The supplied suffix remains present verbatim. -/
theorem lookup_guessed {copies : ℕ} (a : Fin copies → N.Assignment) (y : Fin copies → Ports bits) (tail : List Bool) :
    CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ tail) = Copies.bank N a y (CellSparse.lookup tail) := by
  funext j
  by_cases h : j < Copies.width N copies
  · let i : Fin (Copies.width N copies) := ⟨j,h⟩
    rw [lookupPrefix (guessedEquiv N copies (a,y)) tail i]
    simp only [Copies.bank,dite_eq_left h,FieldDirectory.bank,Fin.eta]
    rw [dite_eq_left ((finProdFinEquiv.symm (⟨j,h⟩ : Fin (copies*Fintype.card (Wire N)))).2.isLt)]
    rfl
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [lookupSuffix,Copies.bank,dite_eq_right (by omega),Nat.add_sub_cancel_left]

private theorem guessed_read {copies : ℕ} (a : Fin copies → N.Assignment) (y : Fin copies → Ports bits)
    (tail : List Bool) (i : Fin copies) (j : Fin (Fintype.card (Supplied bits))) :
    CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ tail) ((guessedPort N).atBit i.val j.val) =
      let p := (Fintype.equivFin (Supplied bits)).symm j
      y i p.1 p.2 := by
  let p := (Fintype.equivFin (Supplied bits)).symm j
  have pos : (guessedPort N).atBit i.val j.val = (index N i (.inr p)).val := by
    simp [guessedPort,CellSparse.Port.atBit,index,number_external,p,Nat.add_comm,Nat.mul_comm]; omega
  rw [pos,lookupPrefix]
  simp [guessedEquiv,index,p]

private theorem delivered_read {copies w : ℕ} (g : Fin (Copies.width N copies) → Bool)
    (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool)
    (i : Fin copies) (j : Fin (Fintype.card (Supplied bits))) :
    CellSparse.lookup (List.ofFn g ++ external x c) ((deliveredPort N copies).atBit i.val j.val) =
      let p := (Fintype.equivFin (Supplied bits)).symm j
      x i p.1 p.2 := by
  have pos : (deliveredPort N copies).atBit i.val j.val = Copies.width N copies + (finProdFinEquiv (i,j)).val := by
    simp [deliveredPort,CellSparse.Port.atBit,Nat.add_comm,Nat.mul_comm]; omega
  rw [pos,lookupSuffix,external,publicBits,lookupPrefix]
  let read := fun (u : Fin copies × Fin (Fintype.card (Supplied bits))) =>
    let p := (Fintype.equivFin (Supplied bits)).symm u.2
    x u.1 p.1 p.2
  exact congrArg read (finProdFinEquiv.symm_apply_apply (i,j))

/-- The one repeated public record admits precisely the guessed exterior
bits supplied on this actual external literal stack. -/
theorem ties_iff {copies w : ℕ} (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) :
    equalValid (CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c))
      copies (Fintype.card (Supplied bits)) (guessedPort N) (deliveredPort N copies) ↔ y = x := by
  constructor
  · intro h
    funext i p k
    let j := Fintype.equivFin (Supplied bits) ⟨p,k⟩
    have hj := h i.val i.isLt j.val j.isLt
    rw [guessed_read N a y _ i j,delivered_read N _ x c i j] at hj
    let ly := fun s : Supplied bits => y i s.1 s.2
    let lx := fun s : Supplied bits => x i s.1 s.2
    have he := (Fintype.equivFin (Supplied bits)).symm_apply_apply ⟨p,k⟩
    exact (congrArg ly he).symm.trans (hj.trans (congrArg lx he))
  · rintro rfl i hi j hj
    exact (guessed_read N a y _ ⟨i,hi⟩ ⟨j,hj⟩).trans (delivered_read N _ y c ⟨i,hi⟩ ⟨j,hj⟩).symm

/-- For every interior assignment there is exactly one aligned full guess
prefix, and every aligned prefix decodes to exactly one interior assignment. -/
noncomputable def alignedEquiv {copies w : ℕ} (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (Fin copies → N.Assignment) ≃ {g : Fin (Copies.width N copies) → Bool //
      equalValid (CellSparse.lookup (List.ofFn g ++ external x c)) copies (Fintype.card (Supplied bits))
        (guessedPort N) (deliveredPort N copies)} where
  toFun a := ⟨guessedEquiv N copies (a,x),(ties_iff N a x x c).mpr rfl⟩
  invFun g := ((guessedEquiv N copies).symm g.val).1
  left_inv := by intro a; simp
  right_inv := by
    rintro ⟨g,hg⟩
    obtain ⟨⟨a,y⟩,rfl⟩ := (guessedEquiv N copies).surjective g
    have hy := (ties_iff N a y x c).mp hg
    subst y
    apply Subtype.ext
    simp

/-- The shifted joint-report address reads exactly its bit in the suffix of the
actual interpreter stack and in the original repeated-box validator. -/
theorem report_read {copies w : ℕ} (g : Fin (Copies.width N copies) → Bool) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    lookup (List.ofFn g ++ external x c) (copies*Fintype.card (Supplied bits)+Copies.claimAddress N copies w v i) =
      c v i := by
  have h : copies*Fintype.card (Supplied bits)+Copies.claimAddress N copies w v i =
    Copies.width N copies + (copies*Fintype.card (Supplied bits)+(finProdFinEquiv (i,v)).val) := by
    unfold Copies.claimAddress; omega
  rw [h,lookupSuffix,external,publicBits,lookupSuffix,reportBits_eq]
  simp only [lookup,List.head?_drop,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,v)).isLt,
    Fin.eta,Option.getD_some]
  exact congrArg (fun z : Fin w × Fin (Fintype.card F) => c z.2 z.1) (finProdFinEquiv.symm_apply_apply (i,v))

private theorem wordShift (b old : ℕ → Bool) (shift : ℕ) («as» : List ℕ)
    (h : ∀ i ∈ «as», b (shift+i) = old i) :
    word b («as».map (shift+·)) = word old «as» := by
  induction «as» with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,word,word,h i List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0159 (bank_claim)

/-- The literal field-directory entry of an aligned guessed prefix is exactly
the original repeated-box entry. Every prefix with a false exterior guess
contributes zero, even if its guessed field counts happen to pass. -/
theorem directory_weight {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (directory N sites table copies w).weight
        (lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c)) =
      if y = x then (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) else 0 := by
  let b := lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c)
  let old := Copies.bank N a y (Copies.claimBits w c)
  let B := Copies.directory N sites table copies w
  let D := directory N sites table copies w
  let obs := (Copies.ids N sites table a y).map fun j => (false,some j)
  have hd : D.observations b = some obs := by
    change B.observations b = some obs
    dsimp only [b]
    rw [lookup_guessed]
    apply Copies.observations
  have ho : B.observations old = some obs := Copies.observations N sites table w a y (Copies.claimBits w c)
  have hguard : ((∀ r ∈ D.records, r.Valid D.boxes b) ↔ y = x) := by
    simpa [D,directory,Copies.directory,Record.Valid] using (ties_iff N a y x c)
  have recOld : ∀ r ∈ B.records, r.Valid B.boxes old := by simp [B,Copies.directory,Record.Valid]
  have hw (row : List ℕ) (hr : row ∈ B.reportedCounts) :
      word b (row.map (copies*Fintype.card (Supplied bits)+·)) = word old row := by
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hr
    apply wordShift
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact (report_read N _ x c v i).trans (bank_claim N a y c v i).symm
  have counts : (countsValid b D.reportedCounts obs ↔ countsValid old B.reportedCounts obs) := by
    change countsValid b (B.reportedCounts.map (List.map (copies*Fintype.card (Supplied bits)+·))) obs ↔ _
    constructor
    · rintro ⟨hr,hc⟩
      refine ⟨by simpa using hr,fun i => ?_⟩
      have hi := hc ⟨i.val,by simp⟩
      simpa only [Fin.getElem_fin,List.getElem_map,hw _ (List.getElem_mem _)] using hi
    · rintro ⟨hr,hc⟩
      refine ⟨by simpa using hr,fun i => ?_⟩
      have hi := hc ⟨i.val,by simpa using i.isLt⟩
      simpa only [Fin.getElem_fin,List.getElem_map,hw _ (List.getElem_mem _)] using hi
  by_cases hy : y = x
  · subst y
    change D.weight b = if x = x then B.weight old else 0
    have hg : ((∀ r ∈ D.records, r.Valid D.boxes b) ∧ countsValid b D.reportedCounts obs) ↔
      ((∀ r ∈ B.records, r.Valid B.boxes old) ∧ countsValid old B.reportedCounts obs) :=
      ⟨fun h => ⟨recOld,counts.mp h.2⟩,fun h => ⟨hguard.mpr rfl,counts.mpr h.2⟩⟩
    simp only [ite_true,Directory.weight,hd,ho,hg]
  · change D.weight b = if y = x then _ else 0
    have bad : ¬((∀ r ∈ D.records, r.Valid D.boxes b) ∧ countsValid b D.reportedCounts obs) := fun h => hy (hguard.mp h.1)
    simp only [ite_eq_right hy,Directory.weight,hd,ite_eq_right bad]

/-- Conditioning on the true interior and guessed boundary before summing
residual native checker tapes gives the guarded repeated-box entry. -/
theorem residual_sum {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (∑ p ∈ Compact.assignmentTails (directory N sites table copies w) [] (List.ofFn (guessedEquiv N copies (a,y)))
      (external x c), TeamTape.haltWeight true p.2) =
      if y = x then (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) else 0 :=
  (Compact.assignmentTails_sum ..).trans (directory_weight ..)

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedPlacementSum

/-! # Eliminating the final canonical incidence staging

For each assignment of the cell's internal wires, the sparse ties force one
incidence word vector at each site. Its earlier private work remains free.
The packed cell-wide staging sum therefore factors into the actual private
site sums, with all multiplicities and weights retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

private def extent (s : Site) (z : Fin s.size → Bool) (j : ℕ) : Bool :=
  if h : j < s.size then z ⟨j,h⟩ else false

private noncomputable def slabValue {R : Type*} [Zero R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (z : Fin s.size → Bool) : R :=
  if (fun j => z (Fin.natAdd s.work j)) = input then (s.observe (extent s z)).elim 0 weight else 0

private theorem sum_slab {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) :
    (∑ z, slabValue s weight input z) = s.value weight input := by
  have split : (∑ z : Fin s.size → Bool, slabValue s weight input z) =
      ∑ gx : (Fin s.work → Bool) × (Fin s.incoming → Bool), slabValue s weight input (Fin.append gx.1 gx.2) :=
    ((Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp (slabValue s weight input)).symm
  rw [split,Fintype.sum_prod_type]
  unfold Site.value
  apply Finset.sum_congr rfl
  intro g _
  have h (x : Fin s.incoming → Bool) : slabValue s weight input (Fin.append g x) =
      if x = input then (s.observe (bits g x)).elim 0 weight else 0 := by
    unfold slabValue
    rw [show (fun j => Fin.append g x (Fin.natAdd s.work j)) = x from funext (Fin.append_right g x)]
    rfl
  change (∑ x, slabValue s weight input (Fin.append g x)) = _
  simp_rw [h]
  simp

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
variable {R : Type*} [CommSemiring R] (weight : N.Site → List (Bool × Option ℕ) → R)
    (merged : List (List Factor)) (base : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private abbrev sizes := fun v => (state v).size
private noncomputable abbrev address (v : {v : N.Site // cell v = c}) := siteBase N cell c siteID (sizes N state) v

/-- Contribution of a physically located site program and all of its final binding rows on the cell bank. -/
noncomputable def siteFactor (v : {v : N.Site // cell v = c}) (a : Fin (siteSize N cell c (sizes N state)) → Bool) : R :=
  let bankBits := lookup (bank N cell c (sizes N state) g a x)
  if ∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bankBits then
    ((state v.val).placedObserve merged (address N cell c siteID state v) (base v.val) bankBits).elim 0 (weight v.val)
  else 0

variable (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
    (fit : ∀ v r, r ∈ (state v).rows → r.BoxRefFits (state v).boxes.length)
    (span : ∀ v : {v : N.Site // cell v = c}, base v.val + (state v.val).boxes.length ≤ merged.length)
    (get : ∀ v : {v : N.Site // cell v = c}, ∀ j < (state v.val).boxes.length,
      merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (fixed : ∀ v : {v : N.Site // cell v = c}, ∀ o ∈ (state v.val).directory.occurrences,
      o.factor.shift (address N cell c siteID state v) = o.factor)

private noncomputable abbrev expected (v : {v : N.Site // cell v = c}) :=
  canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)

include loc fit span get fixed in
private theorem siteFactor_eq (v : {v : N.Site // cell v = c}) (a : Fin (siteSize N cell c (sizes N state)) → Bool) :
    siteFactor N cell c siteID edgeID portID state weight merged base g x v a =
    slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v)
      (siteWords N cell c siteID (sizes N state) a v) := by
  let s := state v.val
  let z := siteWords N cell c siteID (sizes N state) a v
  let off := address N cell c siteID state v
  let bankBits := lookup (bank N cell c (sizes N state) g a x)
  have guards : (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bankBits) ↔
      (fun j => z (Fin.natAdd s.work j)) = expected N cell c edgeID portID state g x hs v := by
    refine (ties_valid N cell c siteID edgeID portID state v (hs v.val) g a x merged).trans ?_
    constructor
    · intro eq
      funext j
      exact congrFun eq (Fin.cast (hs v.val) j)
    · intro eq
      funext j
      exact congrFun eq (Fin.cast (hs v.val).symm j)
  have value_eq : s.placedObserve merged off (base v.val) bankBits = s.observe (extent s z) := by
    rw [s.placed_observe merged off (base v.val) (fit v.val) (span v) (get v) (fixed v) bankBits]
    apply loc v.val
    intro j hj
    rw [extent,dite_eq_left hj]
    exact site_at N cell c (sizes N state) siteID g a x v ⟨j,hj⟩
  unfold siteFactor slabValue
  exact if_congr guards (congrArg (Option.elim · 0 (weight v.val)) value_eq) rfl

set_option maxHeartbeats 900000 in
include loc fit span get fixed in
/-- Eliminating all final staging guesses yields exactly the tensor's local product
for this cell, with the shared internal wire assignment held fixed. -/
theorem sum_siteFactor (table : N.Tables R)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (weight v) table) :
    (∑ a, ∏ v : {v : N.Site // cell v = c},
      siteFactor N cell c siteID edgeID portID state weight merged base g x v a) =
    CellAddresses.factor N cell c edgeID portID table g x := by
  let term := fun z : ∀ v : {v : N.Site // cell v = c}, Fin ((state v.val).size) → Bool =>
    ∏ v, slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) (z v)
  calc
    _ = ∑ a, term (siteWords N cell c siteID (sizes N state) a) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.prod_congr rfl; intro v _
      exact siteFactor_eq N cell c siteID edgeID portID state weight merged base g x hs loc fit span get fixed v a
    _ = ∑ z, term z := (siteWords N cell c siteID (sizes N state)).sum_comp term
    _ = ∏ v : {v : N.Site // cell v = c}, ∑ z : Fin ((state v.val).size) → Bool,
        slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) z :=
      (Fintype.prod_sum (fun (v : {v : N.Site // cell v = c}) z =>
        slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) z)).symm
    _ = CellAddresses.factor N cell c edgeID portID table g x := by
      unfold CellAddresses.factor
      apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro v _
      exact (sum_slab (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v)).trans
        (models v.val (fun e j => (wire N cell c edgeID portID v e j).elim g x) (fun p j => x (port N cell c edgeID portID v p j)))

include loc fit span get fixed in
/-- The complete sum of the physically relocated programs and their sparse bindings is
the contracted cell tensor on its actual crossing words and attached exterior ports. -/
theorem sum_cell [Fintype C] [DecidableEq C]
    (position : C → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}) (table : N.Tables R)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (weight v) table)
    (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ u : {u : P // cell (N.attach u) = c}, Fin (bits u.val) → Bool) :
    let values : ∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool := fun u =>
      match u with | .inl e => w e | .inr p => args p
    let x := (suppliedWords N cell c edgeID portID).symm values
    (∑ g, ∑ a, ∏ v : {v : N.Site // cell v = c},
      siteFactor N cell c siteID edgeID portID state weight merged base g x v a) =
    N.cellTables cell position table c w args := by
  intro values x
  refine (Finset.sum_congr rfl (fun g _ => ?_)).trans (sum_factor N cell c edgeID portID position table w args)
  refine Eq.trans ?_ (sum_siteFactor N cell c siteID edgeID portID state
    weight merged base g x hs loc fit span get fixed table models)
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentCableMemory

/-! # The cable geometry image after an actual host-scatter run

The occupied and vacant cable rows are both read-only metadata of the
host program. Their preservation follows already from separation of each
write from its inputs, including when distinct output intervals overlap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open BorderVNP.Cube RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {l : HostScatter.Layout} {before after : ℕ → ℕ}

/-- The physical interval occupied by all cable triples and both endpoint
offsets is in the host's immutable input. -/
theorem cableRectangle_input (relative : l.relative = l.cables+3*l.count) {a : ℕ}
    (lo : l.cables ≤ a) (hi : a < l.cables+5*l.count) : l.Input before a := by
  by_cases triple : a < l.cables+3*l.count
  · let i := (a-l.cables)/3
    have bound : i < l.count := by dsimp [i]; omega
    have pos : a = l.cables+3*i ∨ a = l.cables+3*i+1 ∨ a = l.cables+3*i+2 := by
      dsimp [i]; omega
    refine ⟨i,bound,false,Or.inl ?_⟩
    rcases pos with h | h | h <;> simp [HostScatter.Layout.rowReads,h]
  · let i := (a-l.relative)/2
    have bound : i < l.count := by dsimp [i]; omega
    have pos : a = l.relative+2*i ∨ a = l.relative+2*i+1 := by dsimp [i]; omega
    rcases pos with h | h
    · exact ⟨i,bound,false,Or.inl (by simp [HostScatter.Layout.rowReads,h])⟩
    · exact ⟨i,bound,true,Or.inl (by simp [HostScatter.Layout.rowReads,h])⟩

/-- A frozen post-run image reads every word of the cable geometry from
the original geometry block. -/
theorem cableRectangle_frozen (frozen : l.Frozen before after)
    (relative : l.relative = l.cables+3*l.count) {a : ℕ}
    (lo : l.cables ≤ a) (hi : a < l.cables+5*l.count) : after a = before a :=
  frozen a (cableRectangle_input relative lo hi)

private theorem prefix_frozen {w : ℕ} (fit : l.Fits w before) {i : ℕ} (hi : i ≤ l.count) :
    l.Frozen before (l.prefix before i) := by
  induction i with
  | zero => exact fun _ _ => rfl
  | succ i ih =>
    have h := ih (Nat.le_of_succ_le hi)
    exact (h.copyEnd fit hi false).copyEnd fit hi true

/-- Every concrete native host-scatter execution preserves every physical
geometry word, for all scanned sparse IDs including holes. -/
theorem cableRectangle_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : readings pub 0 = l.frame) (frame : l.Frame (readings m))
    (frameFit : l.frame+94 < 2^w) (headerFit : readings m (l.frame+63)+8 < 2^w)
    {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (run : Runs pub macros HostScatter.program s m es t mt)
    (relative : l.relative = l.cables+3*l.count) {a : ℕ}
    (lo : l.cables ≤ a) (hi : a < l.cables+5*l.count) : readings mt a = readings m a := by
  have exec := HostScatter.program_all_runs pub macros l s m fit hf frame frameFit headerFit run
  rw [exec.2.2.2]
  exact cableRectangle_frozen (prefix_frozen fit (le_refl _)) relative lo hi

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalNumberedPlacement

/-! # Numbered native rows at the public placement selected by an assigned path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BigOperators

variable {D n d b h K s B T H U : ℕ} {P Team Param Gadget : Type} {bits : P → ℕ} {N : Network D P bits}
    [Fintype Team] [Fintype Param]
    (packet : PacketPlacement Team n d b h K N) (t : Tracked Team Param Gadget B N) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (v : packet.Passing t x pos)
    (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

/-- A row indexed by the current owner, on the native columns for the
actual finite scalar and parameter arrays of this placement. -/
noncomputable def nativeRow :=
  physicalRow packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos) (t.words.number team param scalar)
    packet.label (team ∘ packet.team v.val.2.2.2.1) v.val

/-- Finite table indexing changes only the names of the original slots and
the scalar coordinates. -/
theorem numbered_pathTally :
    pathTally packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos) (t.words.number team param scalar)
      packet.label (team ∘ packet.team v.val.2.2.2.1) v.val =
    ((packet.tally t x pos v).renumber team param).numberScalars scalar :=
  pathTally_number packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team v.val.2.2.2.1)
    v.val team param scalar

/-- Sum all actual native owner rows into the batch-indexed formal tally. -/
theorem nativeRow_sum (j : Fin (H+U)) :
    (∑ i, packet.nativeRow t x pos v team param scalar i j) =
    ∑ i, DiagonalTallyRAM.tallyRow (((packet.tally t x pos v).renumber team param).numberScalars scalar) i j :=
  sum_numbered_physicalRow packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team v.val.2.2.2.1)
    v.val team param scalar j

end Diagonal.CellEntries.PacketPlacement

namespace Diagonal.CellEntries.Assigned

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical ParseTable
open scoped Classical BigOperators

variable {D n d b h K s B T k size U : ℕ}
    {Team Gadget History Hidden Pin : Type} [Fintype Team]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget B (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Fin T) (scalar : Gadget ≃ Fin U)
    (i : Pin) (v : Path N packet tags pin pos i)

/-- Current-owner subtotals on the realized public history and hidden assignment. -/
noncomputable def nativeRow :=
  (packet v.1).nativeRow (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar

/-- The path tally using the complete original slot numbering and numbered scalar directory. -/
noncomputable def nativePathTally :=
  let t := tags v.1 v.2.1
  let pl := packet v.1
  let params := numberedLabelEquiv ord k size
  pathTally pl.slot (numberTables params scalar t.tags) (pin i v.1) (fun _ => scalar ∘ pos)
    (t.words.number teams params scalar) pl.label (teams ∘ pl.team v.2.2.val.2.2.2.1) v.2.2.val

theorem nativeTally_eq :
    nativePathTally N packet tags pin pos ord teams scalar i v =
    (numbered N packet tags pin pos ord teams i v).numberScalars scalar :=
  (packet v.1).numbered_pathTally (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar

theorem nativeRow_sum (j : Fin (Branch.pairedTableParameters (k+1) size+U)) :
    (∑ a, nativeRow N packet tags pin pos ord teams scalar i v a j) =
    ∑ a, DiagonalTallyRAM.tallyRow ((numbered N packet tags pin pos ord teams i v).numberScalars scalar) a j :=
  (packet v.1).nativeRow_sum (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar j

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionHeaderPreserved

/-! # Preserving the copied common header through the native evaluation stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA RoutingISA.Transmission

variable {w : ℕ} {dst : ℕ} {bits : List Bool} {m m' : Memory w}

/-- A physical operation preserves the common bits by leaving their addresses untouched. -/
theorem FlatAt.congr (h : FlatAt m dst bits)
    (eq : ∀ i : Fin bits.length, m' (dst+i.val) = m (dst+i.val)) : FlatAt m' dst bits :=
  fun i => (eq i).trans (h i)

/-- Pin preparation writes only the two pin arrays. -/
theorem FlatAt.prepare (h : FlatAt m dst bits) (L : Pins.Layout) (guess : ℕ → Bool) (k : ℕ)
    (index : DiagonalTallyRAM.separated dst bits.length L.ibase k)
    (pin : DiagonalTallyRAM.separated dst bits.length L.hbase L.width) :
    FlatAt (Pins.preparedMemory L guess m k) dst bits := by
  apply h.congr
  intro i
  have bound := i.isLt
  apply Pins.preparedMemory_other
  · intro j hj
    rcases index with left | right <;> omega
  · intro j _ active
    have small : j < L.width := active.2
    rcases pin with left | right <;> omega

/-- Building the actual routing schedule leaves the broadcast copy outside its four
writable arrays. -/
theorem FlatAt.schedule (h : FlatAt m dst bits) (l : TableLayout) (rows : ℕ → TableRow)
    (image : l.Image rows (readings m) (readings m'))
    (apart : ∀ i : Fin bits.length, ∀ a ∈ [TableArray.widths,.ordinals,.offsets,.used],
      ¬ l.contains a (dst+i.val)) : FlatAt m' dst bits := by
  apply h.congr
  intro i
  exact Fin.ext (image.outside _ (apart i _ (by simp)) (apart i _ (by simp))
    (apart i _ (by simp)) (apart i _ (by simp)))

/-- No selected transmission role writes a protected header address at any prefix. -/
theorem FlatAt.transmit (h : FlatAt m dst bits) (rows : ℕ → Range w) (self : Word w)
    (pub : Arg → Word w) (choices : ℕ → ℕ → Bool) (k : ℕ)
    (apart : ∀ j < k, ∀ i : Fin bits.length, (rows j).protectsCell self (dst+i.val)) :
    FlatAt (tableMemory rows self pub m choices k) dst bits :=
  h.congr fun i => tableMemory_protected rows self pub m choices k _ (fun j hj => apart j hj i)

/-- The cell argument preparer writes its scratch and output intervals and two call
fields for each task. All common-header words survive the actual chronology. -/
theorem FlatAt.cells (h : FlatAt m dst bits) (tasks : ℕ → TypedBatch.Task) (k : ℕ)
    (apart : ∀ j < k, ∀ i : Fin bits.length, (tasks j).Outside w (dst+i.val)) :
    FlatAt (TypedBatch.written m tasks k) dst bits :=
  h.congr fun i => TypedBatch.preserve m tasks (Nat.zero_le k) _ (fun j _ hj => apart j hj i)

/-- On the actual sparse table fold followed by the team's concrete cell-call batch,
the native tally decoder reads the same field words that were copied from the exterior. -/
theorem fields_after_ranges_cells {aux : List Bool} {xs : List (List Bool)} {extra : ℕ}
    (hw : 0 < w) (copy : FlatAt m dst (padded (spelling aux xs) extra))
    (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w) (choices : ℕ → ℕ → Bool)
    (ranges calls : ℕ) (tasks : ℕ → TypedBatch.Task)
    (away : ∀ j < ranges, ∀ i : Fin (padded (spelling aux xs) extra).length,
      (rows j).protectsCell self (dst+i.val))
    (cell : ∀ j < calls, ∀ i : Fin (padded (spelling aux xs) extra).length,
      (tasks j).Outside w (dst+i.val)) :
    DiagonalTallyBits.WordsAt (TypedBatch.written (tableMemory rows self pub m choices ranges) tasks calls)
      (dst+1+aux.length) xs :=
  fieldsAt_padded hw dst aux xs extra ((copy.transmit rows self pub choices ranges away).cells tasks calls cell)

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentDestinations

/-! # Disjoint native host writes from the supplied slabs of the real network

Within a cell, each source or destination uses its own sparse supplied row.
Distinct cells use disjoint physical banks of the public stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0274 (ordinal_val)

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n}
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)

include rows in
private theorem owned_geometry {i : ℕ} (hi : i < l.count) {side : Bool} (owned : l.Owned mem i side) :
    ∃ e : N.CrossingEdge cell, (edgeID e.val).val = i ∧ l.width mem i = N.width e.val ∧
      l.dest mem i side = mem (l.cells+2*(endpointCell N cell side e).val+1)+endpointRow N cell edgeID portID side e := by
  let q : Quad := ⟨l.cell mem i side,mem (l.relative+2*i+side.toNat),l.dest mem i side,l.width mem i⟩
  have found : cable l mem side i = some q := by simp [cable,owned.1,owned.2.1,q]
  obtain ⟨e,atID,_,eq⟩ := (cable_some_iff rows hi side q).mp found
  exact ⟨e,atID,congrArg Quad.width eq,congrArg Quad.source eq⟩

private theorem earlier_bank (origin stride : ℕ) (room : ∀ c : Fin C, suppliedSize N cell c ≤ stride)
    (s t : Bool) (e f : N.CrossingEdge cell) (lt : endpointCell N cell s e < endpointCell N cell t f) :
    origin+(endpointCell N cell s e).val*stride+endpointRow N cell edgeID portID s e+N.width e.val ≤
      origin+(endpointCell N cell t f).val*stride+endpointRow N cell edgeID portID t f := by
  have fit := (endpointRow_fits N cell edgeID portID s e).trans (room _)
  have cells := Nat.mul_le_mul_right stride (show (endpointCell N cell s e).val+1 ≤ (endpointCell N cell t f).val from lt)
  rw [Nat.add_mul,Nat.one_mul] at cells
  omega

private theorem distinct_rows {s t : Bool} {i k : ℕ} (hi : i < m) (hk : k < m)
    (ne : (i,s) ≠ (k,t)) : (if s then m else 0)+i ≠ (if t then m else 0)+k := by
  intro eq
  cases s <;> cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true] at eq
  · exact ne (congrArg (fun z : ℕ => (z,false)) (by omega))
  · omega
  · omega
  · exact ne (congrArg (fun z : ℕ => (z,true)) (by omega))

include rows in
/-- Native writes at any two distinct owned endpoints are disjoint. Both
the within-cell order and the extent of each supplied word are derived
from the true sparse cable rows and the real final network. -/
theorem separate_destinations (origin stride : ℕ)
    (banks : ∀ c : Fin C, mem (l.cells+2*c.val+1) = origin+c.val*stride)
    (room : ∀ c : Fin C, suppliedSize N cell c ≤ stride) : l.SeparateDestinations mem := by
  intro i hi s hs k hk t ht ne
  obtain ⟨e,ei,wi,di⟩ := owned_geometry rows hi hs
  obtain ⟨f,fk,wk,dk⟩ := owned_geometry rows hk ht
  change _+_ ≤ _ ∨ _+_ ≤ _
  rw [wi,wk,di,dk,banks,banks]
  rcases lt_trichotomy (endpointCell N cell s e) (endpointCell N cell t f) with lower | same | upper
  · exact Or.inl (earlier_bank origin stride room s t e f lower)
  · have diff := distinct_rows (rows.count ▸ hi) (rows.count ▸ hk) ne
    rw [← ei,← fk] at diff
    rcases lt_or_gt_of_ne diff with lower | upper
    · have h := endpointRow_le N cell edgeID portID s t e f same lower
      rw [same]
      exact Or.inl (by omega)
    · have h := endpointRow_le N cell edgeID portID t s f e same.symm upper
      rw [same]
      exact Or.inr (by omega)
  · exact Or.inr (earlier_bank origin stride room t s f e upper)

include rows in
/-- The native chooser returns an increasing sparse embedding together with
its pointwise agreement with the physical edge IDs. The destination of every
positive crossing lane in that traversal is the canonical evaluator address. -/
theorem chosen_dest_lane {M K : ℕ} (ord : N.CrossingEdge cell ≃ Fin M) (row : Fin M ↪o Fin K)
    (loc : ∀ e, (row (ord e)).val = (edgeID e.val).val) (c : Fin C) (u : Boundary N cell c)
    (side : Bool) (here : endpointCell N cell side u.val = c) (j : Fin (N.width u.val.val)) :
    l.dest mem (row (ord u.val)).val side+j.val =
      mem (l.cells+2*c.val+1)+(suppliedOrdinal N cell c edgeID portID (.inl u) j).val := by
  let i := (edgeID u.val.val).val
  let q : Quad := ⟨l.cell mem i side,mem (l.relative+2*i+side.toNat),l.dest mem i side,l.width mem i⟩
  have hit := (rows.crossing side u.val).trans (ite_eq_left (Nat.zero_lt_of_lt j.isLt))
  have eq : q = actualQuad N cell edgeID portID l mem side u.val := by
    unfold cable at hit
    split at hit
    · contradiction
    · exact Option.some.inj hit
  have dest := congrArg Quad.source eq
  change l.dest mem i side = mem (l.cells+2*(endpointCell N cell side u.val).val+1)+endpointRow N cell edgeID portID side u.val at dest
  rw [loc]
  change l.dest mem i side+j.val = _
  rw [dest,here,Nat.add_assoc,endpointRow_at N cell edgeID portID c side u.val here]
  exact congrArg (_ + ·) (ordinal_val N cell edgeID portID c (.inl u) j).symm

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutingHeaderOperands

/-! # Matching a returned header to the operands of a native call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Packing.RoutingOutputs

private theorem onRegisteredWords {h₀ o₀ e₀ c₀ n₀ : ℕ} {m₀ : ℕ → ℕ}
    {h₁ o₁ e₁ c₁ n₁ : ℕ} {m₁ : ℕ → ℕ}
    (head : h₀=h₁) (origin : o₀=o₁) (edges : e₀=e₁) (cells : c₀=c₁)
    (entries : n₀=n₁) (memory : m₀=m₁) (observed : Header h₀ o₀ e₀ c₀ n₀ m₀) :
    Header h₁ o₁ e₁ c₁ n₁ m₁ := by
  cases head; cases origin; cases edges; cases cells; cases entries; cases memory
  exact observed

/-- Use a returned routing header at the six operands requested by its caller.
The frame address, directory origin, two geometry sizes, entry count and memory
are checked separately so the selected calendar remains folded. -/
def routingHeaderOnOperands (receipt requested : Expr) : MetaM Expr := do
  let some returned ← whnfUntil (← inferType receipt) ``Header
    | throwError "expected a routing header from the actual return"
  let some required ← whnfUntil requested ``Header
    | throwError "expected the routing header of the native call"
  let stored := returned.getAppArgs
  let «given» := required.getAppArgs
  let mut same := #[]
  for left in stored, right in «given», index in [:stored.size] do
    unless ← isDefEq left right do
      throwError "the returned routing header differs from its native call at operand {index}"
    same := same.push (← mkEqRefl left)
  return mkAppN (mkConst ``onRegisteredWords) (stored ++ «given» ++ same ++ #[receipt])

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterScheduledRows

/-! # The scheduled team clock on the actual sparse host cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical NativeIntervals HostAddress Crossing Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D m n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {il : NativeIntervals.Layout} {l : Layout}
    {before dir mem : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin il.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {code : Label (n+1) d ↪ Fin il.alphabet}
    (data : ResidentRows l il before dir mem n d blocks b h K s)
    (rows : PhysicalRows N cell il before ord row cells label code)

set_option maxHeartbeats 650000

/-- The resident scatter directory has exactly the physical per-bin loads,
including sparse holes and zero-width records. Its owner fetch on a live
endpoint is the scheduled owner of the original endpoint label. -/
noncomputable def ResidentRows.scheduledCables (hd : 0<d) (axis : Fin (n+1)) (owner : Fin d → ℕ)
    (cellOwner : ∀ c, mem (l.cells+2*cells c)=owner (label c axis))
    (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b)) :
    l.ScheduledCables mem (blocks*(h*b)) axis owner := by
  let kept (i : Fin m) : Fin l.count := Fin.cast data.count.symm (row i)
  have injective : Function.Injective kept := fun i j h => row.injective (Fin.ext (congrArg (fun x : Fin l.count => x.val) h))
  let names := cablePair ord (crossSrc N cell) (crossDst N cell) label
  let blank : Label (n+1) d := fun _ => ⟨0,hd⟩
  let names' := Function.extend kept names (fun _ => (blank,blank))
  have placed (i : Fin m) : names' (kept i) = names i := injective.extend_apply ..
  have width (i : Fin m) : l.liveWidth mem (kept i) = crossWidth N cell (ord.symm i) := by
    obtain ⟨left,right,bits⟩ := data.endpoints (row i)
    change (if l.cell mem (row i).val false = l.cell mem (row i).val true then 0 else l.width mem (row i).val) = _
    rw [left,right,bits]
    rcases rows.cable i with ⟨a,b,span⟩ | ⟨same|none,zero⟩
    · have diff : cells (crossSrc N cell (ord.symm i)) ≠ cells (crossDst N cell (ord.symm i)) :=
        fun eq => (ord.symm i).property (cells.injective eq)
      rw [a,b,ite_eq_right diff,span]
    · rw [ite_eq_left same,zero]
    · simp [none,zero]
  have hole (j : Fin l.count) (miss : j ∉ Set.range kept) : l.liveWidth mem j = 0 := by
    let r := Fin.cast data.count j
    have absent : r ∉ Set.range row := by
      rintro ⟨i,hi⟩
      exact miss ⟨i,Fin.ext (congrArg (fun z : Fin il.count => z.val) hi)⟩
    obtain ⟨a,b,span⟩ := data.endpoints r
    change (if l.cell mem j.val false = l.cell mem j.val true then 0 else l.width mem j.val) = 0
    change l.cell mem j.val false = _ at a
    change l.cell mem j.val true = _ at b
    change l.width mem j.val = _ at span
    rw [a,b,span]
    rcases rows.holes r absent with eq | zero
    · simp [eq]
    · simp [zero]
  refine ⟨names',fun p => ?_,?_⟩
  · apply le_trans _ (cap p)
    apply le_of_eq
    apply (Fintype.sum_of_injective kept injective _ _ ?_ ?_).symm
    · intro j miss
      simp [binWidth,hole j miss]
    · intro i
      simp [binWidth,placed,width,names]
  · intro j positive split
    have live : l.liveWidth mem j ≠ 0 := by simpa [Layout.liveWidth,split] using positive
    obtain ⟨i,rfl⟩ : j ∈ Set.range kept := by
      by_contra miss
      exact live (hole j miss)
    have hw : 0 < N.width (ord.symm i).val := Nat.pos_of_ne_zero (fun hz => live ((width i).trans hz))
    have cols := (rows.cable i).resolve_right fun empty => hw.ne' empty.2
    have resident := data.endpoints (row i)
    have ends := And.intro (resident.1.trans cols.1) (resident.2.1.trans cols.2.1)
    rw [placed i]
    exact ⟨(congrArg (fun k => mem (l.cells+2*k)) ends.1).trans (cellOwner _),
      (congrArg (fun k => mem (l.cells+2*k)) ends.2).trans (cellOwner _)⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalHostHeaderAtFrameTerm

/-! # Using the startup frame address in a returned routing header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Packing.RoutingOutputs
open Lean Meta Elab Term

/-- Register zero contains the startup frame address. A header read using that register
therefore describes the same routing words at the startup frame. -/
theorem hostHeaderAtFrame {readFrame startup origin cables cells entries : ℕ} {memory : ℕ → ℕ}
    (address : readFrame = startup)
    (header : Header readFrame origin cables cells entries memory) :
    Header startup origin cables cells entries memory := by
  cases address
  exact header

private def startupHeader (address header : Expr) : TermElabM Expr := do
  let some equality ← whnfUntil (← inferType address) ``Eq |
    throwError "expected the returned register's frame equality"
  let some record ← whnfUntil (← inferType header) ``Header |
    throwError "expected the observed routing header"
  let fields := record.getAppArgs
  let args := #[fields[0]!, equality.getAppArgs[2]!] ++ fields.extract 1 fields.size
  return mkAppN (mkConst ``hostHeaderAtFrame) (args ++ #[address, header])

/-- Reindex just the observed header by the numerical frame value in its processor. -/
elab (name := headerAtHostFrame) "headerAtHostFrame% " address:term:max source:term:max : term => do
  startupHeader (← elabTerm address none) (← elabTerm source none)

/-- Return the original private-layout bound and the header at the startup frame from the
pointwise publication at the same exterior and team. -/
elab (name := hostSetupAtFrame) "hostSetupAtFrame% " address:term:max publication:term:max : term => do
  let current ← elabTerm publication none
  let fit := mkProj ``And 0 current
  let header ← startupHeader (← elabTerm address none) (mkProj ``And 0 (mkProj ``And 1 current))
  return mkAppN (mkConst ``And.intro) #[← inferType fit, ← inferType header, fit, header]

end Diagonal

end BorderVNP
end Computability
end OAI

end
