module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0171
public import OAI.Computability.BorderVNP.PlaneProof.S0172
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0173
public import OAI.Computability.QuantumFactoring.BitStackListCode
public import OAI.Computability.BorderVNP.PlaneProof.S0164
public import OAI.Computability.BorderVNP.PlaneProof.S0170
public import OAI.Computability.QuantumFactoring.BitStackBooleans
public import OAI.Computability.QuantumFactoring.BitStackConstants
public import OAI.Computability.QuantumFactoring.BitStackListOps
public import OAI.Computability.QuantumFactoring.BitStackListIndex
public import OAI.Computability.QuantumFactoring.BitStackListLength
public import OAI.Computability.QuantumFactoring.BitStackBoundedUnary
public import OAI.Computability.QuantumFactoring.BitStackOptions
public import OAI.Computability.QuantumFactoring.NativeAIGAddWrapper

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBankSiteProof

/-! # Unique staging of the physical origin and terminal packets

The cell checker reads an arbitrary owning-cell assignment. The whole-cable
ties and padding records determine the auxiliary slab on every allocated bit.
The profile record on that slab then tests the actual selector and feeder data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open BankCircuit Crossing.Profile Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- Agreement with the padded physical assignment throughout the allocated slab. -/
def Stages (localBank : ℕ → Bool) (data : L.Data) : Prop :=
  ∀ k : Fin (Fintype.card R * L.stride), localBank k.val = paddedBank L data k.val

/-- All occupied lanes together with the suffix records specify exactly one slab. -/
theorem stages_iff (localBank : ℕ → Bool) (data : L.Data) (boxes : List (List Factor)) :
    Stages L localBank data ↔
      (∀ r, (padding L r).Valid boxes localBank) ∧
        ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), localBank ((L.port r).atBit i k) = data r i k := by
  constructor
  · intro h
    constructor
    · intro r
      rw [padding_valid]
      intro k hlo hk
      have hidx := (finProdFinEquiv (Fintype.equivFin R r, (⟨k,hk⟩ : Fin L.stride))).isLt
      have hbound : address L r k < Fintype.card R * L.stride := by
        simpa [address, Nat.mul_comm, Nat.add_comm] using hidx
      exact (h ⟨_,hbound⟩).trans ((padding_valid L r boxes _).mp (padded_valid L data boxes r) k hlo hk)
    · intro r i k
      exact (h ⟨_,L.atBit_lt r i k⟩).trans (padded_read L data r i k)
  · rintro ⟨hp,ha⟩ k
    exact padded_unique L data boxes localBank hp ha k.isLt

private theorem rows_iff {T : Type*} [Fintype T] (f : T → Record) (P : Record → Prop) :
    (∀ z ∈ allRows f, P z) ↔ ∀ t, P (f t) := by
  simp only [allRows,List.forall_mem_ofFn_iff]
  constructor
  · intro h t
    simpa using h (Fintype.equivFin T t)
  · exact fun h i => h _

variable {D A : ℕ} (b j : ℕ) (p : Fin A → ℕ) (x : SiteInput D A → ℕ)
variable (hx : localHeader x = headerWord b (fun i => i.elim j p))
variable (boxes : List (List Factor)) (bank : ℕ → Bool)

include hx in
/-- On any assignment of the owning cell, the emitted origin tape checks the
physical origin predicate and fixes every bit of its reserved slab. -/
theorem origin_accept_iff (first : Fin D × Bool) :
    let L := originLayout (Fin D × Bool) j A
    let phys := fun u => physicalPort b x (.inl u)
    let s := fun u => selector (A := A) (j := j) bank (phys u)
    (∀ z ∈ (origin (A := A) b first).map (RecordCode.read x), z.Valid boxes bank) ↔
      Stages L (fun t => bank (x none+t)) (fun u i k => bank ((phys u).atBit i k)) ∧ originTest first p s := by
  intro L phys s
  let g := fun t => bank (x none+t)
  let data : L.Data := fun u i k => bank ((phys u).atBit i k)
  have hbind (u : Fin D × Bool) : bind b x none (.inl u) = tie L (x none) phys u := by
    unfold bind
    rw [hx,origin_port]
    rfl
  have hports : (fun u => readPort b (headerWord b (fun i => i.elim j p)) (.inl u)) = L.port :=
    funext (origin_port b j p)
  rw [origin_read,List.forall_mem_append,List.forall_mem_map,rows_iff,hx]
  simp only [Record.valid_shift,hbind,tie_valid,originList,List.forall_mem_append,rows_iff,
    origin_padding,hports]
  change ((∀ z ∈ originRecords j p first L.port,z.Valid boxes g) ∧
    (∀ u, (padding L u).Valid boxes g)) ∧
    (∀ u (i : Fin (L.copies u)) (k : Fin (L.lanes u)), g ((L.port u).atBit i k) = data u i k) ↔ _
  rw [origin_records_iff,stages_iff L g data boxes]
  have hs (h : ∀ u (i : Fin (L.copies u)) (k : Fin (L.lanes u)), g ((L.port u).atBit i k) = data u i k) :
      (fun u => selector (A := A) (j := j) g (L.port u)) = s := by
    funext u i k
    exact congrArg finTwoEquiv.symm (h u i k)
  constructor
  · rintro ⟨⟨ht,hp⟩,ha⟩
    exact ⟨⟨hp,ha⟩,hs ha ▸ ht⟩
  · rintro ⟨⟨hp,ha⟩,ht⟩
    exact ⟨⟨(hs ha).symm ▸ ht,hp⟩,ha⟩


private abbrev TerminalRow (A : ℕ) := Unit ⊕ Unit ⊕ Fin A
private abbrev spoke {A : ℕ} : TerminalRow A := .inl ()
private abbrev input {A : ℕ} : TerminalRow A := .inr (.inl ())
private abbrev feeder {A : ℕ} (a : Fin A) : TerminalRow A := .inr (.inr a)

/-- Block coordinates of an original terminal bit agree with its consecutive linear address. -/
theorem input_address (i : Fin j) (k : Fin b) :
    let o := (terminalLayout j b p).port (.inr (.inl ()))
    o.atBit i k = o.atBit 0 (finProdFinEquiv (i,k)).val := by
  simp [BankLayout.port,Port.atBit,terminalLayout,Nat.mul_comm,Nat.add_comm,Nat.add_assoc]

private theorem terminal_reads (g : ℕ → Bool) (phys : TerminalRow A → Port) (orig : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let s := selector (A := A) (j := j) bank (phys spoke)
    let f := feeders (b := b) p bank (fun a => phys (feeder a))
    (∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)),
      g ((L.port r).atBit i k) = terminalData p s f orig r i k) ↔
      ((∀ (i : Fin j) (k : Fin (Nat.clog 2 A)), g ((L.port spoke).atBit i k) = bank ((phys spoke).atBit i k)) ∧
        ∀ a (i : Fin (p a)) (k : Fin b), g ((L.port (feeder a)).atBit i k) = bank ((phys (feeder a)).atBit i k)) ∧
      ∀ k : Fin (j*b), g ((L.port input).atBit 0 k.val) = orig k := by
  intro L s f
  constructor
  · intro h
    refine ⟨⟨fun i k => ?_,fun a i k => h (feeder a) i k⟩,fun z => ?_⟩
    · simpa [terminalData,spoke,s,selector] using h spoke i k
    · obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective z
      rw [← input_address b j p i k]
      exact h input i k
  · rintro ⟨⟨hs,hf⟩,ho⟩ (⟨⟩ | ⟨⟩ | a) i k
    · simpa [terminalData,s,selector] using hs i k
    · exact (congrArg g (input_address b j p i k)).trans (ho _)
    · exact hf a i k

include hx in
/-- The terminal's packet ties the selector and all feeder cables. Once its clipped
hook rows supply the gathered input, its checks fix the entire slab and test the
order-preserving physical feeder routing. -/
theorem terminal_accept_iff (hp : ∑ a, p a = j) (orig : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let phys := fun r => physicalPort b x (.inr r)
    let s := selector (A := A) (j := j) bank (phys (.inl ()))
    let f := feeders (b := b) p bank (fun a => phys (.inr (.inr a)))
    ((∀ z ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x), z.Valid boxes bank) ∧
      ∀ k : Fin (j*b), bank (((L.port (.inr (.inl ()))).shift (x none)).atBit 0 k.val) = orig k) ↔
      Stages L (fun t => bank (x none+t)) (terminalData p s f orig) ∧ terminalTest p s f orig := by
  intro L phys s f
  let g := fun t => bank (x none+t)
  let data := terminalData p s f orig
  have hbS : bind b x none (.inr spoke) = tie L (x none) phys spoke := by
    unfold bind
    rw [hx,terminal_port b j p hp]
    rfl
  have hbF (a : Fin A) : bind b x (some a) (.inr (feeder a)) = tie L (x none) phys (feeder a) := by
    unfold bind
    rw [hx,terminal_port b j p hp]
    rfl
  rw [terminal_read,List.forall_mem_append,List.forall_mem_map,hx]
  simp only [List.forall_mem_cons,List.forall_mem_ofFn_iff,Record.valid_shift,terminalList,rows_iff,
    terminal_port b j p hp,terminal_padding b j p hp,hbS,hbF,tie_valid,Port.atBit_shift]
  change (((profileValid g j (L.port spoke) (Nat.clog 2 A) (List.ofFn p)
      (routes A b (L.port input) (fun a => L.port (feeder a))) ∧
    (∀ r, (padding L r).Valid boxes g)) ∧
      (∀ (i : Fin j) (k : Fin (Nat.clog 2 A)), g ((L.port spoke).atBit i k) = bank ((phys spoke).atBit i k)) ∧
        ∀ a (i : Fin (p a)) (k : Fin b), g ((L.port (feeder a)).atBit i k) = bank ((phys (feeder a)).atBit i k)) ∧
    (∀ k : Fin (j*b), g ((L.port input).atBit 0 k.val) = orig k)) ↔ _
  rw [terminal_record_iff,stages_iff L g data boxes]
  have hparts := terminal_reads b j p bank g phys orig
  have replace (h : ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), g ((L.port r).atBit i k) = data r i k) :
      (terminalTest p (selector g (L.port spoke)) (feeders p g (fun a => L.port (feeder a)))
          (external (j := j) (b := b) g (L.port input))) ↔ terminalTest p s f orig := by
    have hs : selector (A := A) (j := j) g (L.port spoke) = s := by
      funext i k
      exact (congrArg finTwoEquiv.symm (h spoke i k)).trans (finTwoEquiv.symm_apply_apply _)
    have hf : feeders (b := b) p g (fun a => L.port (feeder a)) = f := by
      funext a i k
      exact h (feeder a) i k
    have ho : external (j := j) (b := b) g (L.port input) = orig := by
      apply blocks.injective
      funext i k
      rw [external,Equiv.apply_symm_apply]
      exact h input i k
    rw [hs,hf,ho]
  constructor
  · rintro ⟨⟨⟨ht,hp'⟩,hbind⟩,ho⟩
    have ha := hparts.mpr ⟨hbind,ho⟩
    exact ⟨⟨hp',ha⟩,(replace ha).mp ht⟩
  · rintro ⟨⟨hp',ha⟩,ht⟩
    have hh := hparts.mp ha
    exact ⟨⟨⟨(replace ha).mpr ht,hp'⟩,hh.1⟩,hh.2⟩

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicRelativeRounds

/-!
# Dynamic motion selection throughout the finite catalog sequence

Each row carries the motion chosen for its pack. Dispatching the finite
candidate list retains the modular cost of the individual site updates.
The bound is chosen once for the prepared rounds, before any cover depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Semantics when the motion index is supplied on the row's input wires. -/
def MotionRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ)
    (f : Frame (Fin p.moves ⊕ (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕
      ProductSlots q (d+2*p.depth+2*p.depth)))) (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ (n : Fin p.moves) shift x (hx : normalize x ∈ S),
    f.eval (Sum.elim (fun u => decide (u=n)) (siteInput enum S _ _ shift x hx)) =
      Sum.elim (tileWord enum _ (moved p n shift x)) (fun t => decide (t = movedIndex p e S n shift x hx))

/-- A single circuit per depth handles all motions. Every descriptor of a
pack may read the same one-hot motion choice and posttranslation. -/
theorem motionRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, MotionRow enum p e S d f ∧ f.size ≤ C*(d+1)^k := by
  choose C k h using siteRow_frames enum p e S
  let M := Finset.univ.sup C
  let u := Finset.univ.sup k
  let l : TimeBound := TimeBound.variable + .const (2*p.depth)
  let Y : TimeBound := .const (90*q) * l + .const (p.nextSites e S).card
  let B : TimeBound := 1 + .const (p.moves*M) * TimeBound.variable^u + Y * .const (4*p.moves+1)
  obtain ⟨A,b,_,_,hB⟩ := B.growth
  refine ⟨A,b,?_⟩
  intro d hd
  choose rows hr hs using fun i => h i d hd
  obtain ⟨f,hf,he⟩ := catalogDispatch rows
  refine ⟨f,?_,?_⟩
  · intro n shift x hx
    rw [he,hr n shift x hx]
  · have hb (i) : (rows i).size ≤ M*(d+1)^u := (hs i).trans (Nat.mul_le_mul
      (Finset.le_sup (Finset.mem_univ i)) (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ i))))
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hout : Fintype.card (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) = Y.eval (d+1) := by
      simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width,Y,l,TimeBound.eval_add,TimeBound.eval_mul]
      ring
    have htotal := hB (d+1) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_const,
      TimeBound.eval_numeral,TimeBound.eval_variable] at htotal
    rw [hout,Fintype.card_fin] at hf
    apply hf.trans
    rw [Nat.mul_assoc] at htotal
    exact (Nat.add_le_add_right (Nat.add_le_add_left hsum 1) _).trans htotal

/-- All chosen rounds have one depth-polynomial gate bound. The catalogs
may be prepared recursively from the preceding relative types. -/
theorem finiteRound_frames (enum : Fin q ≃ I) (e : PaidIdentity K D m)
    (initial : Finset (HyperbolicHost I)) (round : ℕ → Finset (HyperbolicHost I) → Pattern I D)
    (b : ℕ) :
    ∃ C k : ℕ, ∀ (j : Fin b) (d : ℕ), 1 ≤ d →
      let S := siteCatalogs e initial round j
      ∃ f, MotionRow enum (round j S) e S d f ∧ f.size ≤ C*(d+1)^k := by
  choose C k h using fun j : Fin b =>
    motionRow_frames enum (round j (siteCatalogs e initial round j)) e (siteCatalogs e initial round j)
  refine ⟨Finset.univ.sup C,Finset.univ.sup k,?_⟩
  intro j d hd
  obtain ⟨f,hf,hs⟩ := h j d hd
  exact ⟨f,hf,hs.trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ j))
    (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ j))))⟩

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicRelativeBank

/-!
# Successor rows for inserted terminals and bank sites

The relative seed address and the bank site are a single finite lookup key.
Their canonical chart fixes the lifted position before any counts are known.
The output row applies the shared seed translation to this position and
records the resulting tile together with its next-catalog index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Fixed chart position of an inserted public site, indexed by bin and bank site. -/
noncomputable def bankPoint (p : Pattern I D) (e : PaidIdentity K D m) (t : Fin p.bins × BankSite e) :
    HyperbolicHost I := (p.chart t.1).atSite (bankPosition e t.2)

/-- The catalog index of an inserted site is chosen independently of its
seed tile, histogram and private bits. -/
noncomputable def bankIndex (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (t : Fin p.bins × BankSite e) : ↥(p.nextSites e S) :=
  ⟨normalize (bankPoint p e t),
   Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)⟩

/-- The type emitted from the finite key names the exact position in the
posttranslated tile, on its boundary as well as in its interior. -/
theorem bankIndex_exact (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (t : Fin p.bins × BankSite e) (shift : I → gamma 1) :
    (bankIndex p e S t).val = normalize (translatePoint shift (bankPoint p e t)) :=
  (normalize_translate shift (bankPoint p e t)).symm

/-- Semantics of an inserted site descriptor. The input contains just the
one-hot seed/site key and the actual output-level tile of the seed. -/
def BankRow (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ) (f : Frame ((Fin p.bins × BankSite e) ⊕ ProductSlots q d)
      (ProductSlots q d ⊕ ↥(p.nextSites e S))) : Prop :=
  ∀ t (shift : I → gamma 1),
    f.eval (Sum.elim (fun v => decide (v=t)) (productWires d fun i => (shift (enum i) : Deck d))) =
      Sum.elim (tileWord enum d (translatePoint shift (bankPoint p e t))) (fun v => decide (v = bankIndex p e S t))

private noncomputable def zeroTileInputs (T : Type*) [Fintype T] (q d : ℕ) :
    Frame (T ⊕ ProductSlots q d) (T ⊕ (ProductSlots q d ⊕ ProductSlots q d)) :=
  (Frame.initial id).step (fun j => match j with
    | .inl t => .input (.inl t)
    | .inr (.inl s) => .input (.inr s)
    | .inr (.inr s) => .const (deckWires d 1 s.2))

private theorem zeroTileInputs_size (T : Type*) [Fintype T] (q d : ℕ) :
    (zeroTileInputs T q d).size ≤ Fintype.card T + 180*q*(d+1) := by
  unfold zeroTileInputs
  apply (Frame.step_size_le _ _ 1 ?_).trans
  · simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]; ring_nf; exact le_rfl
  · rintro (t | s | s) <;> rfl

set_option maxHeartbeats 1200000 in
/-- One circuit for all seed addresses and profile sites at the indicated depth.
The fixed chart lookup and modular deck multiplication have polynomial cost. -/
theorem bankRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, BankRow enum p e S d f ∧ f.size ≤ C*(d+1)^k := by
  let T := Fin p.bins × BankSite e
  let g (_ : Fin q) : Cover.Frame.SL := 1
  have hg (i) : Cover.Frame.Clears (g i) 0 := Cover.Frame.clears_lattice 1 (Subgroup.one_mem _)
  obtain ⟨M,k,h⟩ := geometricPackRow_frames (T := T) (I := ↥(p.nextSites e S)) hg
  simp only [Nat.mul_zero,Nat.add_zero] at h
  let B : TimeBound := .const (Fintype.card T) + .const (180*q) * TimeBound.variable +
    .const M * TimeBound.variable^k
  obtain ⟨C,u,_,_,hB⟩ := B.growth
  refine ⟨C,u,?_⟩
  intro d hd
  let types (t : T) (i : Fin q) := (bankPoint p e t (enum i)).toSL2R
  let classify (t : T) (_ : Fin q → Cover.Frame.SL) (v : ↥(p.nextSites e S)) := decide (v = bankIndex p e S t)
  obtain ⟨row,hs,he⟩ := h d hd (Equiv.refl _) types classify
  refine ⟨row.subst (zeroTileInputs T q d),?_,?_⟩
  · intro t shift
    let v := Sum.elim (fun s : T => decide (s=t)) (productWires d fun i => (shift (enum i) : Deck d))
    have hread : (zeroTileInputs T q d).eval v = rowInput t (fun i => (shift (enum i) : Deck d)) (fun _ => (1 : Deck d)) := by
      funext j
      rcases j with t | s | s <;> simp [zeroTileInputs,v,rowInput,productWires,Expr.eval]
    change (row.subst _).eval v = _
    funext j
    rw [Frame.subst_eval,hread]
    have hout := he t (fun i => shift (enum i)) (fun _ => (1 : gamma 1))
    simp only [g,Equiv.refl_apply,map_one,one_mul,QuotientGroup.mk_one] at hout
    refine (congrFun hout j).trans ?_
    rcases j with ⟨i,s⟩ | v
    · change deckWires _ (Cover.Frame.frameCarry (gammaSL 1 (shift (enum i)) * types t i) : Deck _) s = _
      rw [Cover.Frame.frameCarry,mul_smul,UpperHalfPlane.toSL2R_smul_I]
      rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,classify,decide_eq_true_eq]
  · rw [Frame.subst_size]
    have bound := hB (d+1) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,
      TimeBound.eval_const] at bound
    exact (Nat.add_le_add (zeroTileInputs_size T q d) hs).trans bound

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicEndpointCharge

/-!
# Successor charge flags on the physical sewn network

Hooks and bank cables are charged. Each retained interval inherits its old
cable's charge, so a present frozen cable can keep its width and both sites
while being excluded from the next shortening population.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows SeedIntervals CombiningStep VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)

private abbrev Pins := Source e B A nSites nEdges nSeeds w ⊕
  Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w

/-- Append one successor charge bit to every row while retaining its separate occupancy. -/
abbrev Charged (B : Type*) (sites edges w : ℕ) := Next B sites edges w ⊕ Fin edges

private def inherited : Serializer.Row nEdges D ⊕ (A × TemplateEdge e) → Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w)
  | .inr _ => .const true
  | .inl r => if r.2.2.val = 2 then .input (.inl (.inr (.inl (r,.inl .charged)))) else .const true

private noncomputable def chargeBit (i : Fin (edgeCapacity e nEdges nSeeds)) : Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w) :=
  (.input (.inr (.inr i)) : Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w)).and
    (inherited e B nSites nEdges w ((candidateEquiv e nEdges seed).symm i))

variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- Charge computation using shared presence bits from the completed successor serializer. -/
noncomputable def withCharges : Frame (Source e B A nSites nEdges nSeeds w)
    (Charged B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w) :=
  let reads := (Frame.initial id).step (chargeBit e B nSites nEdges w seed)
  (reads.withInput.select (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)).subst f.withInput

omit [NeZero D] in
/-- Each reserved cable row incurs at most three gates for the successor charge. -/
theorem withCharges_size : (withCharges e B nSites nEdges w seed f).size ≤ f.size + 3 * edgeCapacity e nEdges nSeeds := by
  have single (i : Fin (edgeCapacity e nEdges nSeeds)) : (chargeBit e B nSites nEdges w seed i).size ≤ 3 := by
    unfold chargeBit inherited
    cases (candidateEquiv e nEdges seed).symm i with
    | inr _ => exact le_rfl
    | inl r => by_cases hr : r.2.2.val = 2 <;> simp [hr,StatementCircuit.Expr.size]
  have hs := Frame.step_size_le (Frame.initial id) _ 3 single
  simp only [Frame.initial_size,Fintype.card_fin,zero_add] at hs
  simpa only [withCharges,Frame.subst_size,Frame.select_size,Frame.withInput_size,Nat.mul_comm 3] using Nat.add_le_add_left hs f.size

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

omit [NeZero D] in
/-- Site and cable bits, including occupancy, agree with the previous frame. -/
theorem withCharges_table (j : Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w) :
    (withCharges e B nSites nEdges w seed f).eval x (.inl j) = f.eval x j := by
  simp [withCharges]

omit [NeZero D] in
private theorem withCharges_read (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr i) = (f.eval x (.inr i) &&
      (((candidateEquiv e nEdges seed).symm i).elim
        (fun r => if r.2.2.val = 2 then x (.inr (.inl (r,.inl .charged))) else true)
        (fun _ => true))) := by
  simp only [withCharges,Frame.subst_eval,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,
    Frame.step_eval,chargeBit,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq]
  cases (candidateEquiv e nEdges seed).symm i with
  | inr _ => rfl
  | inl r => by_cases h : r.2.2.val = 2 <;> simp [inherited,h,StatementCircuit.Expr.eval]

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

include src out in
/-- Every physical cable's stored charge is the exact geometric post-mask of the sewn pack. -/
theorem withCharges_edge (z : EdgeShape e p bin perm) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr (edgeRows e p bin perm old seed.toEmbedding z)) =
      postMask p bin perm e positive q z := by
  have present : f.eval x (.inr (edgeRows e p bin perm old seed.toEmbedding z)) = true := (out.occupied _).mpr ⟨z,rfl⟩
  rw [withCharges_read,present,Bool.true_and]
  rcases z with (u | u) | c | ⟨a,v⟩
  · let r : Serializer.Row nEdges D := (old u.val.1,u.val.2,0)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inl (.inl u)) = candidateEquiv e nEdges seed (.inl r) :=
      (hook_candidate e p bin perm old seed.toEmbedding u).1.trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    rfl
  · let r : Serializer.Row nEdges D := (old u.val.1,u.val.2,1)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inl (.inr u)) = candidateEquiv e nEdges seed (.inl r) :=
      (hook_candidate e p bin perm old seed.toEmbedding u).2.trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    rfl
  · let r : Serializer.Row nEdges D := (old c.val.1,c.val.2,2)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inr (.inl c)) = candidateEquiv e nEdges seed (.inl r) :=
      (retained_candidate e p bin perm old seed.toEmbedding c).trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    exact ((src.directory r).flags c.val.1 rfl).1
  · rw [← candidateEquiv_bank e p bin perm old seed a v,Equiv.symm_apply_apply]
    rfl

include out in
/-- Every reserved hole is inactive, independently of its stale inherited charge word. -/
theorem withCharges_hole (i : Fin (edgeCapacity e nEdges nSeeds)) (hi : i ∉ Set.range (edgeRows e p bin perm old seed.toEmbedding)) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr i) = false := by
  have hn : f.eval x (.inr i) = false := Bool.not_eq_true _ |>.mp ((out.occupied i).not.mpr hi)
  rw [withCharges_read,hn,Bool.false_and]

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketEncodeDigit

/-! # Physical execution of the sparse integer digit writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The digit writer changes only register 20 and fills consecutive scratch addresses. -/
structure Written (start : NatState) (bs : List Bool) (finish : NatState) : Prop where
  /-- Every other register is preserved. -/
  regs : ∀ j, j ≠ 20 → finish.reg j = start.reg j
  /-- Cursor immediately past the encoded digits. -/
  cursor : finish.reg 20 = start.reg 20 + bs.length
  /-- Chronological writes of the digits. -/
  mem : finish.mem = putDigits start.mem (start.reg 20) bs

/-- Consecutive digit writes preserve all other registers and concatenate their outputs. -/
theorem Written.append {s t z : NatState} {xs ys : List Bool}
    (a : Written s xs t) (b : Written t ys z) : Written s (xs++ys) z :=
  ⟨fun j hj => (b.regs j hj).trans (a.regs j hj),
    by rw [b.cursor,a.cursor,List.length_append,Nat.add_assoc],
    by rw [putDigits_append, ← a.mem, ← a.cursor, b.mem]⟩

private theorem single_run (s : Bank w) (m : Memory w) (r : Reg) (b : Bool)
    (value : readings s r = b.toNat) (one : readings s 1 = 1)
    (fit : readings s 20 + 1 < 2^w) :
    BoundedRun pub macros (emit false r) s m 2 (Written (.ofWords s m) [b]) := by
  let z := NatState.ofWords s m
  have safe : (emit false r).fixedSafe w (readings pub) z := by
    simpa [emit, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, addressOpFits, z, NatState.ofWords,
      one] using fit
  apply ((emit false r).runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j hj => ?_,?_,?_⟩ <;>
    simp_all [emit, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, putDigits]

/-- Each emitted logical digit has either one or two actual stores. -/
theorem emit_run (e : Bool) (s : Bank w) (m : Memory w) (r : Reg) (hr : r ≠ 20) (b : Bool)
    (value : readings s r = b.toNat) (c : Constants (readings s))
    (fit : readings s 20 + (tags e [b]).length < 2^w) :
    BoundedRun pub macros (emit e r) s m 4 (Written (.ofWords s m) (tags e [b])) := by
  cases e with
  | false =>
    exact (single_run s m r b value c.2.1 fit).mono (by decide) fun _ h => h
  | true =>
    change readings s 20 + 2 < 2^w at fit
    have first := single_run (pub := pub) (macros := macros) s m 0 false c.1 c.2.1 (by omega)
    apply first.seq (b := emit false r) (t := 2)
    intro t mt h
    have cursor : readings t 20 = readings s 20+1 := h.cursor
    have next := single_run (pub := pub) (macros := macros) t mt r b
      ((h.regs r hr).trans value) ((h.regs 1 (by decide)).trans c.2.1) (by omega)
    exact next.mono le_rfl fun _ h' => h.append h'

private theorem divide_run (s : Bank w) (m : Memory w) (a : ℕ) (hv : readings s 16 = a)
    (two : readings s 18 = 2) :
    BoundedRun pub macros (.block [.binary .mod 17 16 18, .binary .div 16 16 18]) s m 2
      (fun z => z.reg 16 = a/2 ∧ z.reg 17 = a.bodd.toNat ∧
        (∀ j, j ≠ 16 → j ≠ 17 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let block := Code.block [.binary .mod 17 16 18, .binary .div 16 16 18]
  have safe : block.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [block, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, NatState.ofWords, two]
  apply (block.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    NatState.ofWords, hv, two, Nat.mod_two_of_bodd]
  intro j h16 h17
  simp [h16,h17]

/-- One native division step emits a zero tag and the least significant bit. -/
theorem digit_run (e : Bool) (s : Bank w) (m : Memory w) (a : ℕ)
    (c : Constants (readings s)) (hv : readings s 16 = a)
    (fit : readings s 20 + (tags e [false,a.bodd]).length < 2^w) :
    BoundedRun pub macros (digit e) s m 10 (fun z =>
      z.reg 16 = a/2 ∧ (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (tags e [false,a.bodd]).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e [false,a.bodd])) := by
  rw [show [false,a.bodd] = [false] ++ [a.bodd] by rfl, tags_append, List.length_append] at fit
  apply (divide_run (pub := pub) (macros := macros) s m a hv c.2.2).seq (b := .seq (emit e 0) (emit e 17)) (t := 8)
  rintro t mt ⟨quotient,remainder,regs,mem⟩
  have ct : Constants (readings t) :=
    ⟨(regs 0 (by decide) (by decide)).trans c.1, (regs 1 (by decide) (by decide)).trans c.2.1,
      (regs 18 (by decide) (by decide)).trans c.2.2⟩
  have cursor : readings t 20 = readings s 20 := regs 20 (by decide) (by decide)
  apply (emit_run (pub := pub) (macros := macros) e t mt 0 (by decide) false ct.1 ct (by omega)).seq (b := emit e 17) (t := 4)
  intro u mu h
  have cu := Fixed.constants (fun j _ _ _ hj => h.regs j hj) ct
  have curu : readings u 20 = readings t 20 + (tags e [false]).length := h.cursor
  apply (emit_run (pub := pub) (macros := macros) e u mu 17 (by decide) a.bodd
    ((h.regs 17 (by decide)).trans remainder) cu (by omega)).mono le_rfl
  intro z g
  have total := h.append g
  rw [← tags_append] at total
  exact ⟨(total.regs 16 (by decide)).trans quotient,
    fun j ha hb hc => (total.regs j hc).trans (regs j ha hb),
    total.cursor.trans (congrArg (· + _) cursor),
    total.mem.trans (by change putDigits (readings mt) (readings t 20) _ = _; rw [cursor]; exact congrArg (fun f => putDigits f _ _) mem)⟩

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketReadMany

/-! # Bounded counted-list traversal for the native packet decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

/-- A checked conversion of a binary length to unary loop tokens. Its clock is measured in
the number of declared members, each of which has a nonempty literal packet encoding. -/
structure CountRoutine (k : Fin 3) where
  /-- Program using the digit scratch stack and the designated list counter. -/
  program : Program Register
  /-- Absolute numerical clock multiplier. -/
  scale : ℕ
  /-- Conversion leaves every other counter and both public streams intact. -/
  runs (n : ℕ) (rest out : List Bool) (ct : Fin 3 → List Bool) (hc : ct k = []) :
    ∃ c ≤ scale*(n+1)^2, Runs program
      (Function.update (bank rest out ct) Register.digits n.bits.reverse)
      (bank rest out (Function.update ct k (List.replicate n true))) c

private theorem update_count (k : Fin 3) (s out : List Bool) (ct : Fin 3 → List Bool) (v : List Bool) :
    Function.update (bank s out ct) (Register.counter k) v = bank s out (Function.update ct k v) := by
  funext r
  cases r <;> simp [bank,Function.update]

private def visitsCost {α : Type} (src : α → List Bool) (C : ℕ) (xs : List α) :=
  (xs.map (fun a => C*((src a).length+1)^2+1)).sum

private theorem visitsCost_le {α : Type} (src : α → List Bool) (C : ℕ)
    (hp : ∀ a, 0 < (src a).length) (xs : List α) :
    visitsCost src C xs ≤ (4*C+1)*(xs.flatMap src).length^2 := by
  induction xs with
  | nil => simp [visitsCost]
  | cons a «as» ih =>
    have hl := hp a
    have hw : (src a).length+1 ≤ 2*(src a).length := by omega
    have he := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hw 2)
    have hu : 1 ≤ (src a).length^2 := Nat.one_le_pow _ _ hl
    simp only [visitsCost, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append] at ih ⊢
    nlinarith only [ih,he,hu,Nat.zero_le (C*(src a).length*(«as».flatMap src).length),
      Nat.zero_le ((src a).length*(«as».flatMap src).length)]

private theorem many_runs {α : Type} {src dst : α → List Bool} {K : Finset (Fin 3)} (k : Fin 3)
    (hk : k ∉ K) (p : Reader src dst K) (xs : List α) (rest out : List Bool)
    (ct : Fin 3 → List Bool) (hc : ∀ j ∈ K, ct j = []) (h0 : ct k = []) :
    ∃ c ≤ visitsCost src p.scale xs+1, Runs (.loop (.counter k) p.program p.program)
      (bank (xs.flatMap src ++ rest) out (Function.update ct k (List.replicate xs.length true)))
      (bank rest ((xs.flatMap dst).reverse ++ out) ct) c := by
  induction xs generalizing out with
  | nil =>
    have he : Function.update ct k [] = ct := by rw [← h0, Function.update_eq_self]
    simp only [List.length_nil, List.replicate_zero, he, List.flatMap_nil, List.nil_append,
      List.reverse_nil, visitsCost, List.map_nil, List.sum_nil, Nat.zero_add]
    exact ⟨1,le_rfl,Runs.loop_nil h0⟩
  | cons a «as» ih =>
    let ctx := Function.update ct k (List.replicate «as».length true)
    obtain ⟨u,hu,run⟩ := p.runs a («as».flatMap src ++ rest) out ctx (fun j hj => by
      have he : j ≠ k := fun h => hk (h ▸ hj)
      simpa only [ctx,Function.update_of_ne he] using hc j hj)
    obtain ⟨v,hv,again⟩ := ih ((dst a).reverse ++ out)
    let start := bank (src a ++ («as».flatMap src ++ rest)) out
      (Function.update ct k (List.replicate (a::«as»).length true))
    have hs : start (.counter k) = true :: List.replicate «as».length true := by simp [start,bank,List.replicate_succ]
    have hup : Function.update start (.counter k) (List.replicate «as».length true) =
        bank (src a ++ («as».flatMap src ++ rest)) out ctx := by
      simp only [start,update_count,Function.update_idem,ctx]
    have hloop := Runs.loop_true (p := p.program) hs (hup.symm ▸ run) again
    refine ⟨v+u+1,?_,?_⟩
    · simp only [visitsCost, List.map_cons,List.sum_cons] at hv ⊢
      omega
    · simpa only [start,List.flatMap_cons,List.reverse_append,List.append_assoc] using hloop

/-- Execute the count header, fill a designated counter and visit each serialized member.
The child program sees the remaining count on its caller-owned stack. -/
def readMany {α : Type} {src dst : α → List Bool} {K : Finset (Fin 3)}
    (k : Fin 3) (counter : CountRoutine k) (p : Reader src dst K)
    (hk : k ∉ K) (hp : ∀ a, 0 < (src a).length) :
    Reader (fun xs : List α => wire [xs.length] ++ xs.flatMap src) (fun xs => xs.flatMap dst) (insert k K) where
  program := .seq (readScalarCode .digits (fun b => [b]))
    (.seq counter.program (.loop (.counter k) p.program p.program))
  scale := 8+counter.scale+(4*p.scale+1)
  runs xs rest out ct h := by
    let tail := xs.flatMap src ++ rest
    let s := bank (wire [xs.length] ++ tail) out ct
    have h0 := h k (Finset.mem_insert_self ..)
    obtain ⟨u,hu,word⟩ := readScalarCode_runs s .digits (by decide) (by decide) (fun b => [b])
      xs.length.bits tail (by simp [s,bank]) rfl
    have he : Function.update (Function.update s .input tail) .digits
        ((xs.length.bits.flatMap fun b => [b]).reverse ++ s .digits) =
        Function.update (bank tail out ct) .digits xs.length.bits.reverse := by
      funext r; cases r <;> simp [s,bank,Function.update]
    rw [he] at word
    obtain ⟨v,hv,tokens⟩ := counter.runs xs.length tail out ct h0
    obtain ⟨w,hw,body⟩ := many_runs k hk p xs rest out ct (fun j hj => h j (Finset.mem_insert_of_mem hj)) h0
    refine ⟨w+v+u,?_,?_⟩
    · have hvst := visitsCost_le src p.scale hp xs
      have hlen := length_le_flat src xs hp
      have hwl : xs.length.bits.length+1 ≤ (wire [xs.length]).length := by simp [wire,CellMacro.Generator.records]; omega
      let n := (wire [xs.length] ++ xs.flatMap src).length
      have hB : xs.length.bits.length+1 ≤ (n+1)^2 := by
        have hl : xs.length.bits.length+1 ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
        nlinarith only [hl, Nat.zero_le n, Nat.zero_le (n^2)]
      have hN : xs.length+1 ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
      have hT : (xs.flatMap src).length ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
      have hV := Nat.mul_le_mul_left counter.scale (Nat.pow_le_pow_left hN 2)
      have hW := Nat.mul_le_mul_left (4*p.scale+1) (Nat.pow_le_pow_left hT 2)
      have hn : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
      change _ ≤ (8+counter.scale+(4*p.scale+1))*(n+1)^2
      simp only [List.length_singleton, max_self] at hu
      rw [Nat.add_mul,Nat.add_mul]
      omega
    · simpa only [s,tail,List.append_assoc] using Runs.seq word (Runs.seq tokens body)

/-- A typed prefix reader can operate under any fixed number of CQF quote layers. -/
abbrev TypedReader {α : Type} (raw : α → List ℕ) (dst : α → List Bool) (clean : Finset (Fin 3)) :=
  (emit : Emit) → Reader (fun a => wire (raw a)) (fun a => (dst a).flatMap emit) clean

/-- Relabel a typed input with pointwise-equal physical field sequences and output bits. -/
def typedOn {α β : Type} {raw : α → List ℕ} {dst : α → List Bool} {K : Finset (Fin 3)}
    (p : TypedReader raw dst K) (f : β → α) {src' : β → List ℕ} {dst' : β → List Bool}
    (hs : ∀ b, raw (f b) = src' b) (hd : ∀ b, dst (f b) = dst' b) : TypedReader src' dst' K :=
  fun emit => ((p emit).on f).castCode (fun b => congrArg wire (hs b)) (fun b => congrArg (List.flatMap emit) (hd b))

/-- Pairing two actual typed readers implements precisely the upstream first-component framing. -/
def typedPair {α β : Type} {raw : α → List ℕ} {dst : α → List Bool}
    {raw' : β → List ℕ} {dst' : β → List Bool} {K L : Finset (Fin 3)}
    (p : TypedReader raw dst K) (q : TypedReader raw' dst' L) :
    TypedReader (fun x : α × β => raw x.1 ++ raw' x.2) (prodCode dst dst') (K ∪ L) := by
  intro emit
  let pp := (p (underQuote emit)).on (Prod.fst : α × β → α)
  let qq := (q emit).on (Prod.snd : α × β → β)
  let endQuote : Reader (fun _ : α × β => []) (fun _ => emit false) K := (Reader.literal _).reserve (Finset.empty_subset K)
  have hK : K ∪ K = K := Finset.union_self K
  let b := (pp.followed endQuote).followed qq
  exact (hK ▸ b).castCode (fun x => by simp)
    (fun x => by simp [prodCode,pairBits,flatMap_quote,List.append_assoc])

/-- A length-prefixed packet list becomes a CQF tagged list with a quoted frame for every
child payload and its own final false marker. -/
def typedList {α : Type} {raw : α → List ℕ} {dst : α → List Bool} {K : Finset (Fin 3)}
    (k : Fin 3) (counter : CountRoutine k) (p : TypedReader raw dst K)
    (hk : k ∉ K) (hp : ∀ a, 0 < (wire (raw a)).length) :
    TypedReader (fieldList raw) (listCode dst) (insert k K) := by
  intro emit
  let add (b : Bool) : Reader (fun _ : α => []) (fun _ => emit b) K :=
    (Reader.literal _).reserve (Finset.empty_subset K)
  have hK : K ∪ K ∪ K = K := by simp
  let child := (add true).followed (p (underQuote emit)) |>.followed (add false)
  let core := readMany k counter (hK ▸ child) hk (fun a => by simpa using hp a)
  let done_ : Reader (fun _ : List α => []) (fun _ => emit false) (insert k K) :=
    (Reader.literal _).reserve (Finset.empty_subset _)
  let total := core.followed done_
  have hKK : insert k K ∪ insert k K = insert k K := Finset.union_self _
  apply (hKK ▸ total).castCode
  · intro xs
    have hw («as» : List α) : wire («as».flatMap raw) = «as».flatMap (fun a => wire (raw a)) := by
      induction «as» with | nil => rfl | cons a «as» ih => simp [ih]
    simp [fieldList,hw]
  · intro xs
    induction xs with
    | nil => simp [listCode]
    | cons a xs ih => simp [listCode,pairBits,flatMap_quote,List.append_assoc] at ih ⊢; exact ih

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitWord

/-! # Physical emitters for compact generator words

These procedures operate on actual finite Boolean stacks. The outer packet
transport and the specialized generator use the zero-tag framing of
`StackLanguage.codeWord`. It differs from the internal tuple framing used by
`BitStackProgram.Procedure`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord pairWord)

/-- A deterministic finite program printing an actual bit string. -/
abbrev Word {α : Type} (ea : α → List Bool) (f : α → List Bool) := Procedure ea id f

/-- Print a sparse statement with the native generator's fixed address depth. -/
abbrev Statement {α : Type} (ea : α → List Bool) (s : α → Stmt) :=
  Word ea (fun x => CellMacro.Generator.serialized 8 (s x))

/-- Print the padded address representation for every compile-time depth. -/
abbrev Address {α : Type} (ea : α → List Bool) (a : α → NatExpr) :=
  ∀ d, Word ea (fun x => CellMacro.Generator.exprBits d (a x))

/-- A Boolean expression can be printed at any supplied temporary stack depth. -/
abbrev Boolean {α : Type} (ea : α → List Bool) (a : α → Term) :=
  Statement (prodCode ea Nat.bits) (fun x => (a x.1).emit x.2)

variable {α : Type} {ea : α → List Bool} {a b : α → List Bool}

/-- Print two dynamically produced strings in order. -/
noncomputable def wordAppend (p : Word ea a) (q : Word ea b) : Word ea (fun x => a x ++ b x) :=
  Procedure.append.comp (p.pair q)

/-- Prepend a fixed command tag to the computed payload. -/
noncomputable def wordPrepend (tag : List Bool) (p : Word ea a) : Word ea (fun x => tag ++ a x) :=
  ((Procedure.prepend id tag).comp p).result (fun _ => rfl)

/-- A constant bit-string field. -/
noncomputable def constWord (w : List Bool) : Word ea (fun _ => w) := Procedure.constant _ _ w

private def frameLoop : Program (Fin 3) := .loop 0
  (.seq (.push 2 false) (.push 2 false)) (.seq (.push 2 false) (.push 2 true))

private theorem frameLoop_runs (s : Store (Fin 3)) :
    Runs frameLoop s (Function.update (Function.update s 0 []) 2 ((pairWord (s 0)).reverse ++ s 2))
      (3*(s 0).length+1) := by
  generalize hs : s 0 = xs at *
  induction xs generalizing s with
  | nil =>
    have h : Function.update (Function.update s 0 []) 2 ((pairWord []).reverse ++ s 2) = s := by
      simp only [RationalHitting.StackLanguage.pairWord_nil,List.reverse_nil,List.nil_append]
      rw [← hs,Function.update_eq_self,Function.update_eq_self]
    rw [h]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    let u := Function.update s 0 xs
    let v := Function.update u 2 (x::false::u 2)
    have hv : v 0 = xs := by simp [v,u]
    have hb : Runs (.seq (.push 2 false) (.push 2 x)) u v 2 := by
      simpa only [Function.update_self,Function.update_idem] using
        Runs.seq (Runs.push u 2 false) (Runs.push (Function.update u 2 (false::u 2)) 2 x)
    have hh : Runs frameLoop s (Function.update (Function.update v 0 []) 2 ((pairWord xs).reverse ++ v 2))
        (3*xs.length+1+2+1) := by
      cases x
      · exact Runs.loop_false (a:=2) (b:=3*xs.length+1) hs hb (ih v hv)
      · exact Runs.loop_true (a:=2) (b:=3*xs.length+1) hs hb (ih v hv)
    convert hh using 1
    · funext k
      fin_cases k <;> simp [v,u,Function.update, List.append_assoc]

/-- A finite linear-time procedure for the exact native generator field framing. -/
noncomputable def codeWordP : Word id codeWord where
  K := Fin 3
  finiteK := inferInstance
  decideK := inferInstance
  input := 0
  output := 1
  program := .seq frameLoop (.seq (.push 2 true) (reverseMove 2 1))
  bound := Polynomial.C 7*Polynomial.X+Polynomial.C 5
  runs x := by
    let s := singletonStore (0 : Fin 3) x
    let u := Function.update (Function.update s 0 []) 2 ((pairWord x).reverse)
    let v := Function.update u 2 (true :: u 2)
    have h₀ : Runs frameLoop s u (3*x.length+1) := by
      simpa [s,u,singletonStore] using frameLoop_runs s
    have h := Runs.seq h₀ (Runs.seq (Runs.push u 2 true) (reverseMove_runs 2 1 (by decide) v))
    have hout : Function.update (Function.update v 2 []) 1 ((v 2).reverse ++ v 1) =
        singletonStore 1 (codeWord x) := by
      funext k
      fin_cases k <;> simp [s,u,v,singletonStore,Function.update,RationalHitting.StackLanguage.codeWord_pair]
    have hlen : (pairWord x).length = 2*x.length := by
      have hl := RationalHitting.StackLanguage.codeWord_length x
      rw [RationalHitting.StackLanguage.codeWord_pair,List.length_append] at hl
      simp only [List.length_singleton] at hl
      omega
    have ht : 2*(v 2).length+1+1+(3*x.length+1) = 7*x.length+5 := by
      simp only [v,u,Function.update_self,List.length_cons,List.length_reverse,hlen]
      omega
    rw [hout,ht] at h
    exact ⟨7*x.length+5,by simp,h⟩

/-- Frame one dynamically printed payload. -/
noncomputable def framed (p : Word ea a) : Word ea (fun x => codeWord (a x)) := codeWordP.comp p

/-- Record of one dynamic generator instruction. -/
noncomputable def singleRecord (p : Word ea a) :
    Word ea (fun x => CellMacro.Generator.records [a x]) :=
  (wordPrepend [true] (framed p)).congrFun (by intro x; simp [CellMacro.Generator.records])

/-- Framing commutes with concatenation of sparse instruction lists. -/
theorem records_append (xs ys : List (List Bool)) :
    CellMacro.Generator.records (xs ++ ys) = CellMacro.Generator.records xs ++ CellMacro.Generator.records ys := by
  induction xs with
  | nil => rfl
  | cons a «as» ih => simp [CellMacro.Generator.records, ih, List.append_assoc]

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellCQFMeterPair

/-! # Charging a quoted pair at its actual component words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f : A → B} {g : A → C}

/-- Pairing subroutine results only changes the constant in their summed charge. -/
theorem meter_pair (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (p.pair q).meter a ≤ 2*10^9*(p.meter a + q.meter a) := by
  have h := cost_pair p q a
  simp only [meter,prodCode,pairBits_length]
  omega

/-- The code of a pair fits within twice the two source charges. -/
theorem pair_words_le (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (prodCode eb ec (f a,g a)).length+1 ≤ 2*(p.meter a+q.meter a) := by
  simp only [prodCode,pairBits_length,meter]
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter_pair
  pair_words_le)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellCQFPrimitiveCosts

/-! # Certified clock degrees of scalar and list primitives for the cell printer

These exponents are upper bounds obtained from the installed stack programs. The coefficient
is the sum of the coefficients of the corresponding certified polynomial clock. Input lengths
are those of the actual words supplied to each primitive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α : Type}

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

/-- Actual clean-run time for `binaryAdd` at degree 8 of its input encoding length. -/
theorem cost_binaryAdd (x : ℕ × ℕ) :
    binaryAdd.cost x ≤ binaryAdd.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^8 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binarySub` at degree 8 of its input encoding length. -/
theorem cost_binarySub (x : ℕ × ℕ) :
    binarySub.cost x ≤ binarySub.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^8 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryMul` at degree 9 of its input encoding length. -/
theorem cost_binaryMul (x : ℕ × ℕ) :
    binaryMul.cost x ≤ binaryMul.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryEq` at degree 16 of its input encoding length. -/
theorem cost_binaryEq (x : ℕ × ℕ) :
    binaryEq.cost x ≤ binaryEq.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^16 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryLe` at degree 4 of its input encoding length. -/
theorem cost_binaryLe (x : ℕ × ℕ) :
    binaryLe.cost x ≤ binaryLe.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^4 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryLt` at degree 4 of its input encoding length. -/
theorem cost_binaryLt (x : ℕ × ℕ) :
    binaryLt.cost x ≤ binaryLt.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^4 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `unaryToBits` at degree 2 of its input encoding length. -/
theorem cost_unaryToBits (x : ℕ) :
    unaryToBits.cost x ≤ unaryToBits.bound.eval 1*((unaryCode x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `clippedUnary` at degree 9 of its input encoding length. -/
theorem cost_clippedUnary (x : ℕ × ℕ) :
    clippedUnary.cost x ≤ clippedUnary.bound.eval 1*((prodCode unaryCode Nat.bits x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listHead` at degree 1 of its input encoding length. -/
theorem cost_listHead (ea : α → List Bool) (d : α) (x : List α) :
    (listHead ea d).cost x ≤ (listHead ea d).bound.eval 1*((listCode ea x).length+1)^1 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listTail` at degree 1 of its input encoding length. -/
theorem cost_listTail (ea : α → List Bool) (x : List α) :
    (listTail ea).cost x ≤ (listTail ea).bound.eval 1*((listCode ea x).length+1)^1 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listGet` at degree 9 of its input encoding length. -/
theorem cost_listGet (ea : α → List Bool) (d : α) (x : ℕ × List α) :
    (listGet ea d).cost x ≤ (listGet ea d).bound.eval 1*((prodCode Nat.bits (listCode ea) x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listDrop` at degree 9 of its input encoding length. -/
theorem cost_listDrop (ea : α → List Bool) (x : ℕ × List α) :
    (listDrop ea).cost x ≤ (listDrop ea).bound.eval 1*((prodCode Nat.bits (listCode ea) x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listLength` at degree 4 of its input encoding length. -/
theorem cost_listLength (ea : α → List Bool) (d : α) (x : List α) :
    (listLength ea d).cost x ≤ (listLength ea d).bound.eval 1*((listCode ea x).length+1)^4 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listReverse` at degree 2 of its input encoding length. -/
theorem cost_listReverse (ea : α → List Bool) (d : α) (x : List α) :
    (listReverse ea d).cost x ≤ (listReverse ea d).bound.eval 1*((listCode ea x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listRevAppend` at degree 2 of its input encoding length. -/
theorem cost_listRevAppend (ea : α → List Bool) (d : α) (x : List α × List α) :
    (listRevAppend ea d).cost x ≤ (listRevAppend ea d).bound.eval 1*((prodCode (listCode ea) (listCode ea) x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listUnaryLength` at degree 2 of its input encoding length. -/
theorem cost_listUnaryLength (ea : α → List Bool) (d : α) (x : List α) :
    (ExactQuantumFactoring.NativeAIG.Emission.listUnaryLength ea d).cost x ≤ (ExactQuantumFactoring.NativeAIG.Emission.listUnaryLength ea d).bound.eval 1*((listCode ea x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_binaryAdd
  cost_binarySub
  cost_binaryMul
  cost_binaryEq
  cost_binaryLe
  cost_binaryLt
  cost_unaryToBits
  cost_clippedUnary
  cost_listHead
  cost_listTail
  cost_listGet
  cost_listDrop
  cost_listLength
  cost_listReverse
  cost_listRevAppend
  cost_listUnaryLength)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end
