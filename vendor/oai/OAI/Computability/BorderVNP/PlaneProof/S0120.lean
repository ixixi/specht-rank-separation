module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.BorderVNP.PlaneProof.S0110
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0055
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0112
public import OAI.Computability.BorderVNP.PlaneProof.S0100

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedRead

/-! # Exact prior site reads after a public combining step

Every bit of an old incident cable belongs to one ordered band. An unselected
band uses the retained cable. A selected band uses the hook at the old site's
end, with the source chosen at a self-loop as in the cut tensor. The original
external port words are read at their old sites. These reassembled words are
the complete inputs to the inherited field and tagged tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev out := output e p bin perm positive first q
private noncomputable abbrev cut := (partition p.layout bin perm m).selected
private noncomputable abbrev bands := layout p.layout bin perm m

/-- An incident cable of the old site; loops carry a single local argument. -/
abbrev Incident {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (v : N.Site) :=
  {z : N.Edge // N.src z = v ∨ N.dst z = v}

/-- The live successor cable carrying one band at the old site. On a cut
self-loop the old table selects its source hook. -/
noncomputable def oldBandWire (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    Incident (out e p bin perm positive first q).layout (.inl v) :=
  if h : (z.val,b) ∈ cut (m := m) p bin perm then
    if hs : p.layout.src z.val = v then
      ⟨.inl (.inl ⟨(z.val,b),h⟩),Or.inl (congrArg Sum.inl hs)⟩
    else
      ⟨.inl (.inr ⟨(z.val,b),h⟩),Or.inl (congrArg Sum.inl (z.property.resolve_left hs))⟩
  else ⟨.inr (.inl ⟨(z.val,b),h⟩),z.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩

/-- All three physical cable kinds have exactly the width of the old band. -/
theorem oldBandWire_width (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    (out e p bin perm positive first q).layout.width (oldBandWire e p bin perm positive first q v z b).val =
      (bands (m := m) p bin perm).width (z.val,b) := by
  unfold oldBandWire
  split
  · split <;> rfl
  · rfl

/-- Physical bit word of one band as read by the old site in the true cut table. -/
noncomputable def oldBandWord (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)
    (k : Fin ((bands (m := m) p bin perm).width (z.val,b))) : Bool :=
  if h : (z.val,b) ∈ cut (m := m) p bin perm then
    if _hs : p.layout.src z.val = v then y (.inl (.inl ⟨(z.val,b),h⟩)) k
    else y (.inl (.inr ⟨(z.val,b),h⟩)) k
  else y (.inr (.inl ⟨(z.val,b),h⟩)) k

set_option backward.isDefEq.respectTransparency false in
/-- A public incident-cable read at the ordered band ordinal gives its correct bit. -/
theorem oldBandWord_read (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)
    (k : Fin ((bands (m := m) p bin perm).width (z.val,b))) :
    oldBandWord e p bin perm positive first q y v z b k =
      y (oldBandWire e p bin perm positive first q v z b).val
        (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k) := by
  let G := (out e p bin perm positive first q).layout
  let c := oldBandWire e p bin perm positive first q v z b
  have same {edge : G.Edge} (he : c.val = edge) (l : Fin (G.width edge)) (hl : l.val = k.val) :
      y edge l = y c.val (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k) := by
    subst edge
    exact congrArg (y c.val) (Fin.ext hl)
  unfold oldBandWord
  split
  · rename_i h
    split
    · rename_i hs
      exact same (edge := .inl (.inl ⟨(z.val,b),h⟩)) (by simp only [c,oldBandWire,dite_eq_left h,dite_eq_left hs]) k rfl
    · rename_i hs
      exact same (edge := .inl (.inr ⟨(z.val,b),h⟩)) (by simp only [c,oldBandWire,dite_eq_left h,dite_eq_right hs]) k rfl
  · rename_i h
    exact same (edge := .inr (.inl ⟨(z.val,b),h⟩)) (by simp only [c,oldBandWire,dite_eq_right h]) k rfl

/-- Reassembled word of an old incident cable, at the original local bit indices. -/
noncomputable def oldWireWords (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (k : Fin (p.layout.width z.val)) : Bool :=
  let b := (p.layout.bandIndex (label p.layout bin perm m) z.val).symm k
  oldBandWord e p bin perm positive first q y v z b.1 b.2

/-- Original local exterior port words, with their unchanged physical lane order. -/
def oldPortWords (x : Ports bits) (v : p.layout.Site) (z : {u : P // p.layout.attach u = v}) :
    Fin (bits z.val) → Bool := x z.val

/-- Staging the band at its old ordinal recovers the whole word expected by the
prior table. This includes all retained pieces, selected hooks and zero-width rows. -/
theorem oldWireWords_at (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)
    (k : Fin ((bands (m := m) p bin perm).width (z.val,b))) :
    oldWireWords e p bin perm positive first q y v z ((p.layout.bandOrder (label p.layout bin perm m) z.val b) k).val =
      oldBandWord e p bin perm positive first q y v z b k := by
  let g := fun t : Σ i, Fin ((bands (m := m) p bin perm).width (z.val,i)) =>
    oldBandWord e p bin perm positive first q y v z t.1 t.2
  exact congrArg g ((p.layout.bandIndex (label p.layout bin perm m) z.val).symm_apply_apply ⟨b,k⟩)

private noncomputable abbrev inserted :=
  (partition p.layout bin perm m).parallel (seedNetwork e (blocks p.layout bin perm m)
    (p := pieces (m := m) p bin perm) (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q)

set_option backward.isDefEq.respectTransparency false in
/-- At an inherited site, the old local row is reconstructed identically for any
type of table entries and any tables installed inside the selected cut. -/
theorem sewn_table_read {R : Type*} (table : p.layout.Tables R)
    (inner : (inserted e p bin perm positive q).Tables R) (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let B := bands (m := m) p bin perm
    let S := cut (m := m) p bin perm
    (out e p bin perm positive first q).layout.read ((B.cut S).sewTables (inserted e p bin perm positive q)
      (B.cutTables S (p.layout.bandTables (label p.layout bin perm m) table)) inner) y x (.inl v) =
        table v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) := by
  apply congrArg (fun f => table v f (oldPortWords p x v))
  funext z k
  dsimp only [oldWireWords, oldBandWord, Network.bandTables, Network.cutTables, Network.sewTables, Network.read, cut, bands]
  have hsrc (b : Band D) : (layout p.layout bin perm m).src (z.val,b) = p.layout.src z.val := rfl
  simp only [dite_apply,hsrc]
  congr!

/-- Exact factor at any inherited physical site of the field-valued sewn output. -/
theorem old_table_read (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    (out e p bin perm positive first q).layout.read (out e p bin perm positive first q).table y x (.inl v) =
      p.table v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) :=
  sewn_table_read e p bin perm positive first q p.table _ y x v

open Diagonal.CellEntries

/-- The genuine tagged round uses the old table, preserving the complete gadget and
parameter record at each inherited site on every assignment of the successor wires. -/
theorem old_tagged_read {Param Gadget : Type*} (tags : p.layout.Tables (Entry Param Gadget))
    (position : e.Entry → Gadget) (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let src : Pack D P bits (Entry Param Gadget) := ⟨p.layout,tags⟩
    let next := roundTags src bin perm e position positive first q
    next.layout.read next.table y x (.inl v) =
      tags v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) :=
  sewn_table_read e p bin perm positive first q tags _ y x v

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactWriteStep

/-! # Safe native emission of a single packed bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM

/-- Storing the next completed word extends the exact output prefix by one. -/
theorem image_succ (words original : ℕ → ℕ) (dst k : ℕ) :
    Function.update (image words original dst k) (dst+k) (words k) = image words original dst (k+1) := by
  funext a
  by_cases h : a = dst+k
  · subst a
    simp [image]
  · rw [Function.update_of_ne h]
    unfold image
    split_ifs <;> first | rfl | omega

private theorem low_succ (x p : ℕ) : x % 2^(p+1) =
    if x.testBit p then x % 2^p + 2^p else x % 2^p := by
  rw [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2^p % 2 = 1
  · simp [h]
  · have h0 : x / 2^p % 2 = 0 := by omega
    simp [h0]

private def put (d : Reg) : Code := .ifEq d 0 .nop (.binary .add 9 9 10)
private def next : Code := .seq (.binary .add 8 8 1) (.ifEq 8 2 flush (.binary .add 10 10 10))

/-- Append a bit read from the declared register. The register bank and memory agree with
the next bit position of the true target word; a full word is stored and the place resets. -/
theorem emit_run {w src n dst i j : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (d : Reg) (words original : ℕ → ℕ)
    (hw : 0 < w) (wordFit : words (j/w) < 2^w) (room : dst + (j+1)/w < 2^w)
    (h : Ready w src n dst i (.ofWords s m)) (before : At w dst words original j (.ofWords s m))
    (digit : (s d).val = ((words (j/w)).testBit (j%w)).toNat) :
    BoundedRun pub macros (emit d) s m (emit d).slots (fun z =>
      Ready w src n dst i z ∧ At w dst words original (j+1) z ∧ z.reg 11 = (s 11).val) := by
  let z := NatState.ofWords s m
  let env := readings pub
  let p := j%w
  let q := j/w
  let x := words q
  let u : NatState := ⟨Function.update z.reg 9 (x % 2^(p+1)), z.mem⟩
  have hbit : z.reg d = (x.testBit p).toNat := digit
  have hwidth : w < 2^w := h.width.symm.trans_lt (s 2).isLt
  have hp : p < w := Nat.mod_lt j hw
  have hlo : x % 2^p + 2^p < 2^w := by
    have hm := Nat.mod_lt x (Nat.two_pow_pos p)
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show p+1 ≤ w by omega)
    rw [pow_succ] at he
    omega
  have v : z.reg 9 = x % 2^p := before.value
  have pl : z.reg 10 = 2^p := before.place
  have hz : z.reg 0 = 0 := h.zero
  have prep : (put d).fixedSafe w env z ∧ (put d).fixedEval env z = u := by
    cases hb : x.testBit p with
    | false =>
      have low : x % 2^(p+1) = x % 2^p := by rw [low_succ, hb]; rfl
      simp [put, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat,
        hbit, hb, hz, u, low, ← v, Function.update_eq_self]
    | true =>
      have low : x % 2^(p+1) = x % 2^p + 2^p := by rw [low_succ, hb]; rfl
      simp [put, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat,
        hbit, hb, hz, u, low, v, pl, addressOp, addressOpFits, hlo]
  have ur (k : Reg) (hk : k ≠ 9) : u.reg k = z.reg k := Function.update_of_ne hk ..
  have up : u.reg 8 = p := (ur 8 (by decide)).trans before.used
  have uq : u.reg 7 = dst+q := (ur 7 (by decide)).trans before.address
  have u1 : u.reg 1 = 1 := (ur 1 (by decide)).trans h.one
  have u0 : u.reg 0 = 0 := (ur 0 (by decide)).trans h.zero
  have uw : u.reg 2 = w := (ur 2 (by decide)).trans h.width
  have upow : u.reg 10 = 2^p := (ur 10 (by decide)).trans pl
  have uv : u.reg 9 = x % 2^(p+1) := by simp [u]
  have um : u.mem = image words original dst q := before.memory
  have hinc : p+1 < 2^w := by omega
  let y := next.fixedEval env u
  have finish : next.fixedSafe w env u ∧ At w dst words original (j+1) y := by
    by_cases last : p+1 = w
    · have mr : (j+1)%w = 0 := by rw [← Nat.mod_add_mod j w 1, show j%w+1 = w from last, Nat.mod_self]
      have qr : (j+1)/w = q+1 := Nat.succ_div_of_mod_eq_zero mr
      have full : words q % 2^w = words q := Nat.mod_eq_of_lt wordFit
      have addrFit : dst+q+1 < 2^w := by rw [qr] at room; omega
      constructor
      · simp (config := {decide := true}) [next, flush, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOp, addressOpFits, up, u1, uw, uq, last, addrFit, hwidth]
      · constructor <;> simp (config := {decide := true}) [y, next, flush, Code.block, Code.fixedEval,
          Code.evalNat, addressOp, up, u1, u0, uw, uq, uv, um, mr, qr, last, full, Nat.add_assoc, x, image_succ, Nat.mod_one]
    · have hp' : p+1 < w := by omega
      have mr : (j+1)%w = p+1 := by
        rw [← Nat.mod_add_mod j w 1, Nat.mod_eq_of_lt hp']
      have qr : (j+1)/w = q := Nat.succ_div_of_mod_ne_zero (by rw [mr]; omega)
      have grow : 2^p+2^p < 2^w := by
        have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) hp'
        rw [pow_succ] at hh
        omega
      constructor
      · simp (config := {decide := true}) [next, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOp, addressOpFits, up, u1, uw, upow, last, hinc, grow]
      · constructor <;> simp (config := {decide := true}) [y, next, Code.fixedEval, Code.evalNat,
          addressOp, up, u1, uw, uq, uv, um, mr, qr, upow, last, pow_succ, Nat.mul_two, x]
  have safe : (emit d).fixedSafe w env z := by
    change (put d).fixedSafe w env z ∧ next.fixedSafe w env ((put d).fixedEval env z)
    exact ⟨prep.1,prep.2 ▸ finish.1⟩
  apply (Code.runFixed (emit d) pub macros s m safe).mono le_rfl
  rintro _ rfl
  have protect (k : Reg) (hk : k.val < 7) :
      ((emit d).fixedEval env z).reg k = z.reg k :=
    (emit d).fixedEval_protected env z (lo := 7) (by rfl) k hk
  refine ⟨⟨(protect 0 (by decide)).trans h.zero, (protect 1 (by decide)).trans h.one,
    (protect 2 (by decide)).trans h.width, (protect 3 (by decide)).trans h.source,
    (protect 4 (by decide)).trans h.length, (protect 5 (by decide)).trans h.destination,
    (protect 6 (by decide)).trans h.index⟩,?_,?_⟩
  · change At w dst words original (j+1) (next.fixedEval env ((put d).fixedEval env z))
    rw [prep.2]
    exact finish.2
  · change (next.fixedEval env ((put d).fixedEval env z)).reg 11 = (s 11).val
    rw [prep.2]
    have keep : u.reg 11 = (s 11).val := ur 11 (by decide)
    by_cases last : p+1=w <;>
      simp (config := {decide := true}) [next, flush, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, up, u1, uw, last, keep]

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMTotals

/-! # Writing every global parameter and gadget total

The common broadcast stores teams in increasing order and the coordinates of each team
contiguously. This deterministic outer loop runs the strided scan once per coordinate.
Its output is an ordinary word array at distinct addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Select the current column and zero the accumulator and team counter. -/
def startColumn : Code := .block [.binary .add 48 59 56, .constant 51 0, .constant 52 0]

/-- Write the completed global sum at its own coordinate. -/
def finishColumn : Code := .block [.binary .add 54 58 56, .store 54 52, .binary .add 56 56 63]

/-- Scan one complete team column, store it and advance the coordinate index. -/
def columnBody : Code := .seq startColumn (.seq sumColumn finishColumn)

/-- Collect all parameter exponents and gadget multiplicities. -/
def aggregate : Code := .whileLt 56 49 columnBody

/-- Addresses and dimensions for a common broadcast and its totals. -/
structure TotalsFrame where
  /-- Number of parameter and gadget coordinates combined. -/
  dim : ℕ
  /-- Number of teams. -/
  teams : ℕ
  /-- Word address of the first decoded subtotal. -/
  claims : ℕ
  /-- Word address of the first global total. -/
  totals : ℕ

/-- The invariant registers for the aggregation loop. -/
def TotalsFrame.loaded (f : TotalsFrame) (s : Bank w) : Prop :=
  s 49 = word w f.dim ∧ s 50 = word w f.teams ∧ s 58 = word w f.totals ∧
    s 59 = word w f.claims ∧ s 63 = 1

/-- Addresses, counters, and post-loop pointer values fit in one machine word. -/
def TotalsFrame.fits (f : TotalsFrame) (w : ℕ) : Prop :=
  f.claims+f.dim*f.teams+f.dim < 2^w ∧ f.totals+f.dim < 2^w ∧ f.teams < 2^w

/-- The decoded broadcast in shared word memory. -/
def TotalsFrame.contains (f : TotalsFrame) (a : ℕ → ℕ → Word w) (m : Memory w) : Prop :=
  ∀ i < f.teams, ∀ j < f.dim, m (f.claims+j+f.dim*i) = a i j

private theorem startColumn_effect (f : TotalsFrame) (s : Bank w) (m : Memory w)
    (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) :
    let e := effect false s m startColumn
    f.loaded e.bank ∧ e.bank 56 = word w j ∧ e.bank 48 = word w (f.claims+j) ∧
    e.bank 51 = 0 ∧ e.bank 52 = 0 ∧ e.mem = m ∧ TraceOK e.trace [] 3 := by
  obtain ⟨h49,h50,h58,h59,h63⟩ := h
  simp [startColumn, Code.block, effect, BinaryOp.eval, TotalsFrame.loaded, Function.update,
    TraceOK, tick, h49,h50,h58,h59,h63,hj]

private theorem finishColumn_effect (f : TotalsFrame) (s : Bank w) (m : Memory w)
    (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) (haddr : f.totals+j < 2^w) :
    let e := effect false s m finishColumn
    f.loaded e.bank ∧ e.bank 56 = word w (j+1) ∧
    e.mem = Function.update m (f.totals+j) (s 52) ∧ TraceOK e.trace [] 3 := by
  obtain ⟨h49,h50,h58,h59,h63⟩ := h
  have hx : (word w f.totals+word w j).val = f.totals+j := by
    rw [← word_add,word_val _ _ haddr]
  simp [finishColumn, Code.block, effect, BinaryOp.eval, TotalsFrame.loaded, Function.update,
    TraceOK, tick,h49,h50,h58,h59,h63,hj,hx]

private theorem columnBody_runs (f : TotalsFrame) (hfit : f.fits w)
    (s : Bank w) (m : Memory w) (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) (hd : j < f.dim) :
    ∃ es t, Runs pub macros columnBody s m es t
      (Function.update m (f.totals+j) (stridedSum m f.dim (f.claims+j) f.teams)) ∧
      TraceOK es [] (5*f.teams+7) ∧ f.loaded t ∧ t 56 = word w (j+1) := by
  obtain ⟨hf₁,hf₂,hf₃⟩ := hfit
  let e := effect false s m startColumn
  obtain ⟨hl,hj',hptr,hctr,hacc,hm,hTrace⟩ := startColumn_effect f s m h hj
  have hs := effect_runs pub macros false s m startColumn (by decide)
  change Runs pub macros startColumn s m e.trace e.bank e.mem at hs
  change e.mem = m at hm
  rw [hm] at hs
  obtain ⟨fs,t,run,ft,_,_,h52,frame⟩ :=
    sumColumn_runs (pub := pub) (macros := macros) f.teams 0 (f.claims+j) f.dim e.bank m
      (by omega) (by simpa using hf₃) hptr hl.1 (by simpa using hl.2.1)
      (by simpa using hctr) hl.2.2.2.2
  have stable : f.loaded t :=
    ⟨(frame 49 (by decide) (by decide) (by decide) (by decide)).trans hl.1,
    (frame 50 (by decide) (by decide) (by decide) (by decide)).trans hl.2.1,
    (frame 58 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.1,
    (frame 59 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.2.1,
    (frame 63 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.2.2⟩
  have hjt := (frame 56 (by decide) (by decide) (by decide) (by decide)).trans hj'
  let z := effect false t m finishColumn
  obtain ⟨hz,hzj,hzm,hzt⟩ := finishColumn_effect f t m stable hjt (by omega)
  have hr := effect_runs pub macros false t m finishColumn (by decide)
  change Runs pub macros finishColumn t m z.trace z.bank z.mem at hr
  change z.mem = _ at hzm
  rw [hzm, h52,hacc,zero_add] at hr
  refine ⟨_,_,.seq hs (.seq run hr), ?_, hz, hzj⟩
  rw [show 5*f.teams+7 = 3+((5*f.teams+1)+3) by omega]
  exact hTrace.append (ft.append hzt)

/-- Memory obtained by writing the indicated slice of the sum array. -/
def writeTotals (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w) (j : ℕ) : ℕ → Memory w
  | 0 => m
  | len+1 => writeTotals f a (Function.update m (f.totals+j) (a j)) (j+1) len

/-- The complete aggregation has one actual returning run with a fixed linear tick bound
in the number of broadcast subtotals. It materializes their word sums coordinatewise. -/
theorem aggregate_runs (f : TotalsFrame) (hfit : f.fits w)
    (hsep : f.claims+f.dim*f.teams ≤ f.totals)
    (data : ℕ → ℕ → Word w) (j len : ℕ) (hjl : j+len = f.dim)
    (s : Bank w) (m : Memory w) (h : f.loaded s) (hj : s 56 = word w j)
    (ha : f.contains data m) :
    ∃ es t, Runs pub macros aggregate s m es t
      (writeTotals f (fun c => ∑ i : Fin f.teams, data i.val c) m j len) ∧
      TraceOK es [] ((5*f.teams+8)*len+1) ∧ f.loaded t ∧ t 56 = word w f.dim := by
  induction len generalizing j s m with
  | zero =>
    have hjd : j = f.dim := by omega
    refine ⟨_,_,.whileDone (by rw [hj,h.1,hjd]; simp), ?_, h, hjd ▸ hj⟩
    simp [TraceOK, tick]
  | succ len ih =>
    have hd : j < f.dim := by omega
    have hg : s 56 < s 49 := by
      change (s 56).val < (s 49).val
      rw [hj,h.1,word_val _ _ (by have := hfit.2.1; omega),
        word_val _ _ (by have := hfit.2.1; omega)]
      exact hd
    obtain ⟨es,t,hr,ht,hl,htj⟩ := columnBody_runs (pub := pub) (macros := macros) f hfit s m h hj hd
    have he : stridedSum m f.dim (f.claims+j) f.teams = ∑ i : Fin f.teams, data i.val j := by
      rw [stridedSum_eq]
      exact Finset.sum_congr rfl fun i _ => ha i i.isLt j hd
    rw [he] at hr
    let m' := Function.update m (f.totals+j) (∑ i : Fin f.teams, data i.val j)
    have ha' : f.contains data m' := by
      intro i hi c hc
      have hlt : f.claims+c+f.dim*i < f.totals+j := by
        have hh := Nat.mul_le_mul_left f.dim (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at hh
        omega
      exact (Function.update_of_ne hlt.ne ..).trans (ha i hi c hc)
    obtain ⟨fs,u,loop,ft,hu,uj⟩ := ih (j+1) (by omega) t m' hl htj ha'
    refine ⟨_,_, .whileStep hg hr loop, ?_, hu, uj⟩
    rw [show (5*f.teams+8)*(len+1)+1 =
      (5*f.teams+7+((5*f.teams+8)*len+1))+1 by ring]
    exact (ht.append ft).cons_tick

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMRecords

/-!
# Sparse subtotal records emitted for a private cell

One native record is needed per weighted unary occurrence and per fixed gadget position.
The private cell's own checker accounts for every scalar occurrence, including zero entries,
before reporting the counts of the fixed positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open Diagonal.CellEntries DiagonalTallyScatter

variable {h u : ℕ}

/-- Emit each unary occurrence's two public words, including a zero increment for
a false use bit. Ordinary tests and private scalar reads emit no unary record. -/
def unaryRecord : Leaf (Fin h) (Fin u) → Option (ℕ × ℕ)
  | .power i j b => some (i.val, if b then 2^j else 0)
  | _ => none

/-- A private cell reports the total number of selections of each fixed gadget entry. -/
def gadgetRecords (h : ℕ) (counts : Fin u → ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun g => (h+g.val, counts g)

/-- Actual sparse stream for a cell with a private assignment and checked counts. -/
noncomputable def cellRecords (ls : List (Leaf (Fin h) (Fin u))) : List (ℕ × ℕ) :=
  ls.filterMap unaryRecord ++ gadgetRecords h (scalarCounts ls)

private theorem increment_append (base a : ℕ) (xs ys : List (ℕ × ℕ)) :
    incrementAt base a (xs++ys) = incrementAt base a xs + incrementAt base a ys := by
  induction xs with
  | nil => simp [incrementAt]
  | cons x xs ih => simp [incrementAt,ih,Nat.add_assoc]

private theorem increment_gadget (base a offset : ℕ) (c : Fin u → ℕ) :
    incrementAt base a (gadgetRecords offset c) =
      ∑ g, if base+(offset+g.val) = a then c g else 0 := by
  induction u generalizing offset with
  | zero => simp [gadgetRecords,incrementAt]
  | succ u ih =>
    rw [Fin.sum_univ_succ]
    unfold gadgetRecords
    rw [List.ofFn_succ,incrementAt]
    have htail :
        (List.ofFn (fun g : Fin u => (offset+(g.succ).val,c g.succ))) =
          gadgetRecords (offset+1) (fun g => c g.succ) := by
      simp [gadgetRecords,Fin.val_succ,Nat.add_comm,Nat.add_left_comm]
    rw [htail,ih]
    simp [Fin.val_succ,Nat.add_comm,Nat.add_left_comm]

private theorem increment_unary (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (i : Fin h) :
    incrementAt base (base+i.val) (ls.filterMap unaryRecord) = powerCounts ls i := by
  classical
  induction ls with
  | nil => simp [incrementAt,powerCounts]
  | cons l ls ih =>
    cases l with
    | check b | scalar b =>
      simpa [unaryRecord,powerCounts,List.filterMap_cons,Leaf.powerEvent] using ih
    | power p j b =>
      cases b <;> by_cases he : p = i <;>
        simp_all [unaryRecord,powerCounts,List.filterMap_cons,Leaf.powerEvent,
          Finsupp.single_apply,incrementAt,Fin.ext_iff]

private theorem increment_unary_outside (ls : List (Leaf (Fin h) (Fin u))) (base a : ℕ) (ha : h ≤ a) :
    incrementAt base (base+a) (ls.filterMap unaryRecord) = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | check b | scalar b => simpa [List.filterMap_cons,unaryRecord] using ih
    | power p j b =>
      have he : p.val ≠ a := by omega
      simp [unaryRecord,incrementAt,he,ih]

/-- The external sparse update accumulates precisely the private assignment's
selected binary powers for this parameter. -/
theorem cellRecords_parameter (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (p : Fin h) :
    incrementAt base (base+p.val) (cellRecords ls) = powerCounts ls p := by
  classical
  rw [cellRecords,increment_append,increment_unary,increment_gadget]
  have hz (g : Fin u) : h+g.val ≠ p.val := by omega
  simp [hz]

/-- The external update adds the private checker's count for a particular table
position, regardless of the scalar stored in that position. -/
theorem cellRecords_gadget (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (g : Fin u) :
    incrementAt base (base+(h+g.val)) (cellRecords ls) = scalarCounts ls g := by
  classical
  rw [cellRecords,increment_append,increment_unary_outside ls base _ (by omega),zero_add,
    increment_gadget]
  simp [← Fin.ext_iff]

/-- Reading a cell's summaries requires one external update per weighted occurrence
and one per fixed gadget position. -/
theorem cellRecords_length (ls : List (Leaf (Fin h) (Fin u))) :
    (cellRecords ls).length = (ls.filterMap unaryRecord).length+u := by
  simp [cellRecords,gadgetRecords]

/-- Several cells with the same owner contribute additively even when their
record coordinates coincide. -/
theorem increment_flatMap {α : Type*} (base a : ℕ) (xs : List α) (records : α → List (ℕ × ℕ)) :
    incrementAt base a (xs.flatMap records) =
      (xs.map fun x => incrementAt base a (records x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [increment_append,ih]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenHookStaging

/-!
# Staging a cut hook separately at its two physical ends

Each incident cell ties its staging slice to the word of the physical hook.
The old end uses original-cable ordinals; the inserted end uses the common
crossing ordinals. The two records can therefore be evaluated in different
cell banks, with the hook itself carrying their shared cable word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

/-- Tie the appropriate staging slice to the actual cable word at one end of a physical hook. -/
def CutDescriptor.hookRow (d : CutDescriptor) (oldEnd : Bool) (copies : ℕ) (stage wire : Port) : Record :=
  .equal copies d.span (if oldEnd then d.oldPort stage else d.terminalPort stage) wire

/-- Semantic equality tested by a repeated slice-to-wire record in one cell bank. -/
def CutDescriptor.hookEq (d : CutDescriptor) (oldEnd : Bool) (copies : ℕ) (stage wire : Port)
    (bank : ℕ → Bool) : Prop :=
  ∀ copy < copies, ∀ i < d.span,
    bank ((if oldEnd then d.oldPort stage else d.terminalPort stage).atBit copy i) =
      bank (wire.atBit copy i)

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (positive : N.Edge → Bool) (a : A) (d : Fin D)
variable (e : {e : N.Edge // bin e = some (perm d a)})

/-- At the retained site, the sparse local equality record ties exactly the original cable
positions to their corresponding lanes of the hook word. -/
theorem oldHookEq_iff (copies : ℕ) (stage wire : Port) (bank : ℕ → Bool) :
    (descriptor N bin perm m binName e (some (d,true))).hookEq true copies stage wire bank ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (stage.atBit copy (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.val) =
          bank (wire.atBit copy k.val) := by
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) stage copy k)).symm.trans
      (h copy hc k.val (k.isLt.trans_eq hw))
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) stage copy k)).trans (h copy hc k)

/-- At the inserted site, the local equality record uses the exact bundle ordinals of the
same hook. The orientation flag changes which terminal's staging area is supplied. -/
theorem terminalHookEq_iff (copies : ℕ) (stage wire : Port) (bank : ℕ → Bool) :
    (descriptor N bin perm m binName e (some (d,true))).hookEq false copies stage wire bank ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (stage.atBit copy ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val) =
          bank (wire.atBit copy k.val) := by
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    exact (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e stage copy k)).symm.trans
      (h copy hc k.val (k.isLt.trans_eq hw))
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e stage copy k)).trans (h copy hc k)

/-- Across all the interval records of one original cable, there is exactly one possible
staged old word for any given collection of physical band words. Empty bands need no bits. -/
theorem unique_oldStage (old : N.Edge)
    (read : ∀ b : Band D, Fin ((layout N bin perm m).width (old,b)) → Bool) :
    ∃! stage : Fin (N.width old) → Bool, ∀ b (k : Fin ((layout N bin perm m).width (old,b))),
      stage (N.bandOrder (label N bin perm m) old b k).val = read b k := by
  let E := N.bandIndex (label N bin perm m) old
  let get := fun q : Σ b : Band D, Fin ((layout N bin perm m).width (old,b)) => read q.1 q.2
  refine ⟨fun k => get (E.symm k),?_,?_⟩
  · intro b k
    exact congrArg get (E.symm_apply_apply ⟨b,k⟩)
  · intro stage hs
    funext k
    obtain ⟨⟨b,i⟩,rfl⟩ := E.surjective k
    exact (hs b i).trans (congrArg get (E.symm_apply_apply ⟨b,i⟩)).symm

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISABroadcastRead

/-!
# Reading a named physical input bit

The endpoint and flat index are actual register values. The address kernel
computes a processor and in-processor offset and the final load fetches the
word at that address. The input and all other low registers are unchanged
by this fragment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Every physical read is the actual word in the selected processor input.
The destination is the only low register that changes. -/
theorem readPhysical_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (partner position dst : Reg) (hj : position.val < 30)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (realTeam : (s partner).val < f.teams) (other : (s partner).val ≠ f.team)
    (inBlock : (s position).val < f.capacity) :
    ∃ es t, Runs pub macros (readPhysical partner position dst) s m es t m ∧
      traceCost es ≤ (readPhysical partner position dst).slots ∧
      ∀ k : Reg, k.val < 30 → t k = if k = dst then m (f.addr (s partner).val (s position).val) else s k := by
  let a : Bank w := Function.update s 30 (s partner)
  let b : Bank w := Function.update a 31 (a position)
  have hpos : a position = s position := Function.update_of_ne (by
    intro he
    rw [he] at hj
    contradiction) ..
  have bx : (b 30).val = (s partner).val := by simp [b,a,Function.update]
  have bj : (b 31).val = (s position).val := by simp [b,hpos]
  obtain ⟨hteam,hcount,_,hlit,hlink,_,_⟩ := image
  have input := f.addr_lt_input fit realTeam other inBlock
  have hs : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    apply physicalAddress_safe
    · change (pub 0).val+4 < _
      have := fit.frame; have := fit.out; omega
    · rw [hcount]; exact zero_lt_two.trans fit.three
    · rw [hlink]; exact fit.width
    · change (b 30).val ≠ _
      rwa [bx,hteam]
    · rw [hcount,hlink,hlit]
      change f.stride < 2^w
      exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ fit.procs).trans fit.input) (pub 0).isLt
    · rw [hteam,hcount,hlit,hlink]
      change f.addr (b 30).val (b 31).val < 2^w
      rw [bx,bj]
      exact input.trans_le (fit.input.trans (pub 0).isLt.le)
  obtain ⟨es,t,run,cost,addr,bank,_⟩ := physicalAddress_run pub macros m b hs
  change (t 48).val = physicalBitAddress _ _ _ _ _ _ at addr
  rw [hteam,hcount,hlit,hlink,bx,bj] at addr
  change (t 48).val = f.addr (s partner).val (s position).val at addr
  have x : Runs pub macros (.copy 30 partner) s m [tick w] a m := Runs.localStep m rfl rfl
  have y : Runs pub macros (.copy 31 position) a m [tick w] b m := Runs.localStep m rfl rfl
  let z := Function.update t dst (m (t 48).val)
  refine ⟨_,z,x.seq (y.seq (run.seq (Runs.load pub macros dst 48 t m))),?_,?_⟩
  · change 1 + (1 + traceCost (es ++ [_])) ≤ 1 + (1 + (physicalAddress.slots+1))
    rw [show traceCost (es++[_]) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro k hk
    have h30 : k ≠ 30 := by intro he; rw [he] at hk; contradiction
    have h31 : k ≠ 31 := by intro he; rw [he] at hk; contradiction
    by_cases hd : k = dst
    · simp [z,hd,addr]
    · rw [ite_eq_right hd, show z k = t k from Function.update_of_ne hd .., bank k hk]
      simp [b,a,h30,h31]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAPaddingScan

/-! # Native zero checks on the unused suffix of a physical block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Inspect one physical word, reject a nonzero value, and advance the position. -/
def zeroScanBody : Code := .block [
  .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0,
  .binary .add 10 10 1]

/-- Inspect the interval from register 10 up to the bound in register 7. -/
def zeroScan : Code := .whileLt 10 7 zeroScanBody

/-- Literal memory address of one physical position of the specified partner. -/
def zeroScanAddr (pub : Arg → ℕ) (mem : ℕ → ℕ) (partner pos : ℕ) : ℕ :=
  physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
    (frameField pub mem 3) (frameField pub mem 4) partner pos

/-- Bounds needed for unsigned address computation throughout the scanned interval. -/
structure ZeroScanRoom (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (partner start limit : ℕ) : Prop where
  /-- Address of the last frame word used by physical addressing. -/
  frame : pub 0 + 4 < 2 ^ w
  /-- Positive number of teams. -/
  teamsPos : 0 < frameField pub mem 1
  /-- Positive width of the exterior field. -/
  linkPos : 0 < frameField pub mem 4
  /-- The scanned partner is distinct from the scanning team. -/
  distinct : partner ≠ frameField pub mem 0
  /-- The complete processor input stride fits. -/
  stride : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2 ^ w
  /-- Each addressed input word lies within the word address space. -/
  address (j : ℕ) : start ≤ j → j < limit → zeroScanAddr pub mem partner j < 2 ^ w

private def protectedRegs {w : ℕ} (s t : Bank w) : Prop :=
  ∀ i : Reg, i.val < 30 → i ≠ 10 → i ≠ 12 → t i = s i

/-- The scan returns at the limit and preserves every low register except the
cursor and the register receiving the loaded bit. -/
def ZeroScanResult {w : ℕ} (s t : Bank w) : Prop :=
  (t 10).val = (s 7).val ∧ ∀ i : Reg, i.val < 30 → i ≠ 10 → i ≠ 12 → t i = s i

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem afterFirst {a b : Code} {s m fs t mt} (first : Runs pub macros a s m fs t mt)
    (hd : a.deterministic = true) {es u mu} (all : Runs pub macros (.seq a b) s m es u mu) :
    ∃ gs, Runs pub macros b t mt gs u mu := by
  cases all with
  | atom h _ _ => cases h
  | seq left right =>
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic hd left
    exact ⟨_,right⟩

private theorem requireEq_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  cases r with
  | atom h _ _ => cases h
  | ifEq h =>
    by_contra hn
    simp only [hn, ite_false] at h
    cases h with | atom h _ _ => cases h

private theorem zeroStep (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (start limit : ℕ) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1)
    (lo : start ≤ (s 10).val) (hi : (s 10).val < limit) (fit : limit < 2 ^ w)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val start limit) :
    let addr := zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val
    ∃ t, (t 10).val = (s 10).val + 1 ∧ protectedRegs s t ∧
      ((m addr).val = 0 → ∃ es, Runs pub macros zeroScanBody s m es t m ∧
        traceCost es ≤ zeroScanBody.slots) ∧
      ∀ es u mu, Runs pub macros zeroScanBody s m es u mu →
        u = t ∧ mu = m ∧ (m addr).val = 0 := by
  dsimp only
  let a := Function.update s (30 : Reg) (s 11)
  let b := Function.update a (31 : Reg) (a 10)
  have ca : Runs pub macros (.copy 30 11) s m [tick w] a m := .localStep m rfl rfl
  have cb : Runs pub macros (.copy 31 10) a m [tick w] b m := .localStep m rfl rfl
  have left : (b 30).val = (s 11).val := by simp (config := { decide := true }) [a,b]
  have right : (b 31).val = (s 10).val := by simp (config := { decide := true }) [a,b]
  have safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    refine physicalAddress_safe _ _ _ room.frame room.teamsPos room.linkPos ?_ room.stride ?_
    · simpa only [readings, left] using room.distinct
    · simpa only [readings, left, right, zeroScanAddr] using room.address _ lo hi
  obtain ⟨es,u,ru,cu,au,pu,_⟩ := physicalAddress_run pub macros m b safe
  rw [left,right] at au
  change (u 48).val = zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val at au
  have low (i : Reg) (h : i.val < 30) : u i = s i := by
    rw [pu _ h]
    have h₃₀ : i ≠ 30 := by rintro rfl; exact (by decide : ¬ (30 : Reg).val < 30) h
    have h₃₁ : i ≠ 31 := by rintro rfl; exact (by decide : ¬ (31 : Reg).val < 30) h
    simp [b,a,h₃₀,h₃₁]
  let l := Function.update u (12 : Reg) (m (u 48).val)
  have rl := Runs.load pub macros 12 48 u m
  have lowL (i : Reg) (h : i.val < 30) (h' : i ≠ 12) : l i = s i := by
    simpa only [l, Function.update_of_ne h'] using low i h
  have l₀ := lowL 0 (by decide) (by decide)
  have l₁ := lowL 1 (by decide) (by decide)
  have l₁₀ := lowL 10 (by decide) (by decide)
  let inc : Code := .binary .add 10 10 1
  have safeInc : inc.safeReadOnly w (readings pub) (readings m) (readings l) := by
    change (l 10).val + (l 1).val < 2 ^ w
    rw [l₁₀,l₁,h₁]
    omega
  obtain ⟨ts,t,rt,ct,ht⟩ := inc.runReadOnly pub macros m l safeInc
  have check : l 12 = l 0 ↔ (m (zeroScanAddr (readings pub) (readings m)
      (s 11).val (s 10).val)).val = 0 := by
    rw [l₀, ← Fin.val_inj, h₀, show l 12 = m (u 48).val by simp [l], au]
  have toc : (t 10).val = (s 10).val + 1 := by
    simpa [inc, Code.evalNat, readings, addressOp, l₁₀, l₁, h₁] using congrFun ht 10
  have kept : protectedRegs s t := by
    intro i hi h₁₀ h₁₂
    apply Fin.ext
    simpa only [inc, Code.evalNat, Function.update_of_ne h₁₀, readings, lowL i hi h₁₂]
      using congrFun ht i
  have execute (zero : (m (zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val)).val = 0) :
      ∃ gs, Runs pub macros zeroScanBody s m gs t m ∧ traceCost gs ≤ zeroScanBody.slots := by
    have nop : Runs pub macros .nop l m [tick w] l m := .localStep m rfl rfl
    have cmp : Runs pub macros (requireEq 12 0) l m [tick w,tick w] l m :=
      .ifEq (by simpa only [check.mpr zero, ite_true] using nop)
    refine ⟨_, ca.seq (cb.seq (ru.seq (rl.seq (cmp.seq rt)))), ?_⟩
    simp only [zeroScanBody, Code.block, Code.slots, requireEq] at *
    simp only [traceCost, VPVNP.RAMBuckets.cost_append, VPVNP.RAMBuckets.cost, tick,
      TeamTranscript.Action.extra] at *
    change traceCost es ≤ physicalAddress.slots at cu
    change traceCost ts ≤ 1 at ct
    change 1 + (1 + (traceCost es + (1 + (2 + traceCost ts)))) ≤ 1 + (1 + (physicalAddress.slots + (1 + ((1+1+1)+1))))
    omega
  refine ⟨t,toc,kept,execute,?_⟩
  intro fs z mz r
  obtain ⟨_,r₁⟩ := afterFirst ca rfl r
  obtain ⟨_,r₂⟩ := afterFirst cb rfl r₁
  obtain ⟨_,r₃⟩ := afterFirst ru (by decide) r₂
  obtain ⟨_,r₄⟩ := afterFirst rl rfl r₃
  have he : l 12 = l 0 := by
    cases r₄ with
    | atom ha _ _ => cases ha
    | seq first _ => exact requireEq_return first
  obtain ⟨gs,rg,_⟩ := execute (check.mp he)
  exact ⟨(r.unique_of_deterministic (by decide) rg).2.1,
    (r.unique_of_deterministic (by decide) rg).2.2, check.mp he⟩

private def zeroRange {w : ℕ} (pub : Arg → Word w) (m : Memory w) (s : Bank w) : Prop :=
  ∀ j, (s 10).val ≤ j → j < (s 7).val →
    (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0

private theorem scanPaths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1)
    (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val) :
    (zeroRange pub m s → ∃ es t, Runs pub macros zeroScan s m es t m ∧
      traceCost es ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 ∧ ZeroScanResult s t) ∧
    ∀ es t mt, Runs pub macros zeroScan s m es t mt →
      mt = m ∧ ZeroScanResult s t ∧ zeroRange pub m s := by
  by_cases guard : (s 10).val < (s 7).val
  · obtain ⟨u,cursor,keep,forward,backward⟩ :=
      zeroStep pub macros m s (s 10).val (s 7).val h₀ h₁ le_rfl guard (s 7).isLt room
    have boundReg := keep 7 (by decide) (by decide) (by decide)
    have partner := keep 11 (by decide) (by decide) (by decide)
    have nextBound : (u 10).val ≤ (u 7).val := by rw [cursor,boundReg]; exact guard
    have nextRoom : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
      rw [partner,boundReg]
      exact {room with address := fun j hj hk => room.address j (by omega) hk}
    have z := congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))
    have o := congrArg Fin.val (keep 1 (by decide) (by decide) (by decide))
    obtain ⟨nextYes,nextSound⟩ := scanPaths pub macros m u (z.trans h₀) (o.trans h₁) nextBound nextRoom
    have post (t : Bank w) (res : ZeroScanResult u t) : ZeroScanResult s t :=
      ⟨res.1.trans (congrArg Fin.val boundReg),
        fun i hi h₁₀ h₁₂ => (res.2 i hi h₁₀ h₁₂).trans (keep i hi h₁₀ h₁₂)⟩
    constructor
    · intro allZero
      obtain ⟨es,re,ce⟩ := forward (allZero _ le_rfl guard)
      have tailZero : zeroRange pub m u := by
        intro j hj hk
        rw [partner]
        rw [boundReg] at hk
        exact allZero j (by omega) hk
      obtain ⟨fs,t,rf,cf,ht⟩ := nextYes tailZero
      refine ⟨_,t,Runs.whileStep guard re rf,?_,post t ht⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      rw [boundReg,cursor] at cf
      have len : (s 7).val - (s 10).val = ((s 7).val - ((s 10).val + 1)) + 1 := by omega
      rw [len, Nat.add_mul, one_mul]
      omega
    · intro es t mt r
      cases r with
      | atom h _ _ => cases h
      | whileDone hg => exact (hg guard).elim
      | whileStep _ first tail =>
        obtain ⟨rfl,rfl,zero⟩ := backward _ _ _ first
        obtain ⟨mem,res,rem⟩ := nextSound _ _ _ tail
        refine ⟨mem,post _ res,?_⟩
        intro j hj hk
        rcases eq_or_lt_of_le hj with h | h
        · simpa only [← h] using zero
        · have hz := rem j (by omega) (boundReg.symm ▸ hk)
          simpa only [partner] using hz
  · have same : (s 10).val = (s 7).val := by omega
    have ret : Runs pub macros zeroScan s m [tick w] s m := Runs.whileDone guard
    have cost : traceCost [tick w] ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 := by
      rw [same,Nat.sub_self,zero_mul,zero_add]
      exact le_rfl
    have result : ZeroScanResult s s := ⟨same,fun _ _ _ _ => rfl⟩
    constructor
    · exact fun _ => ⟨_,s,ret,cost,result⟩
    · intro es t mt r
      obtain ⟨_,rfl,rfl⟩ := ret.unique_of_deterministic (by decide) r
      exact ⟨rfl,result,fun j hj hk => by omega⟩
termination_by (s 7).val - (s 10).val
decreasing_by rw [boundReg,cursor]; omega

/-- If every position in the unused interval is zero, the scan returns after
one guard tick and at most one body plus a guard tick per physical position. -/
theorem zeroScan_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1) (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val)
    (zero : ∀ j, (s 10).val ≤ j → j < (s 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0) :
    ∃ es t, Runs pub macros zeroScan s m es t m ∧
      traceCost es ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 ∧ ZeroScanResult s t :=
  (scanPaths pub macros m s h₀ h₁ bounds room).1 zero

/-- Every normal return of the actual signed assembly certifies zero at all
positions in the scanned interval and returns with the original memory. -/
theorem zeroScan_sound (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1) (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val)
    {es t mt} (run : Runs pub macros zeroScan s m es t mt) :
    mt = m ∧ ZeroScanResult s t ∧ ∀ j, (s 10).val ≤ j → j < (s 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0 :=
  (scanPaths pub macros m s h₀ h₁ bounds room).2 es t mt run

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableBounds

/-! # Address and width bounds of the physical scheduling arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

variable {l : TableLayout} {w : ℕ}

/-- Row-major addresses below a pair of in-range team indices fit in the square table. -/
theorem pairKey_bound {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    u*l.teams+v < l.teams^2 := by
  calc
    u*l.teams+v < (u+1)*l.teams := by rw [Nat.add_mul]; omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hu

/-- A row-major triple address lies below the cubic table length. -/
theorem tripleKey_bound {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams) :
    (u*l.teams+v)*l.teams+j < l.teams^3 := by
  calc
    _ < (u*l.teams+v+1)*l.teams := by rw [Nat.add_mul (u*l.teams+v) 1 l.teams, one_mul]; omega
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (pairKey_bound hu hv)

/-- Unordered pair addresses occupy the declared square table. -/
theorem TableLayout.pairKey_lt {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    l.pairKey u v < l.teams^2 := pairKey_bound ((min_le_left ..).trans_lt hu) (max_lt hu hv)

/-- Every interval member represents an actual word address. -/
theorem TableLayout.Allocated.address {a : TableArray} {i : ℕ} (al : l.Allocated w) (hi : l.contains a i) :
    i < 2^w := hi.2.trans_le (al.fits a)

/-- The record count itself fits, since each actual record occupies seven words. -/
theorem TableLayout.Allocated.countFits (al : l.Allocated w) : l.count < 2^w := by
  have h : l.records+7*l.count ≤ 2^w := al.fits .records
  have : 0 < 2^w := by positivity
  omega

/-- The one-word squared loop bound covers the team count. -/
theorem TableLayout.Allocated.teamsFit (al : l.Allocated w) : l.teams < 2^w :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt al.square

/-- Every proper prefix of the oriented leg table is bounded by its terminal total. -/
theorem TableLayout.legPrefix_mono (l : TableLayout) (row : ℕ → TableRow) (u v : ℕ)
    {j k : ℕ} (h : j ≤ k) : l.legPrefix row u v j ≤ l.legPrefix row u v k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => Nat.zero_le _

/-- Cumulative pair width is monotone as more transmission records are scanned. -/
theorem TableLayout.pairWidth_mono (l : TableLayout) (row : ℕ → TableRow) (key : ℕ)
    {i j : ℕ} (h : i ≤ j) : l.pairWidth row i key ≤ l.pairWidth row j key :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => Nat.zero_le _

/-- A nonlocal record's whole interval fits in the unordered-pair table entry
at the end of the scheduling pass. -/
theorem TableLayout.ordinal_add_width_le (l : TableLayout) (row : ℕ → TableRow) {i : ℕ}
    (hi : i < l.count) (hn : (row i).first ≠ (row i).second) :
    l.ordinal row i + (row i).width ≤
      l.pairWidth row l.count (l.pairKey (row i).first (row i).second) := by
  have h := l.pairWidth_mono row (l.pairKey (row i).first (row i).second) (i := i+1) hi
  simpa [TableLayout.ordinal, TableLayout.pairWidth, Finset.sum_range_succ, hn] using h

/-- Distinct nonlocal intervals on the same unordered pair occupy disjoint ordinal ranges. -/
theorem TableLayout.ordinal_order (l : TableLayout) (row : ℕ → TableRow) {i j : ℕ}
    (hij : i < j) (hi : (row i).first ≠ (row i).second) (hj : (row j).first ≠ (row j).second)
    (he : l.pairKey (row i).first (row i).second = l.pairKey (row j).first (row j).second) :
    l.ordinal row i + (row i).width ≤ l.ordinal row j := by
  have h := l.pairWidth_mono row (l.pairKey (row i).first (row i).second) (i := i+1) hij
  simpa [TableLayout.ordinal, TableLayout.pairWidth, Finset.sum_range_succ, hi, hj, ← he] using h

private theorem stride_le (period start width : ℕ) : Routing.strideCount period start width ≤ width := by
  unfold Routing.strideCount
  split
  · omega
  · have h := Nat.div_le_self (width-1-start) period
    omega

private theorem length_le (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) :
    l.partnerLength row u v j ≤ l.pairWidth row l.count (l.pairKey u j) := by
  unfold TableLayout.partnerLength
  split
  · rw [Routing.scheduledLength_formula]
    split
    · exact stride_le ..
    · omega
  · omega

private theorem key_injective {u : ℕ} (hu : u < l.teams) {j k : ℕ} (hj : j < l.teams)
    (hk : k < l.teams) (h : l.pairKey u j = l.pairKey u k) : j = k := by
  have hq := congrArg (· / l.teams) h
  have hr := congrArg (· % l.teams) h
  have pos : 0 < l.teams := by omega
  change (min u j*l.teams+max u j)/l.teams = (min u k*l.teams+max u k)/l.teams at hq
  change (min u j*l.teams+max u j)%l.teams = (min u k*l.teams+max u k)%l.teams at hr
  rw [Nat.mul_comm (min u j), Nat.mul_comm (min u k)] at hq
  simp only [Nat.mul_add_div pos, Nat.div_eq_of_lt (max_lt hu hj),
    Nat.div_eq_of_lt (max_lt hu hk), Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (max_lt hu hj),
    Nat.mod_eq_of_lt (max_lt hu hk)] at hr
  omega

/-- An oriented leg never carries more bits than the sum of all transmission widths.
For a fixed endpoint, a record can contribute to at most one partner's length. -/
theorem TableLayout.legPrefix_le_sum (l : TableLayout) (row : ℕ → TableRow) {u : ℕ}
    (hu : u < l.teams) (v : ℕ) :
    l.legPrefix row u v l.teams ≤ ∑ j ∈ range l.count, (row j).width := by
  apply (Finset.sum_le_sum fun j (_ : j ∈ range l.teams) => length_le l row u v j).trans
  simp only [TableLayout.pairWidth]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : ∃ j ∈ range l.teams, (row i).first ≠ (row i).second ∧
      l.pairKey (row i).first (row i).second = l.pairKey u j
  · obtain ⟨j,hj,hq⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [hq]
    · intro k hk hkj
      split
      next h => exact (hkj (key_injective hu (Finset.mem_range.mp hk) (Finset.mem_range.mp hj) (h.2.symm.trans hq.2))).elim
      next => rfl
  · have hz : ∀ j ∈ range l.teams, ¬ ((row i).first ≠ (row i).second ∧
        l.pairKey (row i).first (row i).second = l.pairKey u j) := fun j hj hcond => h ⟨j,hj,hcond⟩
    rw [Finset.sum_eq_zero fun j hj => ite_eq_right (hz j hj)]
    exact Nat.zero_le _

end RoutingISA

end BorderVNP
end Computability
end OAI

end
