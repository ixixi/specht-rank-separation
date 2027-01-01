module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0192
public import Mathlib.Data.List.SplitLengths
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0193
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0184
public import OAI.Computability.BorderVNP.PlaneProof.S0177

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionHeaderFields

/-! # The mode bit, auxiliary bits and subtotal fields in a common transmission header

Evaluation carries fixed-width little-endian subtotal claims in row-major order.
The unit branch uses the all-zero header of the same physical length. The copied
words, including a possible zero padding suffix, supply the actual native tally
reader at the address immediately following the mode and auxiliary bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {R d b w : ℕ}

/-- Evaluation-mode spelling for a candidate list of subtotal fields. -/
def spelling (aux : List Bool) (fields : List (List Bool)) : List Bool :=
  true :: (aux ++ fields.flatten)

/-- Canonical evaluation header carrying each team's actual subtotal words. -/
def evaluation (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) : List Bool :=
  spelling aux (DiagonalTallyRAM.broadcast b claims)

/-- The all-zero unit-mode header occupies the same reserved range. -/
def unit (length : ℕ) : List Bool := List.replicate length false

/-- Append exactly the unused zero bits of a fixed-width transmission header. -/
def padded (header : List Bool) (extra : ℕ) := header ++ List.replicate extra false

/-- The canonical claim bank has exactly one field per team and coordinate. -/
theorem field_count (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).length = R*d := by simp [DiagonalTallyRAM.broadcast]

/-- Every canonical subtotal word has the public field width, including zero-width words. -/
theorem field_width (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    ∀ xs ∈ DiagonalTallyRAM.broadcast b claims, xs.length = b := by
  intro xs h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact length_wordBits _

/-- Number of literal subtotal bits broadcast in row-major order. -/
theorem flat_length (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).flatten.length = R*d*b := by
  rw [List.length_flatten, List.map_eq_replicate_iff.mpr (field_width claims b),
    List.sum_replicate_nat, field_count]

/-- One mode bit, the auxiliary bit string, and the full common subtotal bank. -/
theorem evaluation_length (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) :
    (evaluation aux b claims).length = 1+aux.length+R*d*b := by
  simp only [evaluation,spelling,List.length_cons,List.length_append,flat_length]; omega

/-- Equal physical lengths of the canonical unit and zero-padded evaluation spellings. -/
theorem unit_length (aux : List Bool) (b extra : ℕ) (claims : Fin R → Fin d → ℕ) :
    (unit (1+aux.length+R*d*b+extra)).length = (padded (evaluation aux b claims) extra).length := by
  simp [unit,padded,evaluation_length]

/-- Every bit occupies one shared-memory word, with its literal Boolean value. -/
def FlatAt (m : Memory w) (base : ℕ) (xs : List Bool) : Prop :=
  ∀ i : Fin xs.length, m (base+i.val) = word w xs[i].toNat

/-- Read the initial segment of a copied physical bit bank. -/
theorem FlatAt.left {m : Memory w} {base : ℕ} {xs ys : List Bool} (h : FlatAt m base (xs++ys)) :
    FlatAt m base xs := by
  intro i
  have hi : i.val < (xs++ys).length := by simp; omega
  have k := h ⟨i.val,hi⟩
  change m (base+i.val) = word w (xs++ys)[i.val].toNat at k
  rwa [List.getElem_append_left i.isLt] at k

/-- Read the suffix at the physical address following the initial segment. -/
theorem FlatAt.right {m : Memory w} {base : ℕ} {xs ys : List Bool} (h : FlatAt m base (xs++ys)) :
    FlatAt m (base+xs.length) ys := by
  intro i
  have hi : xs.length+i.val < (xs++ys).length := by simp
  have k := h ⟨xs.length+i.val,hi⟩
  change m (base+(xs.length+i.val)) = word w (xs++ys)[xs.length+i.val].toNat at k
  change m ((base+xs.length)+i.val) = word w ys[i.val].toNat
  simpa only [List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val),
    Nat.add_sub_cancel_left,Nat.add_assoc] using k

private theorem bitsFromFlat {m : Memory w} (hw : 0 < w) (base : ℕ) (xs : List Bool)
    (read : FlatAt m base xs) : DiagonalTallyBits.BitsAt m base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons x xs ih =>
    have h := read ⟨0,by simp⟩
    change m (base+0) = word w x.toNat at h
    have fit : x.toNat < 2^w := by have one := Nat.one_lt_two_pow hw.ne'; cases x <;> simp_all
    refine ⟨by rw [Nat.add_zero] at h; rw [h,word_val w _ fit],?_⟩
    exact ih (base+1) (FlatAt.right (xs := [x]) (ys := xs) read)

/-- Turn actual contiguous Boolean words into the nested native reader's per-field input.
At positive machine width both bit values have their ordinary natural readings. -/
theorem fieldsFromFlat {m : Memory w} (hw : 0 < w) (base : ℕ) (xs : List (List Bool))
    (read : FlatAt m base xs.flatten) : DiagonalTallyBits.WordsAt m base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons x xs ih =>
    change FlatAt m base (x++xs.flatten) at read
    exact ⟨bitsFromFlat hw base x read.left, ih (base+x.length) read.right⟩

/-- The first subtotal field begins immediately after the copied mode bit and auxiliary string. -/
theorem fieldsAt {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (xs : List (List Bool)) (read : FlatAt m copyBase (spelling aux xs)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) xs := by
  have tail : FlatAt m (copyBase+1) (aux++xs.flatten) :=
    FlatAt.right (xs := [true]) (ys := aux++xs.flatten) read
  exact fieldsFromFlat hw _ xs tail.right

/-- The same absolute field addresses are read from a header whose reservation ends in zeros. -/
theorem fieldsAt_padded {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (xs : List (List Bool)) (extra : ℕ) (read : FlatAt m copyBase (padded (spelling aux xs) extra)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) xs := fieldsAt hw copyBase aux xs read.left

/-- Specialization to the exact field values used to construct an evaluation run. -/
theorem evaluation_fieldsAt {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (b : ℕ) (claims : Fin R → Fin d → ℕ) (read : FlatAt m copyBase (evaluation aux b claims)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) (DiagonalTallyRAM.broadcast b claims) :=
  fieldsAt hw copyBase aux _ read

/-- The native reader interprets a flat claim bank in consecutive fields of the public width. -/
def splitFields (width count : ℕ) (bits : List Bool) : List (List Bool) :=
  (List.replicate count width).splitLengths bits

/-- Splitting at the public field boundaries consumes all bits of a correctly sized bank. -/
theorem splitFields_flatten (width count : ℕ) (bits : List Bool) (h : bits.length = count*width) :
    (splitFields width count bits).flatten = bits :=
  List.flatten_splitLengths _ _ (by rw [List.sum_replicate_nat,h])

/-- Every interpreted field has the public width, also when that width is zero. -/
theorem splitFields_width (width count : ℕ) (bits : List Bool) (h : bits.length = count*width) :
    ∀ s ∈ splitFields width count bits, s.length = width := by
  have eq := List.map_splitLengths_length bits (List.replicate count width) (by rw [List.sum_replicate_nat,h])
  intro s hs
  have mem := List.mem_map_of_mem (f := List.length) hs
  change s.length ∈ ((List.replicate count width).splitLengths bits).map List.length at mem
  rw [eq] at mem
  exact (List.mem_replicate.mp mem).2

private theorem split_flatten (xs : List (List Bool)) :
    (xs.map List.length).splitLengths xs.flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Reading the canonical flat bit bank restores the exact original subtotal fields. -/
theorem splitFields_broadcast (b : ℕ) (claims : Fin R → Fin d → ℕ) :
    splitFields b (R*d) (DiagonalTallyRAM.broadcast b claims).flatten =
      DiagonalTallyRAM.broadcast b claims := by
  have lengths := List.map_eq_replicate_iff.mpr (field_width claims b)
  rw [field_count] at lengths
  rw [splitFields,← lengths,split_flatten]

/-- An arbitrary correctly sized copied claim string directly supplies the native
reader's consecutive fixed-width fields. -/
theorem splitFieldsAt {m : Memory w} (hw : 0 < w) (copyBase width count : ℕ) (aux raw : List Bool)
    (size : raw.length = count*width) (read : FlatAt m copyBase (true :: (aux++raw))) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) (splitFields width count raw) := by
  apply fieldsAt hw copyBase aux
  rwa [spelling,splitFields_flatten width count raw size]

/-- Exactly one literal flat claim string decodes to a given bounded table of counts.
Fixed-width splitting and flattening are inverse even for empty banks or zero-width fields. -/
theorem unique_claim_bits (claims : Fin R → Fin d → ℕ) (hb : b ≤ w) (fits : ∀ i j, claims i j < 2^b) :
    ∃! raw : List Bool, raw.length = R*d*b ∧
      ∀ i j, DiagonalTallyRAM.fieldWord w (splitFields b (R*d) raw) i j = word w (claims i j) := by
  let fields := DiagonalTallyRAM.broadcast b claims
  refine ⟨fields.flatten,⟨flat_length claims b,?_⟩,?_⟩
  · intro i j
    rw [show splitFields b (R*d) fields.flatten = fields from splitFields_broadcast ..]
    exact DiagonalTallyRAM.fieldWord_broadcast claims fits i j
  · rintro raw ⟨n,h⟩
    have hu := DiagonalTallyRAM.unique_broadcast claims hb fits
    have eq := hu.unique (y₁ := splitFields b (R*d) raw) (y₂ := fields)
      ⟨by simp [splitFields],splitFields_width b (R*d) raw n,h⟩
      ⟨field_count claims b,field_width claims b,DiagonalTallyRAM.fieldWord_broadcast claims fits⟩
    rw [← eq,splitFields_flatten b (R*d) raw n]

/-- Every evaluation header whose interpreted claims pass the actual native tally checks
is the canonical spelling of the checked local counts. The auxiliary bits are fixed here. -/
theorem evaluation_of_complete_runs (aux bits : List Bool) (claims : Fin R → Fin d → ℕ)
    (hb : b ≤ w) (fits : ∀ i j, claims i j < 2^b) (count : bits.length = R*d*b)
    (f : Fin R → DiagonalTallyRAM.Frame) (pub : Fin R → Arg → Word w)
    (mac : Fin R → TeamOpcode.Macros w 8) (s : Fin R → Bank w) (m : Fin R → Memory w)
    (rs : Fin R → List (ℕ × ℕ)) (hf : ∀ i, (f i).dim = d ∧ (f i).team = i.val)
    (input : ∀ i, DiagonalTallyRAM.Input (f i) (pub i) (m i) (rs i) (splitFields b (R*d) bits))
    (localCounts : ∀ i (j : Fin d), DiagonalTallyScatter.after (f i).localBase (rs i) (m i)
      ((f i).localBase+j.val) = word w (claims i j))
    (accepted : ∀ i, ∃ es t mt, Runs (pub i) (mac i) DiagonalTallyRAM.complete (s i) (m i) es t mt) :
    true :: (aux++bits) = evaluation aux b claims := by
  have eq := DiagonalTallyRAM.broadcast_of_complete_runs claims hb fits (splitFields b (R*d) bits)
    (by simp [splitFields]) (splitFields_width b (R*d) bits count) f pub mac s m rs hf input localCounts accepted
  rw [evaluation,spelling,← eq,splitFields_flatten b (R*d) bits count]

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingWireChecks

/-! # Reading the complete routing condition in the actual team memories

The fixed header is read at one block. A source reads the payload at its
oriented leg, the intermediate team reads both addressed copies, and the
remaining slots are checked at the physical padding positions. These five
families of memory conditions have exactly one shared exterior assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The source end of the directed leg reads its own initialized RAM word at the
actual frame and table address. -/
theorem TransferBank.read_source_hop (hw : 0 < w) {u v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (p : Hop L.three L.width u v) :
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) =
      ((L.exteriorEquiv ext).hop u v p).toNat := by
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  simp only [routedAddress,f0,f1,f3,f4,Wiring.transferFrame,ite_true]
  exact G.read_message_leg L u v (hop_ne_relay p) pin ext A.ibase A.hbase A.starbase A.mem
    A.physical hw p rfl (readings A.pub) A.schedule.table f5

/-- The successive native snapshots, each preserving its own processor input and
scheduling table. Every used leg may be read at a different instant. -/
structure WireSnapshots (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (w : ℕ) where
  /-- Input to the header check at each team. -/
  header : ∀ u, TransferBank G pin ext L.width w L.header u
  /-- Memory from which the source bit is read. -/
  source : ∀ u v, Hop L.three L.width u v → TransferBank G pin ext L.width w L.header u
  /-- Memory used in each comparison of two routed positions. -/
  relay : ∀ u v, Hop L.three L.width u v → TransferBank G pin ext L.width w L.header v
  /-- Memory at the beginning of a complete suffix scan. -/
  padding : ∀ u, TransferBank G pin ext L.width w L.header u

/-- Validity of all five physical predicates at their own snapshots. -/
def WireSnapshots.Passes (S : WireSnapshots G pin ext L w)
    (b : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Prop :=
  (∀ u, (G.transferFrame u L.header (S.header u).dst).Agrees (readings (S.header u).mem)) ∧
  (∀ i : Fin L.header, readings (S.header b.val.1).mem
    (physicalBitAddress b.val.1 (R+1) (G.program.length+t) link b.val.2 i) = (header i).toNat) ∧
  (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v), u = sourceTeam high u p.1 p.2.val →
    let A := S.source u v p
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) =
      (payload (min u p.1) (max u p.1) p.2.val).toNat) ∧
  (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
    let A := S.relay u v p
    RelayWordAgrees (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) ∧
  (∀ u v : Fin (R+1), u ≠ v →
    let A := S.padding u
    let f := G.transferFrame u L.header A.dst
    f.ZeroFrom (readings A.mem) (f.usedPrefix A.schedule.fit L.width v) v)

/-- Different native scratch states give the same five predicates on the one
shared exterior assignment. -/
theorem WireSnapshots.passes_iff (hw : 0 < w) (S : WireSnapshots G pin ext L w)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    S.Passes fixed header high payload ↔ Checks L.three L.width fixed header high payload (L.exteriorEquiv ext) := by
  have inj : Function.Injective Bool.toNat := by decide
  have hf : blockOf fixed.val.1 fixed.val.2 fixed.property.ne = fixed := by
    obtain ⟨⟨u,v⟩,h⟩ := fixed
    simp [blockOf,h]
  let B := S.header fixed.val.1
  have hheader (i : Fin L.header) := G.read_message_header L fixed.val.1 fixed.val.2 fixed.property.ne
    pin ext B.ibase B.hbase B.starbase B.mem B.physical hw i
  simp only [hf] at hheader
  rw [WireSnapshots.Passes, Checks, transfer_broadcasts_iff hw S.header, transfer_padding_iff hw S.padding]
  constructor
  · rintro ⟨broadcast,atFixed,atSource,relays,padding⟩
    exact ⟨broadcast,funext fun i => inj ((hheader i).symm.trans (atFixed i)),
      fun u v p hs => inj (((S.source u v p).read_source_hop hw p).symm.trans (atSource u v p hs)),
      fun u v p => ((S.relay u v p).relay_hop_iff hw p).mp (relays u v p),padding⟩
  · rintro ⟨broadcast,atFixed,atSource,relays,padding⟩
    exact ⟨broadcast,fun i => (hheader i).trans (congrArg Bool.toNat (congrFun atFixed i)),
      fun u v p hs => ((S.source u v p).read_source_hop hw p).trans (congrArg Bool.toNat (atSource u v p hs)),
      fun u v p => ((S.relay u v p).relay_hop_iff hw p).mpr (relays u v p),padding⟩

/-- A single team-bank snapshot for all the physical checks. -/
def WireSnapshots.common (A : ∀ u, TransferBank G pin ext L.width w L.header u) : WireSnapshots G pin ext L w :=
  ⟨A,fun u _ _ => A u,fun _ v _ => A v,A⟩

/-- Validity of the physical tests when each team uses one common bank snapshot. -/
abbrev PhysicalWireChecks (A : ∀ u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Prop :=
  (WireSnapshots.common A).Passes fixed header high payload

/-- At a common bank snapshot the physical RAM checks are equivalent to the
abstract message predicates. -/
theorem physicalWireChecks_iff (hw : 0 < w) (A : ∀ u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    PhysicalWireChecks A fixed header high payload ↔
      Checks L.three L.width fixed header high payload (L.exteriorEquiv ext) :=
  (WireSnapshots.common A).passes_iff hw fixed header high payload

/-- Even when the initialized banks and scratch states depend on the proposed physical
bits, exactly one exterior assignment passes all word-RAM checks for a fixed term. -/
theorem existsUnique_physicalWireChecks (hw : 0 < w)
    (A : ∀ (ext : Exterior R r link → Bool) u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    ∃! ext, PhysicalWireChecks (A ext) fixed header high payload := by
  obtain ⟨e,pass,unique⟩ := L.existsUnique_exterior fixed header high payload
  refine ⟨e,(physicalWireChecks_iff hw _ ..).mpr pass,fun ext h => ?_⟩
  exact unique ext ((physicalWireChecks_iff hw _ ..).mp h)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRoutedStart

/-! # Opening the routed selector and crossing streams of a physical symbol row

The team chooses its ordered endpoint view using the local grouping symbol,
then uses the strict row's fixed selector-prefix length to locate the start
of its crossing bits. Both pointers are computed from the installed frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.SharedRows

/-- Fetch the two pair-bank parameters and secondary selector width, select
the opposite endpoint, and form the two chronological source cursors. -/
def routedStart : Code := .block [
  readFrame 31 62 63 85, readFrame 32 62 63 86, readFrame 27 62 63 63, indirect 34 6,
  .ifEq 3 14 (.copy 33 15) (.copy 33 14),
  .binary .mul 36 3 10, .binary .add 36 36 33, .binary .mul 36 32 36,
  .binary .add 36 31 36, .binary .add 37 36 34]

private theorem headerRead (dst : Reg) (p : Arg → ℕ) (z : NatState) :
    (indirect dst 6).fixedEval p z =
      ⟨Function.update (Function.update (Function.update z.reg 63 6) 62 (z.reg 27+6))
        dst (z.mem (z.reg 27+6)),z.mem⟩ := by
  simp (config := {decide := true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

/-- A team holding one side of a strict row obtains precisely the view address
in the native shared descriptor and its crossing suffix. The low packet-loop
registers and all shared words survive this preparation. -/
theorem routedStart_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (lo hi : Fin l.groups) (ordered : lo < hi)
    (upper : Bool) (fit : l.Fits w (readings m)) (fields : l.Fields (readings m))
    (frame : readings pub 0 = l.frame) (d : readings s 10 = l.groups)
    (small : readings s 14 = lo.val) (large : readings s 15 = hi.val)
    (own : readings s 3 = (if upper then hi else lo).val)
    (endFit : l.view (if upper then hi else lo).val (if upper then lo else hi).val + l.selectors < 2^w) :
    TraceRun pub mac routedStart s m [] routedStart.slots (fun t mt =>
      let view := l.view (if upper then hi else lo).val (if upper then lo else hi).val
      readings t 36 = view ∧ readings t 37 = view+l.selectors ∧ mt = m ∧
        ∀ j : Reg, j.val < 24 → t j = s j) := by
  let ownIndex := (if upper then hi else lo).val
  let peerIndex := (if upper then lo else hi).val
  have top : ownIndex*l.groups + peerIndex < l.groups*l.groups := by
    have ho : ownIndex < l.groups := Fin.isLt _
    have hp : peerIndex < l.groups := Fin.isLt _
    exact (Nat.add_lt_add_left hp _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right l.groups ho)
  have cmp : ((if upper then hi else lo).val = lo.val) ↔ upper = false := by
    cases upper <;> simp [Fin.ext_iff.symm,ordered.ne']
  have scan (f : Word 8) (dst : Reg) (z : NatState) (hf : f.val ≤ 86) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe dst f _ z w (by rw [frame]; have := fit.headers.1; omega)
  have numeric : ownIndex*l.groups < 2^w ∧ ownIndex*l.groups+peerIndex < 2^w ∧
      l.stride*(ownIndex*l.groups+peerIndex) < 2^w ∧ l.view ownIndex peerIndex < 2^w := by
    have sq := fit.square
    change l.view ownIndex peerIndex + l.selectors < 2^w at endFit
    unfold Layout.view at endFit ⊢
    rw [pow_two] at sq
    omega
  have indirectSafe (z : NatState) (hz : z.reg 27 = l.header) :
      (indirect 34 6).fixedSafe w (readings pub) z := by
    have h6 := fit.headers.2
    simp (config := {decide := true}) [indirect,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,hz,h6]
    omega
  let st := NatState.ofWords s m
  have safe : routedStart.fixedSafe w (readings pub) st := by
    cases upper <;>
      simp (config := {decide := true}) [routedStart,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,readFrame_fixedEval,headerRead,addressOpFits,addressOp,st,NatState.ofWords,frame,
        scan _ _ _ (by decide : (85 : Word 8).val ≤ 86),scan _ _ _ (by decide : (86 : Word 8).val ≤ 86),
        scan _ _ _ (by decide : (63 : Word 8).val ≤ 86),indirectSafe,fields.declaration,fields.views.1,
        fields.views.2,fields.header.2.2,d,small,large,own,Fin.ext_iff.symm,ordered.ne'] at * <;>
      simp_all [ownIndex,peerIndex,Layout.view]
  obtain ⟨es,t,mt,r,cap,eqn⟩ := routedStart.runFixed pub mac s m safe
  have ret : mt = m := by
    apply funext; intro addr; apply Fin.ext
    exact congrFun (congrArg NatState.mem eqn) addr |>.trans (by
      by_cases e : (NatState.ofWords s m).reg 3 = (NatState.ofWords s m).reg 14 <;>
        simp [routedStart,Code.block,Code.fixedEval,readFrame_fixedEval,headerRead,e] <;> rfl)
  have stable j (hj : j.val < 24) : t j = s j := by
    apply r.keepsReg
    exact (by decide : ∀ j : Reg, j.val < 24 → routedStart.keeps j = true) j hj
  have post : readings t 36 = l.view ownIndex peerIndex ∧
      readings t 37 = l.view ownIndex peerIndex+l.selectors := by
    change (NatState.ofWords t mt).reg 36 = _ ∧ (NatState.ofWords t mt).reg 37 = _
    rw [eqn]
    cases upper <;> simp (config := {decide := true}) [routedStart,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,headerRead,addressOp,NatState.ofWords,ownIndex,peerIndex,Layout.view,frame,
      fields.declaration,fields.views.1,fields.views.2,fields.header.2.2,d,small,large,own,Fin.ext_iff.symm,ordered.ne']
  have signs := r.unsigned_events (by decide)
  exact ⟨es,t,mt,r,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (signs e he).1,
    fun e he => (signs e he).2⟩,cap,post.1,post.2,ret,stable⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataImage

/-! # Reading a compiled data row from the scheduled transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open Packing.Directory.ISA (putWords putWords_append putWords_outside putWords_read)
open DiagonalResidueRAM (word)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0194 (prefix_length)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0184 (addFieldVal cursorVal)

variable {w : ℕ}

private theorem prefix_read (d : Layout) (m : Memory w) {i k : ℕ} (hi : i < k) (j : Fin 7) :
    putWords m d.output (emittedPrefix d m k) (d.output+i*7+j.val) = (encoded d m i)[j.val]'j.isLt := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [emittedPrefix,putWords_append,prefix_length]
    by_cases h : i = k
    · subst k; exact putWords_read _ _ (encoded d m i) ⟨j.val,j.isLt⟩
    · rw [putWords_outside _ _ _ _ (Or.inl (by have := j.isLt; omega))]
      exact ih (by omega)

/-- The published count and every column of every populated data transfer record are
present in the addressed memory handed to the shared-row append phase. -/
theorem publish_read (d : Layout) (pub : Arg → Word w) (m : Memory w)
    (separate : (pub 0).val+13 < d.output ∨ d.output+d.count*7 ≤ (pub 0).val+13) :
    publish d pub m ((pub 0).val+13) = word w d.count ∧ ∀ i < d.count, ∀ j : Fin 7,
      publish d pub m (d.output+i*7+j.val) = (encoded d m i)[j.val]'j.isLt := by
  refine ⟨Function.update_self ..,fun i hi j => ?_⟩
  have neq : d.output+i*7+j.val ≠ (pub 0).val+13 := by rcases separate with a | a <;> have := j.isLt <;> omega
  rw [publish,Function.update_of_ne neq,prefix_read d m hi]

/-- Data semantics of the complete seven words in a physical scheduler record. The
scheduler computes the extra ordinal in its separate table and leaves the source,
owner and both slot words intact. -/
theorem range_fields {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w) {i : ℕ} (hi : i < l.count)
    (d : Layout) (m : Memory w) (r : Row)
    (recorded : ∀ j : Fin 7, before (l.records+i*7+j.val) =
      (record d (readings m) r)[j.val]'j.isLt) :
    let v := tableRange l after i
    v.kind.val = 1 ∧ v.teamA.val = r.team ∧
      v.teamB.val = readings m (d.owners+r.cell*2) ∧ v.width.val = r.width ∧
      v.source.val = r.sourceBase d.pins ∧ v.dstA.val = 0 ∧
      v.dstB.val = readings m (d.owners+r.cell*2+1) + r.slot := by
  let base := cursorAt (Fin.ofNat _ l.records : Word w) 7 i
  have cap : l.records+i*7+6 < 2^w := by
    have := al.address (l.contains_record hi (by decide : 6 < 7)); omega
  have bv : base.val = l.records+i*7 := cursorVal l.records 7 i (by omega)
  have column (j : Fin 7) : readings after (base + Fin.ofNat _ j.val).val =
      (record d (readings m) r)[j.val]'j.isLt := by
    have h := l.contains_record hi j.isLt
    have inside : l.contains .records (l.records+i*7+j.val) := by
      convert h using 1; omega
    rw [addFieldVal _ _ (by have := j.isLt; omega),bv,
      image.outside _ (al.separate .records .widths _ (by decide) inside)
        (al.separate .records .ordinals _ (by decide) inside)
        (al.separate .records .offsets _ (by decide) inside)
        (al.separate .records .used _ (by decide) inside),recorded]
  refine ⟨?_,column 1,column 2,column 3,column 4,column 5,column 6⟩
  change readings after base.val = 1
  simpa [record] using column 0

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionTableAllocation

/-! # Deterministic physical placement of the routing tables

Reserve the arrays from a chosen base after the full boot frame, input and any earlier
scratch buffers. The public bases depend on the maximum number of rows, so a dynamically
emitted row count changes the loop extent without moving any later array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The order of the six native arrays, allowing gaps between them. -/
structure TableLayout.Ordered (l : TableLayout) : Prop where
  /-- All 31 boot fields precede the transmission records. -/
  frame : l.frame + 31 ≤ l.records
  /-- All seven-word records precede the square width table. -/
  records : l.records + 7*l.count ≤ l.widths
  /-- The width table precedes the cubic offset table. -/
  widths : l.widths + l.teams^2 ≤ l.offsets
  /-- The offset table precedes the oriented total table. -/
  offsets : l.offsets + l.teams^3 ≤ l.used
  /-- The oriented total table precedes the ordinal table. -/
  used : l.used + l.teams^2 ≤ l.ordinals

/-- Increasing half-open array intervals give all word-fit and separation
conditions required by the scheduler. -/
theorem TableLayout.Ordered.allocated {l : TableLayout} (ordered : l.Ordered)
    {w : ℕ} (teams : 2 < l.teams) (room : l.ordinals+l.count < 2^w) : l.Allocated w := by
  obtain ⟨frame,records,widths,offsets,used⟩ := ordered
  refine ⟨teams,by omega,?_,?_⟩
  · intro a
    cases a <;> simp only [TableLayout.base,TableLayout.length] <;> omega
  · intro a b i hn ha hb
    cases a <;> cases b <;> simp_all only [TableLayout.contains,TableLayout.base,TableLayout.length,
      ne_eq,not_true_eq_false] <;> omega

/-- Place the six routing arrays in their native order. The row count can be
chosen after the public record capacity and all directory pointers are fixed. -/
def TableLayout.reserve (frame records R maxRows count : ℕ) : TableLayout :=
  let widths := records + 7*maxRows
  let offsets := widths + R^2
  let used := offsets + R^3
  let ordinals := used + R^2
  ⟨frame,R,count,records,widths,offsets,used,ordinals⟩

/-- First address available for later payload or cell-input arrays. -/
def TableLayout.reserveEnd (records R maxRows : ℕ) : ℕ :=
  records + 8*maxRows + 2*R^2 + R^3

/-- Reserving from any base after the boot frame accommodates every emitted row count
up to the prescribed capacity. -/
theorem TableLayout.reserve_ordered {frame records R maxRows count : ℕ} (frameRoom : frame+31 ≤ records)
    (rows : count ≤ maxRows) : (TableLayout.reserve frame records R maxRows count).Ordered := by
  constructor <;> dsimp [TableLayout.reserve] <;> omega

/-- The fixed allocation's upper sentinel bounds the live ordinal array. -/
theorem TableLayout.reserve_extent {frame records R maxRows count : ℕ} (rows : count ≤ maxRows) :
    let l := TableLayout.reserve frame records R maxRows count
    l.ordinals+l.count ≤ TableLayout.reserveEnd records R maxRows := by
  dsimp [TableLayout.reserve,TableLayout.reserveEnd]
  omega

/-- A single fitted upper sentinel supplies every required address bound for the
concrete scheduler allocation. -/
theorem TableLayout.reserve_allocated {w frame records R maxRows count : ℕ} (teams : 2 < R)
    (frameRoom : frame+31 ≤ records) (rows : count ≤ maxRows)
    (room : TableLayout.reserveEnd records R maxRows < 2^w) :
    (TableLayout.reserve frame records R maxRows count).Allocated w :=
  (TableLayout.reserve_ordered frameRoom rows).allocated teams
    ((TableLayout.reserve_extent rows).trans_lt room)

/-- The same quartic word range used by the packed-directory writer covers this
allocation's final sentinel when the base, team count and record capacity fit the
public bound. -/
theorem TableLayout.reserveEnd_le_wordBound {records R maxRows B : ℕ}
    (base : records ≤ B) (teams : R ≤ B) (rows : maxRows ≤ B) :
    TableLayout.reserveEnd records R maxRows ≤ Packing.Directory.ISA.wordBound B := by
  calc
    _ ≤ B + 8*B + 2*B^2 + B^3 := by unfold TableLayout.reserveEnd; gcongr
    _ ≤ _ := by unfold Packing.Directory.ISA.wordBound; nlinarith [Nat.zero_le (B^4), Nat.zero_le (B^3)]

/-- All earlier memory, including any extended frame fields before the chosen record
base, survives construction of the scheduling tables. -/
theorem TableLayout.Image.before_records {l : TableLayout} {row : ℕ → TableRow} {before mem : ℕ → ℕ}
    (image : l.Image row before mem) (ordered : l.Ordered) {a : ℕ} (ha : a < l.records) :
    mem a = before a := by
  obtain ⟨_,rec,widths,off,used⟩ := ordered
  apply image.outside <;> simp only [TableLayout.contains,TableLayout.base,TableLayout.length] <;> omega

/-- The physical processor layout in the boot frame, including the header destination
in field 25, remains available in the post-scheduler memory. -/
theorem TableLayout.Image.broadcast_of_ordered {l : TableLayout} {row : ℕ → TableRow} {before mem : ℕ → ℕ}
    (image : l.Image row before mem) (ordered : l.Ordered) {pub : Arg → ℕ} (hf : pub 0 = l.frame)
    {f : BroadcastFrame} (initial : f.At pub before) : f.At pub mem := by
  have eq (i : ℕ) (hi : i < 31) : frameField pub mem i = frameField pub before i := by
    unfold frameField
    apply image.before_records ordered
    have := ordered.frame
    omega
  simpa only [BroadcastFrame.At, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
    eq 4 (by decide), eq 5 (by decide), eq 25 (by decide)] using initial

/-- A row's destinations after the scheduling allocation are disjoint from the
physical descriptor and ordinal arrays at every intervening write. -/
theorem Transmission.Range.directorySeparated_of_ordered {w : ℕ} {l : TableLayout} (ordered : l.Ordered)
    (r : Transmission.Range w) (self : Word w)
    (dest : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w) :
    r.directorySeparated self l := by
  obtain ⟨_,rec,widths,off,used⟩ := ordered
  intro mode sel d hd
  obtain ⟨after,room⟩ := dest mode sel d hd
  refine ⟨room,fun a ha => Or.inl ?_⟩
  rcases ha with h | h <;> simp only [TableLayout.contains,TableLayout.base,TableLayout.length] at h <;> omega

/-- Placing destinations after the ordinal table separates them from the entire schedule:
the physical frame, all cubic offsets and both orientations of the totals. -/
theorem Transmission.Range.scheduleSeparated_of_ordered {w : ℕ} {l : TableLayout}
    {row : ℕ → TableRow} {before : ℕ → ℕ} {m : Memory w}
    (image : l.Image row before (readings m)) (ordered : l.Ordered)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (r : Transmission.Range w) (self : Word w)
    (dest : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w) :
    r.scheduleSeparated self pub m l.teams := by
  have field (i : ℕ) (hi : i < 31) : frameField (readings pub) (readings m) i = before (l.frame+i) := by
    change readings m ((pub 0).val+i) = before (l.frame+i)
    rw [hf]
    exact image.before_records ordered (by have := ordered.frame; omega)
  apply r.scheduleSeparated_of_above
  intro mode sel d hd
  obtain ⟨after,room⟩ := dest mode sel d hd
  refine ⟨le_trans ?_ after,room⟩
  rw [Transmission.scheduleCeiling,field 17 (by decide),field 18 (by decide),
    loaded.2.2.2.2.1,loaded.2.2.2.2.2.1]
  change max ((pub 0).val+26) (max (l.offsets+l.teams^3) (l.used+l.teams^2)) ≤ l.ordinals+l.count
  obtain ⟨frame,rec,widths,off,used⟩ := ordered
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeDirectedIntervalNative

/-! # From the native label chooser to the physical directed cable intervals

The input is the original RAM frame and the two sparse geometry arrays. The label pass
preserves these arrays. Its output labels and the preserved geometry jointly describe
the rows needed by the directed interval scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing MeanChoice RoutingISA VPVNP.BurstRAM

private theorem cable_unchanged {t : LabelIndex.Layout} {before after : ℕ → ℕ} {lab : ℕ}
    (keep : ∀ a < lab, after a = before a) (low : t.cables + t.cableCount * 3 ≤ lab)
    {i : ℕ} (hi : i < t.cableCount) :
    LabelIndex.cableAt t after i = LabelIndex.cableAt t before i := by
  dsimp only [LabelIndex.cableAt]
  rw [keep _ (by omega), keep _ (by omega), keep _ (by omega)]

private theorem delivery_unchanged {t : LabelIndex.Layout} {before after : ℕ → ℕ} {lab : ℕ}
    (keep : ∀ a < lab, after a = before a) (low : t.deliveries + t.deliveryCount * 7 ≤ lab)
    {i : ℕ} (hi : i < t.deliveryCount) :
    LabelIndex.deliveryAt t after i = LabelIndex.deliveryAt t before i := by
  dsimp only [LabelIndex.deliveryAt]
  rw [keep _ (by omega), keep _ (by omega)]

private theorem traffic_unchanged (t : LabelIndex.Layout) (before after : ℕ → ℕ)
    (ep : LabelIndex.Endpoints t before) (ep' : LabelIndex.Endpoints t after)
    (hc : ∀ i : Fin t.cableCount, LabelIndex.cableAt t after i = LabelIndex.cableAt t before i)
    (hd : ∀ i : Fin t.deliveryCount, LabelIndex.deliveryAt t after i = LabelIndex.deliveryAt t before i) :
    LabelIndex.fromTables t after ep' = LabelIndex.fromTables t before ep := by
  funext r
  cases r with
  | inl i =>
    dsimp only [LabelIndex.fromTables, LabelIndex.Cable.traffic]
    congr 1
    · exact Fin.ext (congrArg LabelIndex.Cable.src (hc i))
    · exact Fin.ext (congrArg LabelIndex.Cable.dst (hc i))
    · exact congrArg LabelIndex.liveWidth (hc i)
  | inr i =>
    dsimp only [LabelIndex.fromTables]
    congr 1
    · exact Fin.ext (congrArg Prod.fst (hd i))
    · exact congrArg Prod.snd (hd i)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A]

/-- Execute the actual label program. Its output codes describe the physical intervals on
the post-run memory, where the sparse cable and delivery columns retain their input values. -/
theorem native_chooser_rows (N : Network D P bits) (cell : N.Site → C) (recv : A → C)
    (dataWidth : A → ℕ) {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (n d : ℕ) (hd : 0 < d) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let t := LabelIndex.layout base before
    let lab := before (base+48)
    let l := chooserLayout t base lab (before (base+57)) (before (base+58))
    ∀ (ep : LabelIndex.Endpoints t before) (cells : C ≃ Fin t.cells)
      (edges : N.CrossingEdge cell ↪ Fin t.cableCount) (data : A ↪ Fin t.deliveryCount)
      (hz : d^(n+1) = t.labels),
      RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t before ep)
        cells (edges.sumMap data) →
      LabelIndex.Allocated t → t.cables+t.cableCount*3 ≤ lab → t.deliveries+t.deliveryCount*7 ≤ lab →
      lab+t.cells ≤ t.heads → base+56 < t.heads → t.dataMean+t.labels ≤ 2^w →
      LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w →
      ∃ tr out mt, Runs pub macros LabelIndex.directoryProgram s m tr out mt ∧
        traceCost tr ≤ LabelIndex.directoryTicks t (d^(n+1)-1) before ∧
        (∀ a < lab, mt a = m a) ∧
        (∀ c : Fin t.cells, (mt (lab+c.val)).val = (tableCodes t before ep (d^(n+1)-1) c).val) ∧
        ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
          (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
          (∀ e, row (ord e) = edges e) ∧ PhysicalRows N cell l (readings mt) ord row
            (cells.toEmbedding.trans Fin.valEmbedding)
            (meanPackedLabel N cell recv dataWidth ((List.finRange t.cells).map cells.symm) n d hd)
            (productCode n d t.labels hz) := by
  intro before base t lab l ep cells edges data hz place al cab dat sep frame addresses cap
  let z := d^(n+1)-1
  have positive := pow_pos hd (n+1)
  have alphabet : t.labels = z+1 := by dsimp [z]; omega
  obtain ⟨tr,out,mt,run,cost,_,codes,off⟩ :=
    LabelIndex.native_table_codes pub macros z s m ep al alphabet sep frame addresses cap
  have keep (a : ℕ) (ha : a < lab) : readings mt a = before a := congrArg Fin.val (off a ha)
  have hc {i : ℕ} (hi : i < t.cableCount) := cable_unchanged keep cab hi
  have hd' {i : ℕ} (hi : i < t.deliveryCount) := delivery_unchanged keep dat hi
  have post : LabelIndex.Endpoints t (readings mt) :=
    ⟨fun i hi => hc hi ▸ ep.cables i hi, fun i hi => hd' hi ▸ ep.deliveries i hi⟩
  have same := traffic_unchanged t before (readings mt) ep post
    (fun i => hc i.isLt) (fun i => hd' i.isLt)
  have placed : RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t (readings mt) post)
      cells (edges.sumMap data) := same ▸ place
  have codes' (c : C) : readings mt (lab+(cells c).val) =
      (tableCodes t (readings mt) post z (cells c)).val := by
    unfold tableCodes
    rw [same]
    exact codes (cells c)
  exact ⟨tr,out,mt,run,cost,off,codes,physicalRows_of_chooser N cell recv dataWidth t
    (readings mt) post cells edges data hd hz placed base lab (before (base+57)) (before (base+58)) codes'⟩


/-- Address and width bounds for the interval pass follow from the incoming cable endpoints,
the assigned label range, and the public ordering of the scratch intervals. -/
theorem chooser_interval_fits (t : LabelIndex.Layout) (before after : ℕ → ℕ)
    (base lab widths ordinals w : ℕ) (ep : LabelIndex.Endpoints t before)
    (keep : ∀ a < lab, after a = before a)
    (codes : ∀ i : Fin t.cells, after (lab+i.val) < t.labels) (positive : 0 < t.labels)
    (cab : t.cables + t.cableCount*3 ≤ lab) (frame : base+58 < lab)
    (lo : lab+t.cells ≤ widths) (sep : widths+t.labels^2 ≤ ordinals)
    (space : ordinals+t.cableCount ≤ 2^w)
    (cap : LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w) :
    (chooserLayout t base lab widths ordinals).Fits w after := by
  let l := chooserLayout t base lab widths ordinals
  have sq := (LabelIndex.wordCaps t before ep w cap).1
  have cols (i : ℕ) (hi : i < t.cableCount) :
      l.src after i = (LabelIndex.cableAt t before i).src ∧
      l.dst after i = (LabelIndex.cableAt t before i).dst ∧
      l.width after i = (LabelIndex.cableAt t before i).width := by
    have c := cable_unchanged keep cab hi
    simpa only [l,chooserLayout,Layout.src,Layout.dst,Layout.width,LabelIndex.cableAt,Nat.mul_comm 3]
      using And.intro (congrArg LabelIndex.Cable.src c)
        (And.intro (congrArg LabelIndex.Cable.dst c) (congrArg LabelIndex.Cable.width c))
  have names (i : ℕ) (hi : i < t.cableCount) :
      l.src after i < t.cells ∧ l.dst after i < t.cells := by
    rw [(cols i hi).1, (cols i hi).2.1]
    exact ep.cables i hi
  change l.Fits w after
  refine ⟨?_,?_,?_,?_,?_,?_,space,?_,?_,?_⟩
  · change base+58 < 2^w; omega
  · change t.cableCount < 2^w; omega
  · change t.labels^2 < 2^w; omega
  · change t.cables+3*t.cableCount ≤ 2^w; omega
  · intro i hi c hc
    change lab+c < 2^w ∧ after (lab+c) < t.labels
    have hn := names i hi
    have hc' : c < t.cells := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hc; omega
    exact ⟨by omega,codes ⟨c,hc'⟩⟩
  · change widths+t.labels^2 ≤ 2^w; omega
  · intro k hk i hi
    change k < t.labels^2 at hk
    change widths+k ≠ ordinals+i; omega
  · intro i hi a ha
    change i < t.cableCount at hi
    have hn := names i hi
    change a ∈ [t.cables+3*i,t.cables+3*i+1,t.cables+3*i+2,lab+l.src after i,lab+l.dst after i] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    change ¬(widths ≤ a ∧ a < widths+t.labels^2) ∧ ¬(ordinals ≤ a ∧ a < ordinals+t.cableCount)
    omega
  · intro i hi k
    have scaled := (LabelIndex.wordCaps t before ep w cap).2.1
    have cableWidth := (Nat.le_mul_of_pos_right _ (pow_pos positive 2)).trans_lt scaled
    let f (j : ℕ) := if l.src after j ≠ l.dst after j ∧ l.key after j = k then l.width after j else 0
    have le := LabelIndex.sumWidth_le (f := f) (g := LabelIndex.Cable.width ∘ LabelIndex.cableAt t before)
      hi (fun j hj => by dsimp [f]; split <;> simp [(cols j hj).2.2])
    apply lt_of_le_of_lt _ (le.trans_lt cableWidth)
    rw [LabelIndex.sumWidth_eq_fin,Fin.sum_univ_eq_sum_range]
    rfl


/-- Execute the chooser and the interval scan consecutively on the original RAM input.
Every final directed width and every positive-width cable's start is the corresponding
physical load or prefix. The final memory still supplies the physical endpoint and
product-label columns, so the same numbering can be used by the host's scatter pass. -/
theorem native_chooser_intervals (N : Network D P bits) (cell : N.Site → C) (recv : A → C)
    (dataWidth : A → ℕ) {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (n d : ℕ) (hd : 0 < d) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let t := LabelIndex.layout base before
    let lab := before (base+48)
    let l := chooserLayout t base lab (before (base+57)) (before (base+58))
    ∀ (ep : LabelIndex.Endpoints t before) (cells : C ≃ Fin t.cells)
      (edges : N.CrossingEdge cell ↪ Fin t.cableCount) (data : A ↪ Fin t.deliveryCount)
      (hz : d^(n+1) = t.labels),
      RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t before ep)
        cells (edges.sumMap data) →
      LabelIndex.Allocated t → t.cables+t.cableCount*3 ≤ lab → t.deliveries+t.deliveryCount*7 ≤ lab →
      lab+t.cells ≤ t.heads → base+58 < lab → t.dataMean+t.labels ≤ 2^w →
      LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w →
      lab+t.cells ≤ l.widths → l.widths+t.labels^2 ≤ l.ordinals → l.ordinals+t.cableCount ≤ 2^w →
      let label := meanPackedLabel N cell recv dataWidth ((List.finRange t.cells).map cells.symm) n d hd
      let enc := productCode n d t.labels hz
      ∃ tr out mf, Runs pub macros (.seq LabelIndex.directoryProgram prepare) s m tr out mf ∧
        traceCost tr ≤ LabelIndex.directoryTicks t (d^(n+1)-1) before +
          (setup.slots + (4*t.labels^2+2) + (2+t.cableCount*(cableStep.slots+1))) ∧
        (∀ a < lab, readings mf a = before a) ∧
        ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
          (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
          (∀ e, row (ord e) = edges e) ∧ PhysicalRows N cell l (readings mf) ord row
            (cells.toEmbedding.trans Fin.valEmbedding) label enc ∧
          (∀ u, readings mf (l.widths+pairCode enc u) =
            load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) u) ∧
          ∀ e, 0 < crossWidth N cell e → readings mf (l.ordinals+(edges e).val) =
            intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
              (crossWidth N cell ∘ ord.symm) (ord e) := by
  intro before base t lab l ep cells edges data hz place al cab dat labels frame addresses cap lo sep space label enc
  have frame' : base+56 < t.heads := by omega
  obtain ⟨tr,out,mt,run,cost,off,codes,ord,row,aligned,physical⟩ :=
    native_chooser_rows N cell recv dataWidth pub macros n d hd s m ep cells edges data hz
      place al cab dat labels frame' addresses cap
  have keep (a : ℕ) (ha : a < lab) : readings mt a = before a := congrArg Fin.val (off a ha)
  have positive : 0 < t.labels := hz ▸ pow_pos hd (n+1)
  have bounds (i : Fin t.cells) : readings mt (lab+i.val) < t.labels := by
    change (mt (lab+i.val)).val < t.labels
    rw [codes i]
    exact (tableCodes t before ep (d^(n+1)-1) i).isLt.trans_le (by omega)
  have fit := chooser_interval_fits t before (readings mt) base lab l.widths l.ordinals w
    ep keep bounds positive cab frame lo sep space cap
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have fields : l.Fields (readings mt) :=
    ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
      field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨fs,u,mf,run',cost',_,img⟩ := run_prepare pub macros l out mt fit rfl fields
  have image : l.Image (readings mt) l.count (readings mf) := img
  have retain (a : ℕ) (ha : a < lab+t.cells) : readings mf a = readings mt a :=
    image.outside _ (by omega) (by omega)
  have cols (i : Fin l.count) : l.src (readings mf) i = l.src (readings mt) i ∧
      l.dst (readings mf) i = l.dst (readings mt) i ∧ l.width (readings mf) i = l.width (readings mt) i := by
    have hi : i.val < t.cableCount := i.isLt
    exact ⟨retain _ (show t.cables+3*i.val < lab+t.cells by omega),
      retain _ (show t.cables+3*i.val+1 < lab+t.cells by omega),
      retain _ (show t.cables+3*i.val+2 < lab+t.cells by omega)⟩
  have finalRows : PhysicalRows N cell l (readings mf) ord row (cells.toEmbedding.trans Fin.valEmbedding)
      label enc := by
    constructor
    · intro i
      rw [(cols (row i)).1,(cols (row i)).2.1,(cols (row i)).2.2]
      exact physical.cable i
    · intro c
      exact (retain _ (Nat.add_lt_add_left (cells c).isLt lab)).trans (physical.labels c)
    · intro i hi
      rw [(cols i).1,(cols i).2.1,(cols i).2.2]
      exact physical.holes i hi
  refine ⟨tr++fs,u,mf,run.seq run', (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost cost'),
    fun a ha => (retain a (by omega)).trans (keep a ha),ord,row,aligned,finalRows,
    physical.image_load image,?_⟩
  intro e he
  have width : 0 < crossWidth N cell (ord.symm (ord e)) := by rwa [ord.symm_apply_apply]
  rw [← aligned e]
  exact physical.image_intervalStart image (ord e) width

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end
