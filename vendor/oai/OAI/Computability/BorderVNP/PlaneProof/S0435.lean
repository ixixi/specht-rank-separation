module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0324
public import OAI.Computability.BorderVNP.PlaneProof.S0428B
public import OAI.Computability.BorderVNP.PlaneProof.S0415
public import OAI.Computability.BorderVNP.PlaneProof.S0426B
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0416B
public import OAI.Computability.BorderVNP.PlaneProof.S0416

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOrderedBuffer

/-! # Site-major typed buffers in a combined native geometry output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0269 (field)

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}
variable (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) (anchors : Frame σ (Fin s × Fin q))
variable (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (pad : s<2^q) (dest H : ℕ) (x : σ → Bool)
variable (owner : Fin s → Fin C) (anchor : Fin s → Fin s) (linked : ∀ i, owner (anchor i)=owner i)

private noncomputable abbrev runtimeArgs (e : E) := value fun j : Fin w => up.eval x (.inl (.inr (.inl (e,j))))
private noncomputable abbrev runtimeFields (i : Fin s) (e : I) := value fun j : Fin w => up.eval x (.inr (i,e,j))
private noncomputable abbrev branchDirectory := (T.directory owner (runtimeArgs up x) (runtimeFields up x)).regroup anchor

local notation3 "g₀" => up.eval x
local notation3 "args₀" => fun (e : E) => value fun (j : Fin w) => (g₀) (.inl (.inr (.inl (e,j))))
local notation3 "fields₀" => fun (i : Fin s) (e : I) => value fun (j : Fin w) => (g₀) (.inr (i,e,j))
local notation3 "D₀" => T.directory owner (args₀) (fields₀)
local notation3 "G₀" => (D₀).regroup anchor
local notation3 "sorted₀" => T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad

include linked in
private theorem wordExtent : T.atoms.length=(G₀).words.length :=
  (((D₀).regroup_wordCapacity anchor rfl linked).trans (T.wordCapacity owner (args₀) (fields₀))).symm

private theorem chunkExtent : T.chunkLabels.length=((G₀).referenceRows pin).length := by
  simpa only [List.length_map] using congrArg List.length
    ((T.chunkLabels_eval owner (args₀) (fields₀) pin).trans ((D₀).regroup_owners anchor pin).symm)

variable (wide : 2^T.recordDepth ≤ 2^(w+k)) (keysFit : C<2^k)
variable (actual : ∀ i : Fin s, value (fun j : Fin q => anchors.eval x (i,j))=(anchor i).val)
variable (keys : ∀ i : Fin s, value (fun j : Fin k => up.eval x (.inl (.inl (i,j))))=(owner i).val)
variable (boxFit : ∀ c : Fin C, ((branchDirectory T up x owner anchor).cellBoxes c).length<2^w)
variable (rowFit : ∀ c : Fin C, ((branchDirectory T up x owner anchor).cellRecords c).length<2^w)
variable (fits : ∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (runtimeFields up x z.1))
variable (lit : ∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2=.literal n → n<2^w)

include linked wide keysFit actual keys boxFit rowFit fits lit in
private theorem ordered_inputs :
    (∀ i : Fin T.atoms.length, ((G₀).words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (SiteSort.pair ((sorted₀).eval x) i)) ∧
    (∀ i : Fin T.chunkLabels.length, value (fun j => (sorted₀).eval x (.inr (.inl (i,j)))) =
      (((G₀).referenceRows pin).get (i.cast (chunkExtent T up pin x owner anchor))).1.val) ∧
    (fun e => value fun j => (sorted₀).eval x (.inr (.inr (.inl (e,j))))) = T.arguments (args₀) (fields₀) ∧
    (sorted₀).eval x (.inr (.inr (.inr ()))) = (g₀) (.inl (.inr (.inr ()))) := by
  have rows (c : Fin C) := ((D₀).regroup_counts anchor rfl linked c).symm.trans_lt (rowFit c)
  obtain ⟨_,labels,argsOk,ok⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    x owner keys keysFit boxFit rows fits lit
  obtain ⟨words,rest⟩ := T.orderedPins_values up anchors baseOwner T.sort_rooms.2.2 pad wide x owner anchor linked
    actual keys keysFit boxFit rows fits lit
  refine ⟨words,?_,funext (fun e => (congrArg value (funext fun j => rest (.inr (.inl (e,j))))).trans (argsOk e)),
    (rest _).trans ok⟩
  intro i
  have h := congrArg (fun ys : List (Fin C) => ys[i.val]?)
    ((T.chunkLabels_eval owner (args₀) (fields₀) pin).trans ((D₀).regroup_owners anchor pin).symm)
  have bound : i.val < ((G₀).referenceRows pin).length := (i.cast (chunkExtent T up pin x owner anchor)).isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,
    Option.map_some,Option.some.injEq] at h
  exact (congrArg value (funext fun j => rest (.inl (i,j)))).trans ((labels i).trans (congrArg Fin.val h))

include linked wide keysFit actual keys boxFit rowFit fits lit in
/-- The validity output of the site-major frame is the validity bit of the real
upstream geometry. It is available even before its word banks are emitted. -/
theorem Template.ordered_valid :
    (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inr ()) = (g₀) (.inl (.inr (.inr ()))) := by
  have h := (ordered_inputs T up anchors baseOwner pin pad x owner anchor linked wide keysFit actual keys
    boxFit rowFit fits lit).2.2.2
  unfold Template.orderedFrame
  rw [joint_valid]
  exact (Frame.step_eval ..).trans h

include linked wide keysFit actual keys boxFit rowFit fits lit in
/-- A combined native emitter which publishes every word of this one Boolean
frame at the stated addresses supplies the genuine typed site-major buffers,
with the canonical three sort depths of the template. -/
theorem Template.ordered_buffers (sourceFit : dest+2^T.publicDepth<2^w) (hd : 2^T.chunkDepth≤2^w)
    (header : H<2^w) (one : 1<2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^T.publicDepth)), Schema.Buffers (G₀)
      (wordExtent T up x owner anchor linked ▸ T.sort_rooms.1) (chunkExtent T up pin x owner anchor ▸ T.sort_rooms.2.1)
      dest H (fun i => (((G₀).referenceRows pin).get i).2) (fun i => (((G₀).referenceRows pin).get i).1)
      (T.arguments (args₀) (fields₀)) mem π := by
  obtain ⟨words,ids,argsEq,_⟩ := ordered_inputs T up anchors baseOwner pin pad x owner anchor linked wide keysFit
    actual keys boxFit rowFit fits lit
  obtain ⟨π,buf⟩ := Schema.fixed_buffers_of_output T.sort_rooms.1 T.sort_rooms.2.1 dest H
    (T.reference baseOwner pin) (sorted₀) x keysFit sourceFit hd header one (G₀) pin
    (wordExtent T up x owner anchor linked) (chunkExtent T up pin x owner anchor)
    (T.fixedReference_regroup baseOwner owner pin (args₀) (fields₀) anchor linked) words ids mem output
  exact ⟨π,argsEq ▸ buf⟩

end CellPacketGeometry.LiveWords

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork LiveWords CellSparse Packet GeometryFrameEncoding

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- Read any published word bit or the validity bit of the ordered packet bank
from the true retained feed frame of the single native emitter. -/
theorem Feeds.ordered_eval (F : Feeds σ R B U V E a d t k w)
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
    (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
    (pad : (roster a S L).length<2^q) (dest H : ℕ) (x : σ → Bool) (z) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).eval x z =
    ((template S L boxes sh lh priv rep).orderedFrame
      (source (cap := cap) S L access hd ht room croom hs hl) (anchors S L access hd ht room)
      base pointer pad dest H).eval (F.frame.eval x) z :=
  Frame.subst_eval ..

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySignedFields

/-! # Physical private sizes, signed count addresses, and original one-copy source pointers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
variable (arena stride gap desc g digits : ℕ)

private noncomputable def view : Frame (σ ⊕ TerminalTable.Outputs a m n C k w) (CellAddressViews.View a m n C × Fin w) :=
  Frame.initial (Sum.inr ∘ Sum.inl)

/-- Both real report fields and source addresses read a single terminal
address bank. The finite-field variant can transpose the two report indices. -/
noncomputable def frame : Frame σ (Spare.Field C g digits (Fin entries) × Fin w) :=
  (Spare.fields view (OpaqueSlots.fromBank F entry arena stride gap desc)).subst (TerminalTable.bank F boxes).withInput

/-- The pointer column alone, useful for comparison with the actual returned
original site metadata. -/
noncomputable def pointers : Frame σ (Fin entries × Fin w) :=
  (OpaqueSlots.fromBank F entry arena stride gap desc).subst (TerminalTable.bank F boxes).withInput

/-- Sharing the terminal view preserves the real report generator and all
received-base pointer values, bit for bit. -/
theorem frame_eval (x : σ → Bool) :
    (frame F boxes entry arena stride gap desc g digits).eval x =
      (Spare.fields (g := g) (digits := digits) (CellAddressViews.frame F)
        (pointers F boxes entry arena stride gap desc)).eval x := by
  have views : (view (σ := σ) (k := k)).eval ((TerminalTable.bank F boxes).withInput.eval x) =
      (CellAddressViews.frame F).eval x := by
    funext p; simp [view,TerminalTable.bank]
  funext p
  rcases p with ⟨(_|f)|j,b⟩
  · simp [frame,Spare.fields_eval]
  · simp only [frame,Frame.subst_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_some,FinalReports.frame,Frame.step_eval,views]
  · simp [frame,Spare.fields_eval,pointers]

/-- Sparse public gate cost, charging the terminal address bank once. -/
theorem frame_size :
    (frame F boxes entry arena stride gap desc g digits).size ≤ (TerminalTable.bank F boxes).size +
      (C+C*g*digits)*w*(100*(w+1)) + (OpaqueSlots.fromBank F entry arena stride gap desc).size+2 := by
  have h := Spare.fields_size (g := g) (digits := digits) (view (σ := σ) (k := k)) (OpaqueSlots.fromBank F entry arena stride gap desc)
  simp only [view,Frame.initial_size,zero_add] at h
  simp only [frame,Frame.subst_size,Frame.withInput_size,view]
  omega

theorem frame_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C≤R)
    (originals : C+entries+1≤R) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame F boxes entry arena stride gap desc g digits).size ≤
      8000*R*(W+1)^3+(C+C*g*digits)*w*(100*(w+1))+2 := by
  have core := frame_size F boxes entry arena stride gap desc g digits
  have one := TerminalTable.bank_cubic F boxes R W rows widths
  have two := OpaqueSlots.fromBank_cubic F entry arena stride gap desc R W originals widths.2
  simp only [Nat.mul_assoc] at one two core ⊢
  omega

/-- The actual original site pointer stored at the packet's public operand pin. -/
theorem pointer_bits (x : σ → Bool) (i : Fin entries) (b : Fin w) :
    (frame F boxes entry arena stride gap desc g digits).eval x (.inr i,b) =
      (OpaqueSlots.fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (i,b) := by
  simp [frame,Spare.fields_eval]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (state : N.Site → Site) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
variable (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

include physical sizeFit in
/-- The public descriptor's payload pointer is the true supplied-bank address
of its retained original, including the address-only gap and earlier originals. -/
theorem pointer_read (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val) (hd : desc<2^w)
    (room : ∀ c : Fin C, (∑ i : Fin entries, if cell (host i)=c then desc else 0)<2^w)
    (i : Fin entries)
    (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      RoutingISA.PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val<2^w) :
    value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (.inr i,b)) =
      arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
        RoutingISA.PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  simp only [pointer_bits]
  exact OpaqueSlots.fromBank_live F N cell (fun v => (state v).size) sid edges ports physical sizeFit boxes
    entry host hosts old owners arena stride gap desc hd room i limit

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteCandidatePortNames

/-! # Original private incidence rows in the finite candidate's flattened terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Shortening.Adaptive Packing Inherited EnrichedOuter

private theorem nestedPort_val {P : Type} {np : ℕ} (leaf : P ↪ Fin np) (k j : ℕ) (p : Port k P j) :
    let z := portEquiv k P j p
    (Parallel.nestedPorts k leaf j p).val = z.1.val*np+(leaf z.2).val := by
  induction j with
  | zero =>
    change (leaf p).val = 0 * np + (leaf p).val
    simp
  | succ j ih =>
    obtain ⟨a,p⟩ := p
    change (Parallel.nestedPorts k leaf j p).val + Parallel.nestedCapacity k np j * a.val = _
    rw [ih,WorkWords.nested_count,portEquiv_succ,copyIndex_val]
    ring

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

private theorem privatePort_val {P : Type} {np : ℕ} (leaf : P ↪ Fin np) (t : ℕ) (p : Port (fan S) P t) :
    let z := portEquiv (fan S) P t p
    (privatePorts S leaf t p).val = z.1.val*np+(leaf z.2).val := by
  induction t with
  | zero =>
    change (leaf p).val = 0 * np + (leaf p).val
    simp
  | succ t ih =>
    obtain ⟨i,p⟩ := p
    let a := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm (i,p)
    have h := nestedPort_val (privatePorts S leaf t) S.fanIn S.rounds a
    rw [show portEquiv S.fanIn (Port (fan S) P t) S.rounds a = (i,p) from Equiv.apply_symm_apply _ _] at h
    have cap : portCapacity S np t = (fan S)^t*np := by
      simpa only [Parallel.nestedCapacity,pow_zero,one_mul] using WorkWords.path_count (np := np) S t 0
    refine h.trans ?_
    rw [ih,cap,portEquiv_succ,copyIndex_val]
    ring

/-- The physical port directory used by the inherited private evaluator
of the selected program on its true flattened terminal. -/
def fieldIncomingPorts (tiles t : ℕ) :=
  Flat.portRows t (privatePorts S (Function.Embedding.refl (Fin tiles)) t)

/-- The numerical input ordinals of the inherited evaluator agree with
the row-major port IDs used by the native geometry exporter. -/
theorem fieldIncomingPorts_val (tiles t : ℕ) (z : Fin ((fan S)^t) × Fin tiles) :
    (fieldIncomingPorts S tiles t z).val = (finProdFinEquiv z).val := by
  have h := privatePort_val S (Function.Embedding.refl (Fin tiles)) t ((portEquiv (fan S) (Fin tiles) t).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (by change z.1.val * tiles + z.2.val = z.2.val + tiles * z.1.val; ac_rfl)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOpaqueRuntime

/-! # Equality of the public opaque-address circuit and the native placement read -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing CellAddressCircuit CellAddresses CellSparse.Packet RoutingISA
open ParseBatchSort VPVNP.VerifierNetwork

private theorem count_room (l : PrivatePlacement.Layout) {w : ℕ} {before : ℕ → ℕ} (h : l.Fits w before)
    (n : ℕ) (hn : n≤l.entries) (c : ℕ) : PrivatePlacement.prefixCounts (l.owner before) l.desc n c < 2^w := by
  induction n with
  | zero => simp [PrivatePlacement.prefixCounts]
  | succ n ih =>
    by_cases key : l.owner before n=c
    · have value := (h.values n hn).2
      rw [key] at value
      simpa only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_true] using value
    · simpa only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_false,Nat.add_zero] using ih (by omega)

variable {D J a m n C d k w A : ℕ} {P σ Orig : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (F : Fields a m n C d k w σ) (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (entry : Fin J → Fin a) (host : Fin J → N.Site) (sites : ∀ i, entry i=siteID (host i))
variable (live : Fin A → P) (head origin arena stride gap desc : ℕ) (before placed mem : ℕ → ℕ)
local notation "place" => RoutingOutputs.privateLayout head origin m C J desc gap

include physical code fit sites in
/-- The Boolean slot column returns exactly the received absolute pointer in the
native frame. The placement run supplies all segmented count and description
width bounds, including for empty cells. -/
theorem fromBank_runtime (boxes : Fin a → List (Source.Box Orig))
    (geo : RoutingOutputs.Image F (siteID ∘ host) (portID ∘ live) x origin before)
    (placedImage : (place).Image before J placed) (placedFit : (place).Fits w before)
    (j : Fin J) (ptr : mem (head+64)=(place).raw)
    (row : Directory.ISA.placement mem (place).raw j=Directory.ISA.placement placed (place).raw j)
    (receive : mem (mem (head+72)+2*(cell (host j)).val+1)=arena+stride*(cell (host j)).val)
    (address : opaqueFrameSlot mem head j < 2^w) :
    value (fun b => (fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (j,b)) =
      opaqueFrameSlot mem head j := by
  have src := geo.placed N cell aux siteID edgeID portID F physical code fit host live origin before
  have own (i : Fin J) : (place).owner before i.val=(cell (host i)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm i.val 2]
      using congrArg Prod.fst (src.1 i)
  have totals (c : Fin C) : (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w := by
    have bound := count_room place placedFit J le_rfl c.val
    simp only [PrivatePlacement.prefixCounts,← Fin.sum_univ_eq_sum_range] at bound
    simpa only [own,Fin.val_inj,show (place).desc=desc from rfl] using bound
  have width := (placedFit.values j.val j.isLt).2
  have hd : desc < 2^w := (Nat.le_add_left _ _).trans_lt width
  have actual := geo.opaqueFrameSlot N cell aux siteID edgeID portID F physical code fit host live head origin desc gap
    before placed mem placedImage placedFit (fun c => arena+stride*c.val) j ptr row receive
  rw [actual] at address ⊢
  exact fromBank_live F N cell aux siteID edgeID portID physical fit boxes entry host sites ((place).owner before)
    own arena stride gap desc hd totals j address

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowGroupFields

/-! # Reading all three group-scheduling frames after the actual declaration bootstrap -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0416B (label_arena_order)

/-- The three real frame loads see the installed cube dimensions, selected coordinate and power,
physical address literals, initial team count and exterior-budget word. The cell count is the
value published by the geometry prefix, preserved through its label and declaration passes. -/
theorem groupFields_of_decoded {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (bits : List Bool) (selected m : Memory w) (regs : Bank w)
    (decl : Broadcast a.n a.header.d a.header.cap) (r X : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits selected)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) (.ofWords regs m))
    (axis : readCode (a.n+1) decl.1 < a.n+1) (base : (pub 0).val+112 ≤ a.header.header)
    (extent : f.dst+bits.length ≤ a.header.header) (count : readings selected ((pub 0).val+11) = a.cells)
    (teams : f.teams = r+1) (budget : (old 0).val = X) (high : a.stop < 2^w) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    let t := teamLayout a r
    l.Fields (readings m) ∧ t.Frame frame (readings m) ∧
      (⟨r+1,X,a.teamTotals⟩ : TeamBudget.Layout).Fields frame (readings m) := by
  intro frame l t
  obtain ⟨image,loaded,_,claimed,chosen,_,_⟩ := decoded
  change readings m = powerHeaderImage a f.dst (readings selected) at image
  have atBoot := pins.powerHeader a image base extent
  have order := label_arena_order a
  have source := a.source_order
  have apart := a.separated
  have group : a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase := ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have numeric (k v : ℕ) (hk : a.operand k = some v) (hv : v ≤ a.stop) : readings m (frame+k) = v :=
    atBoot.arenaOperand a old fresh profile gates outputs width off ell hk (hv.trans_lt high)
  have pubBase := numeric 48 a.publicBase rfl (by omega)
  have demand := numeric 51 a.demands rfl (by omega)
  have alphabet := numeric 56 a.alphabet rfl (by omega)
  have weights := numeric 75 a.groupWeights rfl (by omega)
  have totals := numeric 76 a.teamTotals rfl (by omega)
  have owners := numeric 77 a.ownerBase rfl (by omega)
  have size : readings m (frame+11) = a.cells := by
    rw [image]
    unfold powerHeaderImage
    rw [headerImage_outside _ _ _ _ _ _ (.inl (show frame+11 < a.header.header by dsimp only [frame]; omega))]
    simp only [CubePowers.image,show ¬ a.powerBase ≤ frame+11 by dsimp only [frame]; omega,false_and,ite_false]
    exact count
  have num := numeric 74 a.header.d rfl (by have := source.2.2; omega)
  have rows : readings m (a.header.header+6) = a.header.volume a.n (selectorWidth a.n a.K a.h) := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ (by decide) (by decide)]
    rfl
  have nr : readings m (frame+1) = r+1 := atBoot.teams.trans teams
  exact ⟨⟨loaded.d,loaded.axes,loaded.header,weights,size,pubBase,demand,loaded.power,alphabet,
    loaded.bc,chosen,claimed,rows,loaded.blocks,loaded.powers _ (Nat.le_of_lt_succ axis)⟩,
    ⟨nr,num,weights,totals,owners⟩,⟨nr,(atBoot.budgetWord a old fresh profile gates outputs width off ell).trans budget,totals⟩⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end
