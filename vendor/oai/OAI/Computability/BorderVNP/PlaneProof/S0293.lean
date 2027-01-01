module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0281
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0278
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0093
public import OAI.Computability.BorderVNP.PlaneProof.S0276
public import OAI.Computability.BorderVNP.PlaneProof.S0235
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0273

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedLayerInputs

/-! # Reading old and successor incidence data for a shortening epoch

Two address scans and two batched site lookups are shared by every inherited
endpoint row. The band table is the public clipped-interval circuit. No query
inspects any one-copy private factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]

/-- All previously computed incidence and extent columns shared in this sparse pass. -/
abbrev Table (σ : Type*) (s old np seeds w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s old np s × Fin w) ⊕
    ((CellAddressViews.View (siteCapacity e s seeds) (edgeCapacity e old seeds) np (siteCapacity e s seeds) × Fin w) ⊕
     (((Fin old × Band D) × CutCircuit.Result × Fin w) ⊕ ((End old np × Fin w) ⊕ (End old np × Fin w)))))

variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)

/-- One batched lookup for all cable ends and ports, using the stable old site-name table. -/
noncomputable def prefixFrame (field : Fin s → Fin w → σ) : Frame σ (End old np × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (End old np)) oldF.sites (fun v j => .input (field v j))
    (fun u j => .input (oldF.ptr u j))

/-- Exact extent or private width of the site named by a real endpoint. -/
theorem prefix_value (field : Fin s → Fin w → σ) (x : σ → Bool) (v : Fin s) (u : End old np)
    (h : value (x ∘ oldF.ptr u) = (oldF.sites v).val) :
    value (fun j => (prefixFrame oldF field).eval x (u,j)) = value (x ∘ field v) :=
  PackedLookup.lookup_value _ _ _ _ x u v h

/-- Preserve the upstream raw pins, and compute the singleton-cell starts and both site prefixes. -/
noncomputable def table : Frame σ (Table e σ s old np seeds w) :=
  (parallelFrame (Views.frame oldF) (parallelFrame (Views.frame newF)
    (parallelFrame cut (parallelFrame (prefixFrame oldF work) (prefixFrame oldF extent))))).withInput

/-- Size is additive in the actual two scans, two lookups and the one clip pass. -/
theorem table_size : (table e oldF newF cut work extent).size =
    (Views.frame oldF).size + ((Views.frame newF).size + (cut.size + ((prefixFrame oldF work).size +
      (prefixFrame oldF extent).size))) := by simp [table]

variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)

/-- Concrete wire names in the joined old/new address and clipped-interval table. -/
def tableFields : Fields (old := old) (np := np) (seeds := seeds) (d := d) (w := w) e (Table e σ s old np seeds w) where
  occupied i := .inl (occupied i)
  portUsed := portUsed
  successor i := .inl (successor i)
  pointer u j := .inl (oldF.ptr u j)
  oldView u j := .inr (.inl (.inl u,j))
  newView u j := .inr (.inr (.inl (.inl u,j)))
  cut r a j := .inr (.inr (.inr (.inl (r,a,j))))
  portWidth p j := .inl (oldF.portWidth p j)
  work u j := .inr (.inr (.inr (.inr (.inl (u,j)))))
  extent u j := .inr (.inr (.inr (.inr (.inr (u,j)))))

/-- Executable inherited operand frame assembled on the same branch's old and sewn directories. -/
noncomputable def inputs : Frame σ (Row old D np × Column d w) :=
  (source e (tableFields e oldF occupied portUsed successor)).subst (table e oldF newF cut work extent)

/-- The public two-epoch reader charges every shared lookup and scan once. -/
theorem inputs_size : (inputs e oldF newF cut work extent occupied portUsed successor).size ≤
    (table e oldF newF cut work extent).size + Fintype.card (Row old D np)*(1+d+6*w)*(30*d+16) := by
  simpa only [inputs,Frame.subst_size] using Nat.add_le_add_left
    (source_size e (tableFields e oldF occupied portUsed successor)) (table e oldF newF cut work extent).size

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedFlatValue

/-! # Retaining the final site programs at flat copy-and-port labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Adaptive

variable {k D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {R : Type*} (b : ℕ)
    [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R) (rows : p.layout.Edge ↪ Fin M)
    (portID : Port k P b ↪ Fin np) (v : p.layout.Site)

private abbrev L := (flattenPack b p).layout

private theorem flatWireOrd (c : Incident p.layout v) (j : Fin (p.layout.width c.val)) :
    sourceOrder (L b p) rows (Flat.portRows b portID) v (.inl ⟨c,j⟩) =
      Fin.cast (Flat.incoming_eq b p v).symm (sourceOrder p.layout rows portID v (.inl ⟨c,j⟩)) := by
  apply Fin.ext
  exact (wireOrdinal (L b p) _ _ _ c j).trans
    ((congrArg (·+j.val) (Flat.wireStart_eq b p rows portID v c)).trans (wireOrdinal p.layout _ _ _ c j).symm)

private theorem flatPortOrd (u : Attached p.layout v) (j : Fin (width bits k b u.val)) :
    sourceOrder (L b p) rows (Flat.portRows b portID) v (.inr ⟨Flat.attached b p v u,Fin.cast (width_portEquiv bits k b u.val) j⟩) =
      Fin.cast (Flat.incoming_eq b p v).symm (sourceOrder p.layout rows portID v (.inr ⟨u,j⟩)) := by
  apply Fin.ext
  exact (portOrdinal (L b p) _ _ _ (Flat.attached b p v u) _).trans
    ((congrArg (·+j.val) (Flat.portStart_eq b p rows portID v u)).trans (portOrdinal p.layout _ _ _ u j).symm)

/-- The final port relabeling reads the full nested input vector, including every exterior lane. -/
theorem flat_inputWords (z : ∀ c : Incident p.layout v, Fin (p.layout.width c.val) → Bool)
    (x : ∀ u : Attached (L b p) v, Fin (bits u.val.2) → Bool) (j : Fin (incoming p.layout v)) :
    inputWords (L b p) rows (Flat.portRows b portID) v z x (Fin.cast (Flat.incoming_eq b p v).symm j) =
      inputWords p.layout rows portID v z (fun u t => x (Flat.attached b p v u) (Fin.cast (width_portEquiv bits k b u.val) t)) j := by
  obtain ⟨t,rfl⟩ := (sourceOrder p.layout rows portID v).surjective j
  rcases t with ⟨c,j⟩ | ⟨u,j⟩
  · rw [←flatWireOrd]
    exact (inputWords_wire (L b p) _ _ _ z x c j).trans (inputWords_wire p.layout rows portID v z _ c j).symm
  · rw [←flatPortOrd]
    exact (inputWords_port (L b p) _ _ _ z x _ _).trans (inputWords_port p.layout rows portID v z
      (fun u t => x (Flat.attached b p v u) (Fin.cast (width_portEquiv bits k b u.val) t)) u j).symm

/-- The last epoch's program realizes its table on the actual flat copy ports. -/
theorem Site.Models.flattenPack [AddCommMonoid R] (s : Site) (hsize : s.incoming = Inherited.incoming p.layout v)
    (weight : List (Bool × Option ℕ) → R) (models : s.Models p.layout rows portID v hsize weight p.table) :
    let flat := Adaptive.flattenPack b p
    s.Models flat.layout rows (Flat.portRows b portID) v
      (hsize.trans (Flat.incoming_eq b p v).symm) weight flat.table := by
  dsimp only
  intro z x
  have hbits (j : Fin s.incoming) := flat_inputWords b p rows portID v z x (Fin.cast hsize j)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryNative

/-! # Physical geometry reconstruction for the typed packet source layout

One evaluation from the striped geometry tape constructs both arrays. Each cell's
natural words and its chunk table have actual absolute RAM addresses obtained from
its two fixed marker pairs. The validity input and accepted trace are the original
geometry frame's, and the cost counts both sorts and every addressed output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C p d k w u M : ℕ}

/-- Rank, source data, descriptor data, and lengths of the geometry output in one
team's true RAM. All word fields include their actual current owner key. -/
structure Buffers (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (dest H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (arg : E → ℕ) (mem : ℕ → ℕ) (π : Equiv.Perm (Fin (2^p))) : Prop where
  /-- The forward permutation preserves stable source order. -/
  sorted : Monotone fun i => 2*Markers.key (fun z : Fin D.words.length => D.words[z.val].1)
    (Markers.row C D.words.length (π i).val)*2^p+(π i).val
  /-- Inverse positions used by the private chunk address encoder. -/
  positions : ∀ i, mem (dest+(2^p+i.val)) = (π.symm i).val
  /-- The sorted natural-word stream before private strings are inserted. -/
  publicWords : ∀ c, let range := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let words := (CellSparse.Packet.Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c)
      (D.reports c)).flatMap CellSparse.Packet.Source.Part.publicBuffer
    range.2 = words.length ∧ WordsAt mem range.1 words
  /-- Actual ordered three-word chunk records; the final reservations are present. -/
  chunks : ∀ c, let range := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let selected := ((List.finRange M).filter fun i => decide (own i=c)).map refs
    let rows := selected.flatMap (Reference.values fit dest H (Sum.elim arg (fun j => (π.symm j).val)))
    range.2 = 3*selected.length ∧ WordsAt mem range.1 rows

omit [Fintype E] in
private theorem values_length {N : ℕ} (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (op : E ⊕ Fin (2^p) → ℕ) (xs : List (Reference N E)) :
    (xs.flatMap (Reference.values fit dest H op)).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Reference.values]; omega

set_option maxRecDepth 5000 in
/-- Execute the shared public frame with the concrete marker and descriptor wiring.
The source hypotheses refer only to the individual upstream geometry pins. In
particular the team starts without either completed packet-source RAM array. -/
theorem execute_buffers (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (upstream : Frame σ (Pins D.words.length M k w E)) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) :
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let srcFrame := source C p d upstream
    let expressions := expression C d fit l.dest H refs
    let t := compile (joint srcFrame expressions) pins
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    upstream.eval input (.inr (.inr (.inr ()))) = true →
    (∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inl j))) = D.words[i.val].1.val) →
    (∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inr j))) = D.words[i.val].2) →
    (∀ i : Fin M, value (fun j => upstream.eval input (.inr (.inl (i,j)))) = (own i).val) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Buffers D fit space l.dest H refs own
        (fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro input srcFrame expressions t layout physical accepted pw words pr
  let up := srcFrame.eval input
  let raw := fun i => up (.inl i)
  let owner := fun i : Fin D.words.length => D.words[i.val].1
  let down := fun q : Fin (coords M).length => own ((coords M)[q.val]).1
  let arg := fun e => value (fun j => upstream.eval input (.inr (.inr (.inl (e,j)))))
  obtain ⟨pkey,pword,dkey,rest⟩ := source_values (p := p) (d := d) upstream input owner own keysFit pw pr
  have hp : 2^p ≤ 2^w := by omega
  have valid : up (.inr (.inr (.inr ()))) = true := (rest _).trans accepted
  have safe (π : Equiv.Perm (Fin (2^p))) (i : Fin (2^d)) := expression_fits fit l.dest H refs up π i sourceFit header one
  obtain ⟨es,z,mz,π,run,ticks,rank,pos,pu,de,unique⟩ := execute_directory srcFrame expressions
    pub mac s m f a L P l base start src pins x frameFits stripeFits hp hd layout physical valid safe
  have pk : Stable.key raw = fun i => Markers.key owner (Markers.row C D.words.length i.val) := funext pkey
  have pv : Stable.weight raw = fun i => Markers.word (fun j : Fin D.words.length => D.words[j.val].2)
      (Markers.row C D.words.length i.val) := funext fun i => (pword i).trans
        (congrArg (fun g => Markers.word g (Markers.row C D.words.length i.val)) (funext words))
  have dk : (fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))) =
      fun i => Markers.key down (Markers.row C (coords M).length i.val) := funext dkey
  change Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) at rank
  rw [pk] at rank
  have op : operands up π = Sum.elim arg (fun j => (π.symm j).val) := by
    funext e
    cases e with
    | inl a => exact congrArg value (funext fun j => rest (.inl (a,j)))
    | inr j => rfl
  refine ⟨es,z,mz,π,run,ticks,⟨rank,pos,?_,?_⟩,unique⟩
  · intro c
    have same : Stable.key raw (Markers.start fit c) = Stable.key raw (Markers.stop fit c) := by rw [pk]; simp [Markers.key]
    obtain ⟨size,stored⟩ := pu _ _ same
    change WordsAt (readings mz) _ ((inside (Stable.key raw) _ _).map (Stable.weight raw)) at stored
    change _ = (inside (Stable.key raw) _ _).length at size
    rw [pk,pv,publicArray] at stored
    rw [pk] at size
    have len := congrArg List.length (publicArray D fit c)
    simp only [List.length_map] at len
    exact ⟨size.trans len,stored⟩
  · intro c
    let K := fun i : Fin (2^d) => value (fun j => up (.inr (.inl (i,j))))
    let A := Markers.start space c
    let B := Markers.stop space c
    change K = _ at dk
    have same : K A = K B := by rw [dk]; simp [A,B,Markers.key]
    obtain ⟨size,stored⟩ := de A B same
    change WordsAt (readings mz) _ ((inside K A B).map (fun i => (expressions i).eval (operands up π))) at stored
    change _ = (inside K A B).length at size
    rw [dk,op] at stored
    have selected := descriptorSection fit space l.dest H own refs c (Sum.elim arg (fun j => (π.symm j).val))
    rw [selected] at stored
    rw [dk] at size
    have len := congrArg List.length selected
    simp only [List.length_map,values_length] at len
    exact ⟨by simpa only [List.length_map] using size.trans len,stored⟩

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryGateBudget

/-! # Gate charges of both public sparse word and descriptor sorts

The complete assembler has near-linear cost in the number of live public words,
chunk slots and site records, up to the logarithmic word and sorting widths.
The bounds do not depend on private body lengths, multiplicities or field values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort Packing.Word
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

namespace LiveWords

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0278 (counts scalar prepare emit ownerBit atomBit)

/-- Gate overhead of one batched histogram, including its padding and return sort. -/
def histogramBudget (s C k w : ℕ) :=
  let b := Nat.clog 2 (s+C)
  2^b * ((k+1+w) + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+16*w+33) + b^2*(24*(w+b)+1))

private theorem counts_size {E : Type*} [Fintype E] {s C k w : ℕ} (n : Fin s → ℕ) :
    (counts s C k w E n).size ≤ histogramBudget s C k w := by
  have h := queries_size (layout (Fin s) (Fin C)) (fun j i => (StatementCircuit.Expr.input (.inl (j,i)) : Expr (Input s k w E)))
    (fun j => scalar w (n j)) (fun c => scalar k c.val) 1 le_rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [counts,histogramBudget,Fintype.card_fin,mul_one] using h

/-- The upstream geometry gates run once, both weighted cell counts use sparse
histograms, and all public word and owner pins are emitted with one gate per bit. -/
theorem frame_size {σ E : Type*} [Fintype σ] [Fintype E] {s C k w N M : ℕ}
    (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) :
    (frame up boxes rows data chunk).size ≤ up.size + 2*histogramBudget s C k w +
      N*(k+w) + M*k + Fintype.card E*w + 1 := by
  have hb := counts_size (E := E) (C := C) (k := k) (w := w) boxes
  have hr := counts_size (E := E) (C := C) (k := k) (w := w) rows
  have h (i : Schema.Pins N M k w E) : (emit data chunk i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | ⟨i,j⟩ | ⟨e,j⟩ | u
    · cases h : (data i).1 <;> simp [emit,ownerBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · cases h : (data i).2 <;> simp [emit,atomBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · cases h : chunk i <;> simp [emit,ownerBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · rfl
    · rfl
  have st := Frame.step_size_le (prepare boxes rows C k w E) (emit data chunk) 1 h
  simp only [prepare,Frame.withInput_size,Crossing.parallelFrame_size,Schema.Pins,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one] at st
  simp only [frame,Frame.subst_size]
  exact (Nat.add_le_add_left st _).trans (by omega)

end LiveWords

namespace Schema

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0269 (field keyPin valuePin)

/-- Inserting real markers and padding, expanding owner keys over triples and
retaining the operand bank all cost one gate per emitted input bit. -/
theorem source_size {σ E : Type*} [Fintype σ] [Fintype E] {N M k w : ℕ} (C p d : ℕ)
    (upstream : Frame σ (Pins N M k w E)) :
    (source C p d upstream).size ≤ upstream.size + 2^p*(k+w) + 2^d*k + Fintype.card E*w+1 := by
  have h (i : Columns p d k w E) : (field C N M p d k w E i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | ⟨i,j⟩ | ⟨e,j⟩ | u
    · cases he : Markers.row C N i.val <;> simp [field,keyPin,he,StatementCircuit.Expr.size]
    · cases he : Markers.row C N i.val <;> simp [field,valuePin,he,StatementCircuit.Expr.size]
    · cases he : Markers.row C (coords M).length i.val <;> simp [field,keyPin,he,StatementCircuit.Expr.size]
    · rfl
    · rfl
  have h := Frame.step_size_le upstream (field C N M p d k w E) 1 h
  simp only [Columns,Stable.Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    mul_one] at h
  exact h.trans_eq (by omega)

/-- The inclusive span uses a subtraction and an addition. Other descriptor
fields use fewer expression nodes, even for a private box. -/
theorem expression_nodes_le {C N M p : ℕ} {E : Type*} (d : ℕ) (fit : C+N+C ≤ 2^p)
    (dest H : ℕ) (ref : Fin M → Reference N E) (i : Fin (2^d)) :
    (expression C d fit dest H ref i).nodes ≤ 5 := by
  unfold expression
  cases Markers.row C (coords M).length i.val with
  | data z =>
    let r := (coords M)[z.val]
    change ((ref r.1).fields fit dest H r.2).nodes ≤ 5
    rcases r with ⟨t,j⟩
    cases he : ref t <;> fin_cases j <;> norm_num [Reference.fields,publicDescriptor,privateDescriptor,
      addressExpr,extentExpr,WidthExpr.nodes]
  | _ => exact (by decide : 1 ≤ 5)

/-- Full sorter and three-word descriptor arithmetic after the sparse live word
pins. Both Batcher circuits retain the same upstream frame by fanout. -/
theorem joint_budget {σ E : Type*} [Fintype σ] [Fintype E] {C N M k w p d : ℕ}
    (upstream : Frame σ (Pins N M k w E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (ref : Fin M → Reference N E) :
    (joint (source C p d upstream) (expression C d fit dest H ref)).size ≤
      upstream.size + 2^p*(k+w) + 2^d*k + Fintype.card E*w + 1 +
      (sortedFrame p k w).size + (sortedFrame d k w).size + 1 + 5*2^d*(100*(w+1)^2) := by
  have h := joint_size (source C p d upstream) (expression C d fit dest H ref)
  have hs := source_size C p d upstream
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun i _ => expression_nodes_le d fit dest H ref i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  change (∑ i, (expression C d fit dest H ref i).nodes) ≤ 2^d*5 at hn
  rw [Nat.mul_comm (2^d) 5] at hn
  exact h.trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hn))

end Schema
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingCost

/-! # Sparse public cost of all routing, placement, and owned-cell output wires

The three batched table operations and their sorts use the sparse physical row
capacities. The extra cost is linear in that capacity, times a cubic polynomial
in the pointer and word lengths. No bit-expanded cable directory is scanned.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews GeometryFrameEncoding VPVNP.VerifierNetwork
open scoped Classical

variable {s m n C d k w J A o L R : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private theorem lookup_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+1+y)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+16*y+33)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+1+L)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+16*L+33)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

private theorem sort_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+y)*(30*x+8)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+40*y+63)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+L)*(30*L+8)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+40*L+63)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

private theorem padded {x : ℕ} (h : x ≤ R) (pos : 0 < R) : 2^(Nat.clog 2 x) ≤ 2*R := by
  by_cases hx : x=0
  · subst x; simp; omega
  · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero hx)).le.trans (by omega)

set_option maxHeartbeats 500000 in
/-- Explicit joint bound for the real output frame, including extra original-box
and cell marker rows. R bounds the sum of static site, edge, cell, port and original
row capacities; L bounds the largest word width and the binary sorting logarithm. -/
theorem full_size_le (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    (full F hk old ports (withPrivateViews F old rest)).size ≤ rest.size + 15000*R*(L+1)^3 := by
  obtain ⟨hd,hk',hw,log⟩ := widths
  let unit := R*(L+1)^3
  have baseRows : 1+(((m+C)+(s+C))+(((m+m)+n)+C))+J+A ≤ R := rows
  have p : 0 < R := by omega
  have lrows : s+(m+m+n) ≤ R := by omega
  have arows : CellAddressCircuit.count s m n C ≤ R := by omega
  have qrows : C+(m+m+n) ≤ R := by omega
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans log
  have label : labelBound s m n d k ≤ 1000*unit := by
    unfold labelBound
    exact (Nat.mul_le_mul (padded lrows p) (lookup_poly hd hk' (logBound _ lrows))).trans (by dsimp [unit]; ring_nf; rfl)
  have address : gateBound s m n C d k w ≤ 2001*unit := by
    have part := Nat.mul_le_mul (padded arows p) (sort_poly hk' hw (logBound _ arows))
    have part' : 2*R*(500*(L+1)^3) = 1000*unit := by unfold unit; ring
    have up : 1 ≤ unit := Nat.mul_pos p (by positivity : 0 < (L+1)^3)
    dsimp only [gateBound]
    rw [part'] at part
    omega
  have source := CellAddressViews.frame_size F
  simp only [View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at source
  have viewRows : m+m+n+(s+3*C) ≤ R := by omega
  have poly₁ : w*(60*k+16) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 60*k+16 ≤ 60*L+16)).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have viewCost := Nat.mul_le_mul viewRows poly₁
  have scale (c : ℕ) : R*(c*(L+1)^3) = c*unit := by unfold unit; ring
  rw [scale] at viewCost
  have src : (CellAddressViews.frame F).size ≤ 3101*unit := by
    rw [Nat.mul_assoc (m+m+n+(s+3*C))] at source
    omega
  have lab := (labels_size F).trans label
  have off := SuppliedOffsets.frame_size F
  have qt := Nat.mul_le_mul (padded qrows p) (lookup_poly hk' hw (logBound _ qrows))
  have qr : 2*R*(500*(L+1)^3) = 1000*unit := by unfold unit; ring
  rw [qr] at qt
  have sub : w*(100*(w+1)) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 100*(w+1) ≤ 100*(L+1))).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have qc := Nat.mul_le_mul (show m+m+n+C ≤ R by omega) sub
  rw [scale] at qc
  have offsets : (SuppliedOffsets.frame F).size ≤ 5201*unit := by
    dsimp only at off
    rw [Nat.mul_assoc (m+m+n+C)] at off
    omega
  have ft := tail_size F hk old ports
  have tw : count m C J A ≤ 2*R := by unfold count; omega
  have oneWord : w ≤ (L+1)^3 := by nlinarith only [hw,Nat.zero_le (L^2),Nat.zero_le (L^3)]
  have bits := Nat.mul_le_mul tw oneWord
  have two : 2*R*(L+1)^3 = 2*unit := by unfold unit; ring
  rw [two] at bits
  have cb := CableTriples.frame_size F hk (le_refl w)
  have cm : m*3 ≤ R := by omega
  have per : w*(30*k+30*w+11) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 30*k+30*w+11 ≤ 60*L+11)).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have cc := Nat.mul_le_mul cm per
  rw [scale] at cc
  rw [Nat.mul_assoc (m*3)] at cb
  simp only [full,withPrivateViews,GeometryOutput.prepend_size,privateViews_size]
  rw [show 15000*R*(L+1)^3 = 15000*unit by unfold unit; ring]
  omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingPrefix

/-! # Executing the private-prefix pass on the emitted geometry words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (original : Fin J → N.Site) (live : Fin A → P)

private theorem prefix_le (owners : ℕ → ℕ) (desc i c : ℕ) : PrivatePlacement.prefixCounts owners desc i c ≤ i*desc := by
  unfold PrivatePlacement.prefixCounts
  calc
    _ ≤ ∑ _j ∈ Finset.range i, desc := Finset.sum_le_sum fun j _ => by split <;> omega
    _ = i*desc := by simp

include net code fit

/-- Numerical address room and the real emitted owners/counts imply every bounded-word
premise of the native placement loop. -/
theorem Image.privateFit {W : ℕ} (head origin desc gap : ℕ) (before : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (headRoom : head+92 < 2^W) (control : before (head+92)+8 < 2^W)
    (arrayRoom : (bases origin m C J).livePairs < 2^W)
    (bankRoom : ∀ c, suppliedSize N cell c+gap+J*desc < 2^W) :
    (privateLayout head origin m C J desc gap).Fits W before := by
  let b := bases origin m C J
  let l := privateLayout head origin m C J desc gap
  have h := img.placed N cell aux siteID edgeID portID F net code fit original live origin before
  have owner (i : Fin J) : l.owner before i = (cell (original i)).val := by
    simpa only [l,privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val] using
      congrArg Prod.fst (h.1 i)
  constructor
  case frame => exact headRoom
  case control => exact control
  case owners => intro i hi; rw [owner ⟨i,hi⟩]; exact Fin.isLt _
  case values =>
    intro i hi
    let p : Fin J := ⟨i,hi⟩
    let c := cell (original p)
    have a := owner p
    have total := h.2.1 c
    have initial : l.supplied = b.supplied := by dsimp [l,b,privateLayout,bases,PrivatePlacement.Layout.supplied]; omega
    have charge := bankRoom c
    have one := prefix_le (l.owner before) desc i c.val
    have bound := Nat.mul_le_mul_right desc (show i+1 ≤ J from hi)
    rw [Nat.add_mul,Nat.one_mul] at bound
    change before (l.supplied+l.owner before i)+gap+PrivatePlacement.prefixCounts (l.owner before) desc i (l.owner before i) < 2^W ∧
      PrivatePlacement.prefixCounts (l.owner before) desc i (l.owner before i)+desc < 2^W
    change l.owner before i = c.val at a
    rw [a,initial,total]
    omega
  all_goals dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at *
  all_goals omega

/-- Start at the real reconstructed word memory. The fixed prefix program returns
the true per-cell description placement with its linear tick charge. -/
theorem Image.private_run {W : ℕ} (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
    (s₀ : Bank W) (mz : Memory W) (origin desc gap : ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin (readings mz))
    (header : Header (pub 0).val origin m C J (readings mz))
    (entries : readings mz ((pub 0).val+66) = J) (descField : readings mz ((pub 0).val+69) = desc)
    (gapField : readings mz (readings mz ((pub 0).val+92)+8) = gap)
    (headRoom : (pub 0).val+92 < 2^W) (control : readings mz ((pub 0).val+92)+8 < 2^W)
    (arrayRoom : (bases origin m C J).livePairs < 2^W)
    (bankRoom : ∀ c, suppliedSize N cell c+gap+J*desc < 2^W) :
    let l := privateLayout (pub 0).val origin m C J desc gap
    BoundedRun pub mac PrivatePlacement.program s₀ mz (PrivatePlacement.setup.slots+(J*15+1))
      (fun z => l.Image (readings mz) J z.mem) := by
  intro l
  apply PrivatePlacement.run_program pub mac l s₀ mz
    (img.privateFit N cell aux siteID edgeID portID F net code fit original live (pub 0).val origin desc gap
      (readings mz) headRoom control arrayRoom bankRoom) rfl (privateFields header entries descField gapField)
  intro c hc
  simpa only [l,privateLayout,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using
    img.counterAt ⟨c,hc⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalCellOrdinals

/-! # Numbering the actual final cells from the returned integral site routes

A fixed public table numbers the finite product cover. Each site submits its
returned quaternion residue as a sparse lookup key. There is one table row per
actual product tile, including tiles with no final sites. No rectangular table
over the much larger binary quaternion key space is allocated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D q d V E w C b : ℕ} {I : Type} [Fintype I] (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (fit : C ≤ 2^b)

private def query {Move : Type*} (v : Fin V) (j : Fin (keyWidth q (d+1))) :
    Expr (RouteRows.Pins Move q (d+1) V E w) :=
  .input (.inr (.inr (.inl (v,(keySlots q (d+1)).symm j))))

/-- The public owner table is indexed by the encoded residue, with its real
finite cell ordinal as payload. -/
noncomputable def frame (Move : Type*) [Fintype Move] :
    Frame (RouteRows.Pins Move q (d+1) V E w) (Fin V × Fin b) :=
  PackedLookup.lookup (layout (Fin q → Deck (d+1)) (Fin V)) (productKey q (d+1))
    (fun a => fixed ((number (a ∘ enum.symm)).castLE fit)) query

variable {P K : Type*} {bits : P → ℕ} (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L)
    {S : Shape} (rows : Rows S N.layout) (dummy : Fin S.edges → N.layout.Site)
    (x : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w → Bool)
    (ready : RouteRows.Ready enum N r rows dummy x)

include ready in
/-- Site ownership is the public ordinal of the original terminal integral route
reduced modulo its actual final cover level. -/
theorem owner_value (v : N.layout.Site) :
    value (fun j => (frame enum number fit (allowedMoves I L)).eval x (rows.site v,j)) =
      (number (reduceMove d (r.origin v))).val := by
  let tile : Fin q → Deck (d+1) := fun i => r.origin v (enum i)
  have key : wordValue x (query (rows.site v)) = (productKey q (d+1) tile).val := by
    change value (fun j => x (.inr (.inr (.inl (rows.site v,(keySlots q (d+1)).symm j))))) = _
    have encoded : (fun j => x (.inr (.inr (.inl (rows.site v,(keySlots q (d+1)).symm j))))) =
        keyWord q (d+1) tile := funext fun j => ready.origins v _
    rw [encoded]
    rfl
  have chosen := PackedLookup.lookup_value (layout (Fin q → Deck (d+1)) (Fin S.sites))
    (productKey q (d+1)) (fun a => fixed ((number (a ∘ enum.symm)).castLE fit)) query x
    (rows.site v) tile key
  have canonical : tile ∘ enum.symm = reduceMove d (r.origin v) := by
    funext i
    simp [tile,reduceMove]
  simpa only [frame,fixed_value,canonical,Fin.val_castLE] using chosen

omit [Fintype I] in
/-- The lookup cost depends on the cell and site counts, plus their binary sort
and encoding widths. -/
theorem frame_size (Move : Type*) [Fintype Move] :
    let h := Nat.clog 2 (C+V)
    let k := keyWidth q (d+1)
    (frame (V:=V) (E:=E) (w:=w) enum number fit Move).size ≤
      2^h*((k+1+b)+((b+h)+1+k)+h^2*(24*((b+h)+1+k)+1)+b*(60*k+16*b+33)+h^2*(24*(b+h)+1)) := by
  have equivalent : (Fin q → Deck (d+1)) ≃ Fin C := (Equiv.arrowCongr enum (Equiv.refl _)).trans number
  have card := Fintype.card_congr equivalent
  rw [Fintype.card_fin] at card
  have bounds := queries_size (layout (Fin q → Deck (d+1)) (Fin V)) (fun z => fixed (productKey q (d+1) z))
    (fun z => fixed ((number (z ∘ enum.symm)).castLE fit)) (query (Move:=Move) (E:=E) (w:=w)) 1
    (by decide) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [frame,PackedLookup.lookup,Nat.mul_one,card,Fintype.card_fin] using bounds

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingOwnedArrays

/-! # Native original-box and owned-cell operands following the live placement rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressPhysical CellAddresses GeometryFrameEncoding
open VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA DiagonalResidueRAM ParseBatchSort

variable {D s m n C d k w J A o W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net fit

/-- Every appended field occupies the address read by the original-box and owned-cell
native row producers. The output hypothesis is the remaining word array from export_runs. -/
theorem owned_words (old : Fin J → N.Site) (rest : Frame σ (Outputs o w)) (origin : ℕ) (mz : Memory W)
    (width : w ≤ W) (out : ∀ i : Fin ((C+(J+C))+o), mz (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j)))) :
    let first := (bases origin m C J).livePairs+2*A
    (∀ c : Fin C, readings mz (first+c.val) = guessedSize N cell c+siteSize N cell c aux) ∧
    (∀ i : Fin J, readings mz (first+C+i.val) = siteBase N cell (cell (old i)) siteID aux ⟨old i,rfl⟩) ∧
      ∀ c : Fin C, readings mz (first+C+J+c.val) = guessedSize N cell c := by
  intro first
  have val (i : Fin (C+(J+C))) : readings mz (first+i.val) =
      value (fun j => (privateViews F (siteID ∘ old)).eval x (i,j)) := by
    have raw := out (i.castAdd o)
    simp only [withPrivateViews,GeometryOutput.prepend_first,Fin.val_castAdd] at raw
    have exactWord := (congrArg Fin.val raw).trans
      (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width)))
    change (mz (first+i.val)).val = _
    have start : first = origin+m*3+count m C J A := by dsimp [first,bases,count]; omega
    rwa [start]
  refine ⟨fun c => ?_,fun i => ?_,fun c => ?_⟩
  · exact (val (c.castAdd (J+C))).trans (privateViews_wires F N cell aux siteID edgeID portID net fit _ c)
  · simpa only [Fin.val_natAdd,Fin.val_castAdd,Nat.add_assoc] using
      (val (Fin.natAdd C (i.castAdd C))).trans (privateViews_site F N cell aux siteID edgeID portID net fit old i)
  · simpa only [Fin.val_natAdd,Nat.add_assoc] using
      (val (Fin.natAdd C (Fin.natAdd J c))).trans (privateViews_internal F N cell aux siteID edgeID portID net fit _ c)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataReceipt

/-! # Actual receipts from local copies and checked remote data transfers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open CellSparse.Packet.Source (Receipt)
open Packing.Directory (Row)

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0232 (sender_regs receiver_regs)

/-- An actual returning native relay test implies all its physical comparisons at
their addressed positions in the initialized processor tapes. -/
theorem TransferBank.checked_of_return {v : Fin (R+1)} (V : TransferBank G pin ext L.width w L.header v)
    (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (l : TableLayout) (row : ℕ → TableRow) (teams : l.teams = R+1)
    (widths : L.width = fun a b => l.widthMatrix row (a.cast teams.symm) (b.cast teams.symm))
    (al : l.Allocated w) (fit : l.RowsFit w row) (base : (V.pub 0).val = l.frame)
    (fields : l.frameFields (readings V.mem))
    (sizes : ∀ i < l.teams^2, readings V.mem (l.widths+i) = l.pairWidth row l.count i)
    (space : RelayRooms w l.teams (fun x y => l.partnerLength row x v.val y)
      (readings V.pub) (readings V.mem) v.val)
    {es final mt} (returning : Runs V.pub macros checkRelays s V.mem es final mt)
    (u : Fin (R+1)) (p : Hop L.three L.width u v) :
    RelayWordAgrees (readings V.pub) (readings V.mem) u v p.1 (p.2.val / (R+1-2)) :=
  (V.relay_hop_iff hw p).mpr (((V.native_relays hw macros s l row teams widths al fit base fields sizes space).sound
    returning).1 u p)

/-- On distinct endpoints the data sender selects the comparison handler. -/
private theorem sendingData {r : Range w} (hw : 0 < w) (tag : r.kind = 1) (hd : r.teamA ≠ r.teamB) :
    r.selected r.teamA = some (some .sendData) := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  simp [Range.selected,Range.bank,decision,Decision.role,tag,one,hd]

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- Every populated data bit has a real receipt at its allocated consumer address.
The local case copies the protected literal or substitution. The remote case
reconstructs the two native RAM snapshots and uses the checked physical relay.
No equality of the two endpoint values or final destination value is required. -/
theorem receipt_of_placed {cutoff : Fin (R+1) → ℕ} (hw : 0 < w)
    (bank : ∀ u, HistoryBank G pin ext L.width L.header u (H u) (cutoff u))
    (placed : ∀ u, PlacedImage (H u) D pp lp owner origin stride (pins u) (cutoff u))
    (relay : ∀ v, TransferBank G pin ext L.width w L.header v)
    (checked : ∀ u v, ∀ p : Hop L.three L.width u v, RelayWordAgrees (readings (relay v).pub)
      (readings (relay v).mem) u v p.1 (p.2.val/(R+1-2)))
    (ordinal : ℕ → ℕ)
    (ord : ∀ u, ∀ i : Fin (D.directory pp lp).length, ((H u).rows i).ordinal.val = ordinal i.val)
    (span : ∀ u, ∀ i : Fin (D.directory pp lp).length,
      ScheduledRange (G.transferFrame u L.header (bank u).initial.dst) L.width ((H u).rows i))
    (i : Fin (D.directory pp lp).length) (j : Fin (D.directory pp lp)[i.val].width) (u z : Fin (R+1))
    (srcTeam : (D.directory pp lp)[i.val].team = u.val)
    (dstTeam : owner (D.directory pp lp)[i.val].cell = z.val)
    (sourceLow : (D.directory pp lp)[i.val].sourceBase (pins u)+j.val < cutoff u) :
    Receipt (H u) (H z) ((D.directory pp lp)[i.val].sourceBase (pins u)+j.val)
      (D.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  let su := (H u).rows i
  let rz := (H z).rows i
  have sa : su.teamA.val = u.val := ((placed u).sources.team i).trans srcTeam
  have sb : su.teamB.val = z.val := ((placed u).columns.team i).trans dstTeam
  have ra : rz.teamA.val = u.val := ((placed z).sources.team i).trans srcTeam
  have rb : rz.teamB.val = z.val := ((placed z).columns.team i).trans dstTeam
  have own : (H u).team = su.teamA := Fin.ext ((bank u).team.trans sa.symm)
  have dest : (H z).team = rz.teamB := Fin.ext ((bank z).team.trans rb.symm)
  have rowU := i.isLt.trans_le (placed u).count
  have slotU : j.val < su.width.val := ((placed u).columns.width i).symm ▸ j.isLt
  have source : su.source.val = (D.directory pp lp)[i.val].sourceBase (pins u) := (placed u).sources.source i
  have protect : ∀ k ≤ i.val, ((H u).rows k).protectsCell (H u).team (su.source.val+j.val) :=
    fun k hk => (placed u).low k (hk.trans_lt rowU) _ (by rwa [source])
  rw [← source]
  have writing := (placed z).write i j
  change LastWrite _ rz.teamB _ _ (if rz.teamA = rz.teamB then .dataHere else .receiveB) _ _ at writing
  by_cases same : u = z
  · subst z
    have eq : rz.teamA = rz.teamB := Fin.ext (ra.trans rb.symm)
    rw [ite_eq_left eq,← dest] at writing
    exact Receipt.localCopy _ _ _ _ writing (by rw [source]; exact sourceLow.trans_le (placed u).fits) protect
  · have unequal : su.teamA ≠ su.teamB := fun e => same (Fin.ext (sa.symm.trans ((congrArg Fin.val e).trans sb)))
    have different : rz.teamA ≠ rz.teamB := fun e => same (Fin.ext (ra.symm.trans ((congrArg Fin.val e).trans rb)))
    rw [ite_eq_right different,← dest] at writing
    have selected : su.selected (H u).team = some (some .sendData) :=
      own ▸ sendingData hw ((placed u).columns.kind i) unequal
    refine Receipt.relay _ _ _ _ _ rowU slotU selected writing ?_ (fun k hk => protect k hk.le)
    let A := (bank u).before (placed u) rowU.le
    let B := (bank z).bit (placed z) writing.row_lt writing.selected writing.slot_lt.le
    let v := Routing.relay L.three same (su.ordinal.val+j.val)
    have bound := (span u i).demand unequal
    have tA : (⟨su.teamA.val,(span u i).first⟩ : Fin (R+1)) = u := Fin.ext sa
    have tB : (⟨su.teamB.val,(span u i).second⟩ : Fin (R+1)) = z := Fin.ext sb
    change su.ordinal.val+su.width.val ≤ Routing.demand L.width ⟨su.teamA.val,_⟩ ⟨su.teamB.val,_⟩ at bound
    rw [tA,tB] at bound
    have hb : su.ordinal.val+j.val < Routing.demand L.width u z := (Nat.add_lt_add_left slotU _).trans_le bound
    let p : Hop L.three L.width u v := ⟨z,⟨su.ordinal.val+j.val,by simp [v,pairBits,same,hb]⟩⟩
    have fit := slotU.trans su.width.isLt
    have sreg := sender_regs su (H u).team j.val fit
    have rreg := receiver_regs rz (H z).team j.val fit
    have ordEq : su.ordinal.val = rz.ordinal.val := (ord u i).trans (ord z i).symm
    have wire := A.endpoint_eq same B hb (relay v) (checked u v p) 10 9 _ _
      (sreg.1.trans sb) (rreg.1.trans ra) sreg.2 (rreg.2.trans (congrArg (·+j.val) ordEq.symm))
    change (H u).before i.val (endpointNat 10 (bank u).initial.pub (su.bitBank (H u).team j.val) ((H u).before i.val)) =
      bitMemory _ _ _ _ _ _ _ _ (endpointNat 9 (bank z).initial.pub (rz.bitBank (H z).team j.val)
        (bitMemory _ _ _ _ _ _ _ _)) at wire
    rw [(bank u).args,(bank z).args] at wire
    unfold TeamHistory.linkWord
    convert wire using 2
    rw [endpointNat_eq]
    simp only [Range.senderAddress, sreg.1, sreg.2, su]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderKeep

/-! # Physical reader words protected across the signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM TeamContraction.ProcessorSlots

/-- The team selector and the four ordinary operands of the chosen matrix reader. -/
def readerControls : List ℕ := [0,19,28,29,30]

/-- The exact memory reads needed from before subtotal completion, excluding its newly
serialized tally. -/
def ReaderReads (A : StartupArena) (entryWords indexBits w a : ℕ) : Prop :=
  (∃ k ∈ readerControls, a=A.frame+k) ∨ (∃ i < entryWords*w, a=A.dense+i) ∨
  (∃ i < indexBits, a=A.ibase+i) ∨ (∃ i < indexBits, a=A.hbase+i)

/-- On the actual length allocation all four reader ranges end at or before the
first word reserved for subsequent directory and geometry computations. -/
theorem ReaderReads.below {A : StartupArena} {entries pins w x : ℕ}
    (h : ReaderReads A entries pins w x) (packet : entries*w ≤ A.copied) (pin : pins ≤ A.count) :
    x < A.next := by
  rcases h with ⟨k,hk,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  all_goals simp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,
    StartupArena.dense]
  · simp [readerControls] at hk; omega
  all_goals omega

/-- Every other primary field may be changed while these reader words are retained. -/
theorem ReaderReads.ne_field {A : StartupArena} {entries pins w x k : ℕ}
    (h : ReaderReads A entries pins w x) (small : k < 112) (other : k ∉ readerControls) : x ≠ A.frame+k := by
  rcases h with ⟨j,hj,rfl⟩ | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
  · intro eq; exact other ((Nat.add_left_cancel eq) ▸ hj)
  all_goals simp only [StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega

/-- The team selector, reader operands and packed gate advice survive from boot.
The two indexed inputs survive from the actual substituted and live pin snapshot. -/
structure ReaderKept {w : ℕ} (A : StartupArena) (entryWords indexBits : ℕ)
    (boot postPin final : Memory w) : Prop where
  control : ∀ k ∈ readerControls, final (A.frame+k)=boot (A.frame+k)
  dense : ∀ i < entryWords*w, final (A.dense+i)=boot (A.dense+i)
  row : ∀ i < indexBits, final (A.ibase+i)=postPin (A.ibase+i)
  col : ∀ i < indexBits, final (A.hbase+i)=postPin (A.hbase+i)

/-- The team selector tested by the final reader is the team installed by
the boot frame, for every team and every returning run. -/
theorem ReaderKept.teamAt {w entries pins : ℕ} {A : StartupArena} {l : Pins.Layout}
    {pub : Arg → Word w} {boot postPin final : Memory w}
    (kept : ReaderKept A entries pins boot postPin final)
    (head : (pub 0).val=A.frame) (frame : Pins.Frame l (readings pub) (readings boot)) :
    (final (pub 0).val).val=l.team := by
  have retained : final (pub 0).val=boot (pub 0).val := by
    simpa only [head,Nat.add_zero] using kept.control 0 (by decide)
  exact (congrArg Fin.val retained).trans frame.team

/-- A verified RAM update preserving the addressed reads advances the snapshot. -/
theorem ReaderKept.advance {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem before after : Memory w}
    (h : ReaderKept A entries pins boot pinMem before)
    (same : ∀ a, ReaderReads A entries pins w a → after a=before a) :
    ReaderKept A entries pins boot pinMem after := by
  refine ⟨fun k hk => (same _ (Or.inl ⟨k,hk,rfl⟩)).trans (h.control k hk),
    fun i hi => (same _ (Or.inr (Or.inl ⟨i,hi,rfl⟩))).trans (h.dense i hi),
    fun i hi => (same _ (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩)))).trans (h.row i hi),
    fun i hi => (same _ (Or.inr (Or.inr (Or.inr ⟨i,hi,rfl⟩)))).trans (h.col i hi)⟩

/-- The native pin loop stores only in the two high, disjoint input arrays. At its
actual exit both the original gate advice and the four ordinary boot words persist. -/
theorem ReaderKept.of_prepared {w : ℕ} (A : StartupArena) (p : Pins.Layout) (bits : ℕ → Bool)
    (boot : Memory w) (entries pins : ℕ) (packet : entries*w ≤ A.copied)
    (ibase : p.ibase=A.ibase) (hbase : p.hbase=A.hbase) :
    let m := Pins.preparedMemory p bits boot p.count
    ReaderKept A entries pins boot m m := by
  intro m
  have low (x : ℕ) (hx : x<A.ibase) : m x=boot x := by
    apply Pins.preparedMemory_other
    · intro i _; rw [ibase]; omega
    · intro i _ _; rw [hbase]; unfold StartupArena.hbase; omega
  refine ⟨?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro k hk; apply low; simp [readerControls] at hk
    unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
  · intro i hi; apply low; unfold StartupArena.ibase StartupArena.broadcastBase; omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAFiniteScalarPhysical

/-! # The native scalar suffix with the actual finite-field routine installed

The ordinal for each scalar is fixed in the finite control. A cell supplies
only its bit-major digit bank, as physically addressed in the task table.
All extracted private events and their finite-field outputs agree with
the original cell subtotals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM TeamSite FiniteScalarRounds FiniteScalarLibrary

/-- On a well-formed finite-field row the fixed library at slot one has only the
empty successful choice string. Its unique native return is the row's field multiplier. -/
theorem Row.scalar {Q : Type} {m d w fuel : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (r : Row) (c : Index F → Fin d → Bool) (hw : 0 < w) (claims : r.claims=stream F c)
    (clock : 2*d*Fintype.card F < fuel) :
    (∀ bs, TeamSiteEvents.macros (combine F lib) fuel 1 (r.words w) bs =
      if bs.isEmpty then some .plus else none) ∧
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel (r.event w) =
      some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) := by
  constructor
  · intro bs
    rw [Row.words,claims]
    exact macro_one F lib c hw fuel clock bs
  · have oldWords : (r.event w).old=CompactFrame.pack w (stream F c) := congrArg (CompactFrame.pack w) claims
    rw [scalar_return F lib old c hw (r.event w) fuel oldWords clock]
    rfl

/-- The checked digit suffix is physically present whenever the real task's external
bank is the supplied-port prefix followed by that digit bank. -/
theorem Row.source {w : ℕ} (r : Row) (m : Memory w) (bank : r.task.cell.external = r.supplied ++ r.claims)
    (actual : CompactWrite.Source m r.task.cell.externalBase r.task.cell.external) :
    CompactWrite.Source m r.src r.claims := by
  rw [bank] at actual
  intro i hi
  have h := actual (r.supplied.length+i) (by simp;omega)
  simpa only [Row.src,Nat.add_assoc,List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] using h

/-- Every private event of the true scalar-stage chronology receives its original
field product. Retaining the event itself also distinguishes a zero field return
from a failing count validation at the preceding signed cell. -/
theorem field_run {Q : Type} {w m table count calls tails fuel : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (rows : ℕ → Row)
    (d : ℕ → ℕ) (claim : (i : ℕ) → Index F → Fin (d i) → Bool)
    (frame : (pub 0).val+92 < 2^w) (width : (mem ((pub 0).val+30)).val=w)
    (tableWord : (mem ((pub 0).val+89)).val=table) (len : (mem ((pub 0).val+90)).val=count)
    (callWord : (mem ((pub 0).val+14)).val=calls) (control : (mem ((pub 0).val+92)).val+7 < 2^w)
    (tailWord : (mem ((mem ((pub 0).val+92)).val+7)).val=tails) (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written mem rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (streamAt : ∀ i < count, (rows i).claims=stream F (claim i))
    (clock : ∀ i < count, 2*d i*Fintype.card F < fuel) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    ∃ es t, Runs pub mac code s mem es t (written mem rows count) ∧
      traceCost es ≤ setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (bursts es).map (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel) =
        (List.range count).map (fun j => some (∏ i, (Fintype.equivFin F).symm i ^
          FieldPowers.digits (List.ofFn (claim j i)))) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ gs v mu, Runs pub mac code s mem gs v mu → gs=es ∧ v=t ∧ mu=written mem rows count := by
  intro mac
  have hw : 0 < w := by cases w with
    | zero => simp at frame
    | succ w => exact Nat.zero_lt_succ w
  have h (i : ℕ) (hi : i < count) := (rows i).scalar F lib old (claim i) hw (streamAt i hi) (clock i hi)
  obtain ⟨es,t,r,cost,events,clean,unique⟩ := run pub mac s mem rows frame width tableWord len callWord
    control tailWord space source fit (fun i hi => (h i hi).1)
  refine ⟨es,t,r,cost,events,?_,clean,unique⟩
  rw [events,List.map_map]
  exact List.map_congr_left (fun i hi => (h i (List.mem_range.mp hi)).2)

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end
