module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0278
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0138
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0206
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0189

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryReferences

/-! # Global descriptor ordinals of the sparse cell packet

The two word ordinals of each public chunk come from its typed public span. Private
boxes name their original delivery operand. Stable filtering recovers the actual
canonical schedule and the three reserved descriptors in every cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Part Box boxPart plan)
open BorderVNP.CellPacketGeometry
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0197 (filter_one)

variable {C : ℕ} {S Orig E : Type}

/-- First and last raw public ordinal of a typed span. -/
def Span.reference {raw : List (Fin C × ℕ)} {c : Fin C} {pos size : ℕ}
    (sp : Span raw c pos size) : Reference raw.length E :=
  .words sp.first.ordinal sp.last.ordinal

/-- Row-major reference for the box at one actual site and box index. -/
def Directory.boxReference (D : Directory S Orig C) (pin : Orig → E)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) : Reference D.words.length E :=
  match h : (D.boxes D.sites[i.val])[j.val] with
  | .inl fs => (D.boxSpan i j fs h).reference
  | .inr a => .site (pin a)

/-- Descriptor source rows for one site's boxes, before any cell selection. -/
def Directory.siteReferences (D : Directory S Orig C) (pin : Orig → E) (i : Fin D.sites.length) :=
  List.ofFn (D.boxReference pin i)

/-- The complete second-sort source directory, including the reserved descriptor
triples following the static final chunk of each cell. -/
def Directory.referenceRows (D : Directory S Orig C) (pin : Orig → E) :
    List (Fin C × Reference D.words.length E) :=
  (List.ofFn fun c : Fin C => (c,(D.headerSpan c).reference)) ++
    (List.ofFn fun i : Fin D.sites.length =>
      (D.siteReferences pin i).map (Prod.mk (D.owner D.sites[i.val]))).flatten ++
    (List.ofFn fun c : Fin C => [(c,(D.tailSpan c).reference),(c,.blank),(c,.blank),(c,.blank)]).flatten

private def keep {α : Type*} (c : Fin C) (xs : List (Fin C × α)) : List α :=
  (xs.filter fun x => decide (x.1 = c)).map Prod.snd

private theorem keep_tag {α : Type*} (c a : Fin C) (xs : List α) :
    keep c (xs.map (Prod.mk a)) = if a = c then xs else [] := by
  induction xs with
  | nil => simp [keep]
  | cons x xs ih =>
    by_cases h : a=c <;> simp [keep,h] at ih ⊢
    exact ih

private theorem keep_append {α : Type*} (c : Fin C) (xs ys : List (Fin C × α)) :
    keep c (xs++ys) = keep c xs ++ keep c ys := by simp [keep]

private theorem keep_groups {α β : Type*} (c : Fin C) (xs : List β) (f : β → List (Fin C × α)) :
    keep c (xs.flatMap f) = xs.flatMap (fun i => keep c (f i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,keep_append,ih]

private theorem flat_ofFn {α : Type*} {n : ℕ} (f : Fin n → List α) :
    (List.ofFn f).flatten = (List.finRange n).flatMap f := by
  simp only [List.flatMap_def,List.finRange,List.map_ofFn,Function.comp_def]

private theorem singleton_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
  rw [flat_ofFn,← List.map_eq_flatMap]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

private theorem by_cell {α : Type*} (c : Fin C) (f : Fin C → List α) :
    keep c ((List.ofFn fun a : Fin C => (f a).map (Prod.mk a)).flatten) = f c := by
  rw [flat_ofFn,keep_groups]
  simp only [keep_tag]
  have h : ∀ xs : List (Fin C), xs.flatMap (fun a => if a=c then f a else []) =
      (owned c id xs).flatMap f := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases eq : a=c <;> simp [owned,eq] at ih ⊢ <;> exact ih
  rw [h]
  rw [filter_one _ _ (List.nodup_finRange C)]
  simp

/-- Native-order references of one cell, before its three local scan reservations. -/
def Directory.cellReferences (D : Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    List (Reference D.words.length E) :=
  (D.headerSpan c).reference ::
    (List.ofFn fun i : Fin D.sites.length =>
      if D.owner D.sites[i.val] = c then D.siteReferences pin i else []).flatten ++
    [(D.tailSpan c).reference]

/-- Stable filtering by the evaluated owner leaves the native schedule followed
by exactly three all-zero descriptors. -/
theorem Directory.filter_referenceRows (D : Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    ((D.referenceRows pin).filter (fun x => decide (x.1=c))).map Prod.snd =
      D.cellReferences pin c ++ [.blank,.blank,.blank] := by
  change keep c _ = _
  simp only [Directory.referenceRows,keep_append]
  have head := by_cell c (fun a => [(D.headerSpan a).reference (E := E)])
  have tail := by_cell c (fun a => [(D.tailSpan a).reference (E := E),.blank,.blank,.blank])
  simp only [List.map_cons,List.map_nil,singleton_ofFn] at head
  simp only [List.map_cons,List.map_nil] at tail
  rw [head,tail]
  simp only [flat_ofFn,keep_groups,keep_tag,
    Directory.cellReferences,List.cons_append,List.nil_append,List.append_assoc]

private theorem concatenate {N : ℕ} {owner : Fin N → Fin C} {c : Fin C}
    {arg : E → ℕ} {slot : Orig → ℕ} {n : ℕ} (pos : ℕ → ℕ)
    (ps : Fin n → List (Source.Part Orig)) (rs : Fin n → List (Reference N E))
    (step : ∀ i : Fin n, ∀ {p r}, Links owner c arg slot (pos (i.val+1)) p r →
      Links owner c arg slot (pos i.val) (ps i ++ p) (rs i ++ r))
    {p r} (last : Links owner c arg slot (pos n) p r) :
    Links owner c arg slot (pos 0) ((List.ofFn ps).flatten ++ p) ((List.ofFn rs).flatten ++ r) := by
  induction n generalizing pos with
  | zero => simpa using last
  | succ n ih =>
    have s := ih (fun t => pos (t+1)) (fun i => ps i.succ) (fun i => rs i.succ)
      (fun i => step i.succ) last
    simpa only [List.ofFn_succ,List.flatten_cons,List.append_assoc,Fin.val_zero] using step 0 s

private def Directory.sitePos (D : Directory S Orig C) (c : Fin C) (i : ℕ) :=
  (select c (D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.take i))).length

private theorem sitePos_succ (D : Directory S Orig C) (c : Fin C) (i : Fin D.sites.length) :
    D.sitePos c (i.val+1) = D.sitePos c i.val +
      (if D.owner D.sites[i.val] = c then boxWords (D.boxes D.sites[i.val]) else []).length := by
  unfold Directory.sitePos
  rw [List.take_succ_eq_append_getElem i.isLt]
  simp only [siteRows,List.flatMap_append,List.flatMap_singleton,select_append,select_tag,
    List.length_append,Nat.add_assoc]

private theorem boxWords_succ (xs : List (Box Orig)) (i : Fin xs.length) :
    boxWords (xs.take (i.val+1)) = boxWords (xs.take i.val) ++ (boxPart xs[i.val]).publicBuffer := by
  have h := congrArg (boxWords (Orig := Orig)) (List.take_succ_eq_append_getElem i.isLt)
  simpa only [boxWords,List.map_append,List.map_cons,List.map_nil,List.flatMap_append,List.flatMap_singleton] using h

private theorem link_site (D : Directory S Orig C) (pin : Orig → E) (arg : E → ℕ)
    (slot : Orig → ℕ) (addr : ∀ a, arg (pin a) = slot a) (c : Fin C) (i : Fin D.sites.length)
    {ps rs} (next : Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c (i.val+1)) ps rs) :
    Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c i.val)
      ((if D.owner D.sites[i.val]=c then (D.boxes D.sites[i.val]).map boxPart else []) ++ ps)
      ((if D.owner D.sites[i.val]=c then D.siteReferences pin i else []) ++ rs) := by
  rw [sitePos_succ] at next
  split_ifs with h
  · subst c
    let c := D.owner D.sites[i.val]
    let boxes := D.boxes D.sites[i.val]
    let pos := fun j => D.sitePos c i.val + (boxWords (boxes.take j)).length
    have last : Links (fun z => D.words[z.val].1) c arg slot (pos boxes.length) ps rs := by
      simpa [pos,boxes,c] using next
    have step (j : Fin boxes.length) {p r}
        (rest : Links (fun z => D.words[z.val].1) c arg slot (pos (j.val+1)) p r) :
        Links (fun z => D.words[z.val].1) c arg slot (pos j.val)
          ([boxPart boxes[j.val]] ++ p) ([D.boxReference pin i j] ++ r) := by
      have advance : pos (j.val+1) = pos j.val + (boxPart boxes[j.val]).publicBuffer.length := by
        simp only [pos,boxWords_succ boxes j,List.length_append,Nat.add_assoc]
      rw [advance] at rest
      cases hb : boxes[j.val] with
      | inr a =>
        rw [hb] at rest
        have br : D.boxReference pin i j = .site (pin a) := by
          unfold Directory.boxReference
          split <;> rename_i e <;> rw [show (D.boxes D.sites[i.val])[j.val] = .inr a from hb] at e <;> cases e
          rfl
        simpa [br,boxPart,Part.publicBuffer] using
          (Links.site a (pin a) (addr a) (by simpa [boxPart,Part.publicBuffer] using rest) :
            Links _ c arg slot (pos j.val) (.original a :: p) (.site (pin a) :: r))
      | inl fs =>
        rw [hb] at rest
        let sp := D.boxSpan i j fs hb
        have prior : (select c (D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s))
            (D.sites.take i.val) ++ tag c (boxWords (boxes.take j.val)))).length = pos j.val := by
          simp [pos,Directory.sitePos,Nat.add_assoc]
        have br : D.boxReference pin i j = sp.reference := by
          unfold Directory.boxReference
          split <;> rename_i e <;> rw [show (D.boxes D.sites[i.val])[j.val] = .inl fs from hb] at e <;> cases e
          rfl
        simp only [br,boxPart,List.singleton_append]
        exact prior ▸ Links.of_span sp (by simp [fieldList])
          (by rw [prior]; simpa [boxPart,Part.publicBuffer] using rest)
    have all := concatenate pos (fun j : Fin boxes.length => [boxPart boxes[j.val]])
      (fun j => [D.boxReference pin i j]) (fun j => step j) last
    simp only [singleton_ofFn,List.ofFn_getElem_eq_map] at all
    simpa [pos,boxes,boxWords,Directory.siteReferences] using all
  · simpa [h] using next

/-- Every selected reference is linked to its true native part, with the local
word offset advanced by exactly the number of public words of earlier boxes. -/
theorem Directory.links_cellReferences (D : Directory S Orig C) (pin : Orig → E) (arg : E → ℕ)
    (slot : Orig → ℕ) (addr : ∀ a, arg (pin a) = slot a) (c : Fin C) :
    Links (fun z => D.words[z.val].1) c arg slot 0
      (plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c))
      (D.cellReferences pin c) := by
  let ps := fun i : Fin D.sites.length =>
    if D.owner D.sites[i.val]=c then (D.boxes D.sites[i.val]).map boxPart else []
  let rs := fun i : Fin D.sites.length =>
    if D.owner D.sites[i.val]=c then D.siteReferences pin i else []
  have merge (sites : List S) : sites.flatMap (fun s =>
      if D.owner s = c then (D.boxes s).map boxPart else []) =
      ((owned c D.owner sites).flatMap D.boxes).map boxPart := by
    induction sites with
    | nil => rfl
    | cons s sites ih => by_cases eq : D.owner s = c <;> simp [owned,eq] at ih ⊢ <;> exact ih
  have hps : (List.ofFn ps).flatten = (D.cellBoxes c).map boxPart := by
    rw [flat_ofFn]
    have eqn := congrArg (fun ys : List S => ys.flatMap (fun s =>
      if D.owner s=c then (D.boxes s).map boxPart else [])) (List.map_get_finRange D.sites)
    apply Eq.trans _ (merge D.sites)
    simpa only [ps,List.flatMap_map,Function.comp_def,List.get_eq_getElem] using eqn
  have ht : D.sitePos c D.sites.length = D.tailStart c := by simp [Directory.sitePos,Directory.tailStart,Directory.boxRows]
  have hh : D.sitePos c 0 = 2 := by simp [Directory.sitePos,Directory.headers,select_cells,siteRows]
  let tail := fieldList record (D.cellRecords c) ++ fieldList vector (D.reports c)
  have tailLinks : Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c D.sites.length)
      [.publicWords tail] [(D.tailSpan c).reference] := by
    rw [ht]
    exact Links.of_span (D.tailSpan c) (by simp [fieldList]) (.nil _)
  have boxes := concatenate (D.sitePos c) ps rs (fun i => link_site D pin arg slot addr c i) tailLinks
  rw [hh,hps] at boxes
  exact Links.of_span (xs := [D.privateWires c,(D.cellBoxes c).length]) (D.headerSpan c) (by simp) boxes

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedReportWriterRun

/-! # Exact execution of the supplemental report-row writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0278 (push_eval push_safe)

/-- The input count and relative lane words actually read from the decoded sidecar. -/
def Frame.input (f : Frame) (n : ℕ) (rel : ℕ → ℕ) (m : ℕ → ℕ) : Prop :=
  m f.side = n ∧ ∀ i < n, m (f.side+3*(i+1)) = rel i

private structure Scan (f : Frame) (m₀ : ℕ → ℕ) (rel : ℕ → ℕ) (n i : ℕ) (z : NatState) : Prop where
  fixed : f.static z
  useLane : z.reg 24 = f.useStart+i*f.copies
  output : z.reg 28 = f.dst+9*i
  recordCount : z.reg 29 = f.previousRows+i
  index : z.reg 40 = i
  bound : z.reg 41 = n
  one : z.reg 42 = 1
  zero : z.reg 43 = 0
  three : z.reg 44 = 3
  image : z.mem = write m₀ f.dst ((f.rows rel i).flatMap Packet.record)

private theorem initial (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (z : NatState) (loaded : f.loaded z) (supplied : f.input n rel z.mem) :
    setup.fixedSafe w pub z ∧ Scan f z.mem rel n 0 (setup.fixedEval pub z) := by
  obtain ⟨⟨h19,h20,h21,h25,h26,h27⟩,h24,h28,h29⟩ := loaded
  have hd := fit.dst_end
  have hn := supplied.1
  have hw : w ≠ 0 := by rintro rfl; simp at hd
  constructor
  · simp [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,hw]; omega
  · constructor <;>
      simp [Frame.static,setup,Code.block,Code.fixedEval,Code.evalNat,Function.update,
        h19,h20,h21,h25,h26,h27,h24,h28,h29,hn,Frame.rows,write]

private theorem iteration (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (m₀ rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (supplied : f.input n rel m₀) (i : ℕ) (hi : i < n)
    (z : NatState) (h : Scan f m₀ rel n i z) :
    body.fixedSafe w pub z ∧ Scan f m₀ rel n (i+1) (body.fixedEval pub z) := by
  obtain ⟨h19,h20,h21,h25,h26,h27⟩ := h.fixed
  have hsep : f.side+3*(i+1) < f.dst ∨
      f.dst+((f.rows rel i).flatMap Packet.record).length ≤ f.side+3*(i+1) := by
    rw [f.rows_words_length]
    rcases fit.disjoint with hdis | hdis <;> omega
  have hread : z.mem (f.side+3*(i+1)) = rel i := by
    rw [h.image,write_outside _ _ _ _ hsep]
    exact supplied.2 i hi
  have haddr := fit.side_end
  have hrow := fit.row_base i hi
  have hout := fit.dst_end
  have hcnt := fit.count_end
  have huse := fit.use_end
  have hmul : (i+1)*f.copies ≤ n*f.copies := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hmul
  let a := readLane.fixedEval pub z
  have ar : a.reg = Function.update (Function.update z.reg 45 (f.side+3*(i+1))) 46 (f.base+rel i) := by
    simp [a,readLane,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
      h.index,h.one,h.three,h20,h25,Nat.mul_comm (i+1) 3,hread]
  have am : a.mem = z.mem := rfl
  have au : a.reg 42 = 1 := by simp [ar,h.one]
  have ao : a.reg 28 = f.dst+9*i := by simp [ar,h.output]
  have aw : equalRegs.map a.reg = Packet.record (f.equalRow i (rel i)) := by
    simp [equalRegs,ar,h21,h26,h.one,h.useLane,Frame.equalRow,Packet.record,Packet.port,stagedPort,usePort]
  let b := (push equalRegs).fixedEval pub a
  have be : b = ⟨Function.update a.reg 28 (f.dst+9*i+9),
      write z.mem (f.dst+9*i) (Packet.record (f.equalRow i (rel i)))⟩ := by
    rw [show b = _ from push_eval pub a equalRegs au (by decide),aw,am,ao]
    rfl
  constructor
  · change readLane.fixedSafe w pub z ∧ (push equalRegs).fixedSafe w pub a ∧ advance.fixedSafe w pub b
    refine ⟨?_,push_safe pub w a equalRegs au (by rw [ao]; change _+9 < _; omega),?_⟩
    · simp [readLane,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,h.index,h.one,h.three,h20,h25,Nat.mul_comm (i+1) 3,hread]
      omega
    · simp [advance,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,be,ar,h.useLane,h21,h.recordCount,h.one,h.index]
      omega
  · change Scan f m₀ rel n (i+1) (advance.fixedEval pub b)
    constructor <;>
      simp [advance,Code.block,Code.fixedEval,Code.evalNat,addressOp,be,ar,Function.update,
        Frame.static,h19,h20,h21,h25,h26,h27,h.useLane,h.recordCount,h.index,h.bound,h.one,h.zero,
        h.three,Frame.rows,List.flatMap_append,write_append,f.rows_words_length,h.image,
        Nat.succ_mul,Nat.add_assoc]
    omega

/-- Observable registers and memory after writing the whole packet. -/
structure Frame.Result (f : Frame) (n : ℕ) (rel m₀ : ℕ → ℕ) (z : NatState) : Prop where
  /-- The use cursor advances by the number of sources times the bundle multiplicity. -/
  useLane : z.reg 24 = f.useStart+n*f.copies
  /-- Nine words per equality and six for the final zero record. -/
  output : z.reg 28 = f.dst+9*n+6
  /-- One binding for each listed position and one for the unused suffix. -/
  count : z.reg 29 = f.previousRows+n+1
  /-- The entire resulting word memory, including all addresses outside the packet. -/
  image : z.mem = write m₀ f.dst (((f.rows rel n)++[f.zeroRow n]).flatMap Packet.record)

private theorem finalStep (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (m₀ rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (z : NatState) (h : Scan f m₀ rel n n z) :
    finish.fixedSafe w pub z ∧ f.Result n rel m₀ (finish.fixedEval pub z) := by
  obtain ⟨h19,_,h21,h25,h26,h27⟩ := h.fixed
  let a := tailLane.fixedEval pub z
  have ar : a.reg = Function.update (Function.update z.reg 47 (f.cap-n)) 46 (f.base+(f.orig+n)) := by
    simp [a,tailLane,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
      h19,h25,h27,h.bound]
  have am : a.mem = z.mem := rfl
  have au : a.reg 42 = 1 := by simp [ar,h.one]
  have ao : a.reg 28 = f.dst+9*n := by simp [ar,h.output]
  have aw : zeroRegs.map a.reg = Packet.record (f.zeroRow n) := by
    simp [zeroRegs,ar,h21,h26,h.zero,h.one,Frame.zeroRow,Packet.record,Packet.port,stagedPort]
  let b := (push zeroRegs).fixedEval pub a
  have be : b = ⟨Function.update a.reg 28 (f.dst+9*n+6),write z.mem (f.dst+9*n) (Packet.record (f.zeroRow n))⟩ := by
    rw [show b = _ from push_eval pub a zeroRegs au (by decide),aw,am,ao]
    rfl
  constructor
  · change tailLane.fixedSafe w pub z ∧ (push zeroRegs).fixedSafe w pub a ∧
      (Code.binary .add 29 29 42).fixedSafe w pub b
    refine ⟨?_,push_safe pub w a zeroRegs au (by rw [ao]; exact fit.dst_end),?_⟩
    · have hpad := fit.padding_base
      simp [tailLane,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,h19,h25,h27,h.bound,fit.count_le]; omega
    · simpa [Code.fixedSafe,Code.safeReadOnly,addressOpFits,be,ar,h.recordCount,h.one] using fit.count_end
  · change f.Result n rel m₀ ((Code.binary .add 29 29 42).fixedEval pub b)
    constructor <;> simp [Code.fixedEval,Code.evalNat,addressOp,Function.update,be,ar,h.useLane,
      h.recordCount,h.one,h.image,write_append,f.rows_words_length]

/-- Real word-machine run of the fixed writer, including the exact memory image
and cursor changes. The cost includes all probes, loop guards and the empty-source case. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (n : ℕ) (rel : ℕ → ℕ)
    (loaded : f.loaded (.ofWords s m)) (fit : f.Fits w n rel) (supplied : f.input n rel (readings m)) :
    BoundedRun pub mac program s m (28*n+23) (f.Result n rel (readings m)) := by
  obtain ⟨hs,init⟩ := initial (readings pub) f w n rel fit (.ofWords s m) loaded supplied
  have run := (setup.runFixed pub mac s m hs).seq (fun u mu hu => by
    have h₀ : Scan f (readings m) rel n 0 (.ofWords u mu) := hu ▸ init
    have loop := run_counted_loop pub mac 40 41 body n body.slots (Scan f (readings m) rel n)
      (fun _ _ h => ⟨h.index,h.bound⟩) (fun i hi s' m' h => by
        obtain ⟨ha,hb⟩ := iteration (readings pub) f w n (readings m) rel fit supplied i hi (.ofWords s' m') h
        exact (body.runFixed pub mac s' m' ha).mono le_rfl (fun _ he => he ▸ hb))
      0 (Nat.zero_le _) u mu h₀
    exact loop.seq (fun v mv hv => by
      obtain ⟨ha,hb⟩ := finalStep (readings pub) f w n (readings m) rel fit (.ofWords v mv) hv
      exact (finish.runFixed pub mac v mv ha).mono le_rfl (fun _ he => he ▸ hb)))
  exact run.mono (by change 5+((n-0)*(27+1)+1+17) ≤ _; omega) (fun _ h => h)

/-- The native table has no private choices, signed corrections or burst charges. -/
theorem program_ordinary {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (h : Runs pub mac program s m es t mt) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 :=
  DiagonalTallyRAM.ordinary_run (by decide) h

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomBundleHeader

/-! # Physical geometry operands for the bottom-bundle sidecar scanner

The delivered metadata address comes from the completed private placement and
the destination cell's receive-bank pointer. The work base comes from the
canonical allocation at the retained original vertex. These addresses have
different origins and both enter the weighted-source scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellAddresses RoutingISA Diagonal.ExternalSew

/-- The six public scalar fields consumed once per original site and bottom bundle. -/
structure BundleHeader where
  /-- Absolute RAM address of the delivered opaque private metadata. -/
  siteSlot : ℕ
  /-- Number of copies represented by this one-copy private description. -/
  copies : ℕ
  /-- Cell-local bank address of the first bit in the original box. -/
  boxBase : ℕ
  /-- Distance between the starts of consecutive copies. -/
  stride : ℕ
  /-- Reserved report lanes per copy. -/
  cap : ℕ
  /-- First report lane relative to the start of a copy. -/
  orig : ℕ
  deriving DecidableEq

/-- The actual six-word row, prior to stable grouping by its final owner. -/
def BundleHeader.words (r : BundleHeader) : List ℕ :=
  [r.siteSlot,r.copies,r.boxBase,r.stride,r.cap,r.orig]

/-- The native report writer's input frame for this bundle. Only the decoded
sidecar buffer and the current output cursors are supplied by the caller. -/
def BundleHeader.writer (r : BundleHeader) (side useStart dst previousRows : ℕ) : Writer.Frame :=
  ⟨r.orig,side,r.copies,useStart,r.boxBase,r.stride,r.cap,dst,previousRows⟩

/-- Fields obtained by loading the completed private placement table and receive-bank
directory. The original box starts at offset zero in its retained site's work prefix. -/
def rawHeader (mem : ℕ → ℕ) (raw receive j copies siteBase capFine incoming capReport : ℕ) : BundleHeader :=
  let owner := mem (raw+2*j)
  let recvBase := mem (receive+2*owner+1)
  let orig := capFine+incoming
  ⟨recvBase+mem (raw+2*j+1),copies,siteBase,bottomStride orig capReport,capReport,orig⟩

/-- The slot read by the outer program is the true byte address of this delivered
site, after all supplied bits, reserved report capacity, and preceding descriptions. -/
theorem raw_slot (l : PrivatePlacement.Layout) {w : ℕ} (before after : ℕ → ℕ)
    (img : l.Image before l.entries after) (fit : l.Fits w before) (receive : ℕ) (j : Fin l.entries)
    (b base capFine incoming capReport : ℕ) :
    (rawHeader after l.raw receive j.val b base capFine incoming capReport).siteSlot =
      after (receive+2*l.owner before j.val+1) +
        (before (l.supplied+l.owner before j.val)+l.gap+
          PrivatePlacement.prefixCounts (l.owner before) l.desc j.val (l.owner before j.val)) := by
  unfold rawHeader
  rw [img.owner_eq fit j.isLt,img.slots j.val j.isLt]

open ParseBatchSort CellAddressCircuit CellAddressPhysical CellAddressViews
variable {D s m n C d k w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {N M : Network D P bits} (retain : Retains N M)
variable (cell : M.Site → Fin C) (aux : M.Site → ℕ)
variable (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- Direct six-word source for an original host in a genuine retained-site history.
The source takes its staging base from the computed final allocation column. -/
noncomputable def geometryHeader (l : PrivatePlacement.Layout) (after : ℕ → ℕ) (receive : ℕ)
    (origin : Fin l.entries → N.Site) (j : Fin l.entries) (b capFine incoming capReport : ℕ) :
    BundleHeader :=
  rawHeader after l.raw receive j.val b
    (value fun k => (CellAddressViews.frame F).eval x (.inr (.inl (siteID (retain.site (origin j)))),k))
    capFine incoming capReport

/-- The geometry source binds the one-copy box to its precise retained site's
canonical local offset in the owning final cell. -/
theorem geometry_base (h : CellAddressPhysical.Represents M cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize M cell c + siteSize M cell c aux + suppliedSize M cell c < 2^w)
    (l : PrivatePlacement.Layout) (after : ℕ → ℕ) (receive : ℕ) (origin : Fin l.entries → N.Site)
    (j : Fin l.entries) (b capFine incoming capReport : ℕ) :
    (geometryHeader retain siteID F (x := x) l after receive origin j b capFine incoming capReport).boxBase =
      siteBase M cell (cell (retain.site (origin j))) siteID aux ⟨retain.site (origin j),rfl⟩ :=
  CellAddressViews.site_value M cell aux siteID edgeID portID F h fit _

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskBuilder

/-! # Native producer of the compact owned-cell task table

All teams reconstruct the same sparse cell order. A team writes each call's
public owner column, but emits the seven initializer words only for its own
cells. The descriptor bases and ends are two actual inverse-sort lookups.
The live external buffer and its bit length come from the cell-bank directory
and the compiled compact assignment allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Public bases for one execution of the cell-task producer. -/
structure Layout where
  /-- Start of the extended shared frame. -/
  frame : ℕ
  /-- Identity of the executing team. -/
  team : ℕ
  /-- Number of public cell rows. -/
  cells : ℕ
  /-- Number of public cable slots preceding the supplied-width section. -/
  cables : ℕ
  /-- Start of the global three-word owner/call directory. -/
  calls : ℕ
  /-- Start of the two-word owner and supplied-bank rows. -/
  banks : ℕ
  /-- Start of the combined endpoint-offset and supplied-width output. -/
  offsets : ℕ
  /-- Start of this team's compact seven-word initializer task directory. -/
  tasks : ℕ
  /-- Pointer in frame word 92 to the eight fixed allocation parameters. -/
  control : ℕ
  /-- Start of the sorted descriptor word output. -/
  sorted : ℕ
  /-- Padded number of descriptor words, preceding their inverse row ordinals. -/
  padded : ℕ
  /-- Raw ordinal of the first stop marker, after cell starts and all chunk words. -/
  stops : ℕ
  /-- Temporary bit arena for the packet builder. -/
  scratch : ℕ
  /-- Arena of compact bursts retained until the dispatch pass. -/
  bursts : ℕ
  /-- Reserved address span between two scratch starts. -/
  scratchStride : ℕ
  /-- Reserved address span between two burst starts. -/
  burstStride : ℕ
  /-- Array of actual compact report/use tail lengths produced for these cells. -/
  tails : ℕ

/-- Current owner selected by the physical two-word placement table. -/
def Layout.owner (l : Layout) (mem : ℕ → ℕ) (c : ℕ) := mem (l.banks+2*c)

/-- Start of the output owner, argument-address and word-length triple. -/
def Layout.call (l : Layout) (c : ℕ) := l.calls+3*c

/-- The seven task words consumed by the private packet initializer. -/
def Layout.row (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : List ℕ :=
  let inv := l.sorted+l.padded
  [l.sorted+mem (inv+c)+1, l.sorted+mem (inv+(l.stops+c)), mem (l.banks+2*c+1),
    mem (l.offsets+2*l.cables+c)+mem (l.tails+c), l.scratch+l.scratchStride*c,
    l.bursts+l.burstStride*c, l.call c]

/-- Number of owned tasks strictly before the named global cell. -/
def Layout.before (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => l.before mem c + if l.owner mem c = l.team then 1 else 0

/-- Each of the first cells contributes at most one task. -/
theorem Layout.before_le (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : l.before mem c ≤ c := by
  induction c with
  | zero => rfl
  | succ i ih => simp only [before]; split <;> omega

/-- Addresses used to read current ownership, supplied bit length and the two sorted markers. -/
def Layout.inputAt (l : Layout) (c a : ℕ) : Prop :=
  a = l.banks+2*c ∨ a = l.banks+2*c+1 ∨ a = l.offsets+2*l.cables+c ∨
  a = l.sorted+l.padded+c ∨ a = l.sorted+l.padded+(l.stops+c) ∨ a = l.tails+c

/-- Every store of the task directory, owner columns, or final task count. -/
def Layout.outputAt (l : Layout) (a : ℕ) : Prop :=
  (l.tasks ≤ a ∧ a < l.tasks+7*l.cells) ∨ (∃ c < l.cells, a = l.call c) ∨ a = l.frame+90

/-- The actual frame words and the fixed task-builder allocation header. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Frame entries supplied by the placement, bank and call stages. -/
  outer : mem l.frame=l.team ∧ mem (l.frame+7)=l.cables ∧ mem (l.frame+14)=l.calls ∧
    mem (l.frame+15)=l.cells ∧ mem (l.frame+72)=l.banks ∧ mem (l.frame+87)=l.offsets ∧
    mem (l.frame+89)=l.tasks ∧ mem (l.frame+92)=l.control
  /-- The eight allocation words at the indirect control base. -/
  header : mem l.control=l.sorted ∧ mem (l.control+1)=l.padded ∧ mem (l.control+2)=l.stops ∧
    mem (l.control+3)=l.scratch ∧ mem (l.control+4)=l.bursts ∧
    mem (l.control+5)=l.scratchStride ∧ mem (l.control+6)=l.burstStride ∧ mem (l.control+7)=l.tails

/-- Numerical room for all native address arithmetic and separation of task rows from sources. -/
structure Layout.Room (l : Layout) (mem : ℕ → ℕ) (w : ℕ) : Prop where
  /-- Header addresses and constants fit the machine word. -/
  frame : l.frame+112 < 2^w
  /-- The indirect header is readable. -/
  control : l.control+8 < 2^w
  /-- End of the owner/call triples. -/
  calls : l.calls+3*l.cells < 2^w
  /-- End of the two-word owner/bank table. -/
  banks : l.banks+2*l.cells < 2^w
  /-- End of the supplied bit count array. -/
  offsets : l.offsets+2*l.cables+l.cells < 2^w
  /-- All per-cell tail extent words are addressable. -/
  tails : l.tails+l.cells < 2^w
  /-- The supplied width and measured report tail fit on each owned cell. -/
  external : ∀ c < l.cells, l.owner mem c = l.team → mem (l.offsets+2*l.cables+c)+mem (l.tails+c) < 2^w
  /-- One-past-the-end of the compact task table even if every cell belongs to this team. -/
  tasks : l.tasks+7*l.cells < 2^w
  /-- Both descriptor arrays fit the machine word. -/
  sorted : l.sorted+2*l.padded < 2^w
  /-- Start and stop markers are actual rows in the inverse descriptor array. -/
  markers : l.cells ≤ l.stops ∧ l.stops+l.cells ≤ l.padded
  /-- Returned descriptor marker ranks lie in the padded array. -/
  ranks : ∀ c < l.cells, mem (l.sorted+l.padded+c) < l.padded ∧
    mem (l.sorted+l.padded+(l.stops+c)) < l.padded
  /-- Allocated scratch starts fit for all cells. -/
  scratch : l.scratch+l.scratchStride*l.cells < 2^w
  /-- Allocated burst starts fit for all cells. -/
  bursts : l.bursts+l.burstStride*l.cells < 2^w
  /-- Every future read of the cell scan is disjoint from the task producer's stores. -/
  input : ∀ c < l.cells, ∀ a, l.inputAt c a → ¬l.outputAt a
  /-- Owner columns and the frame stay outside the compact task table. -/
  ownerTasks : l.calls+3*l.cells ≤ l.tasks ∨ l.tasks+7*l.cells ≤ l.calls
  /-- The frame stays outside both populated output arrays. -/
  outputs : l.frame+112 ≤ l.calls ∧ l.frame+112 ≤ l.tasks

/-- Fixed small indirect header loads, using register 61 as the control pointer. -/
private def controlWord (r : Reg) (f : Word 8) : Code :=
  .block [.constant 63 f, .binary .add 62 61 63, .load r 62]

/-- Fetch the immutable shared frame and header, and initialize both row cursors. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,
  readFrame 4 62 63 0,readFrame 5 62 63 15,readFrame 6 62 63 14,
  readFrame 7 62 63 72,readFrame 8 62 63 87,readFrame 60 62 63 7,
  .binary .mul 60 2 60,.binary .add 8 8 60,
  readFrame 61 62 63 92,controlWord 9 0,controlWord 10 1,.binary .add 10 9 10,
  controlWord 11 2,controlWord 12 3,controlWord 13 4,controlWord 14 5,controlWord 15 6,
  readFrame 16 62 63 89,.publicWord 17 0,.constant 63 90,.binary .add 17 17 63,
  .copy 18 0,.copy 19 0,controlWord 0 7]

/-- Resolve all word fields from the original sparse placement and sorted output.
Only an owned cell combines its supplied width and report tail. The owner is register 21, the task write pointer is 20, and the task words are 24 through 30. -/
def gather : Code := .block [
  .constant 20 7,.binary .mul 20 20 19,.binary .add 20 16 20,
  .binary .mul 31 2 18,.binary .add 31 7 31,.load 21 31,.binary .add 31 31 1,.load 26 31,
  .binary .add 31 10 18,.load 24 31,.binary .add 24 9 24,.binary .add 24 24 1,
  .binary .add 31 11 18,.binary .add 31 10 31,.load 25 31,.binary .add 25 9 25,
  .binary .add 31 8 18,.load 27 31,.binary .add 31 0 18,.load 32 31,
  .ifEq 21 4 (.binary .add 27 27 32) .nop,
  .binary .mul 28 14 18,.binary .add 28 12 28,.binary .mul 29 15 18,.binary .add 29 13 29,
  .binary .mul 30 3 18,.binary .add 30 6 30]

/-- Write a populated seven-word row, then advance the owned-row cursor. -/
def emit : Code := .seq (pushWords [24,25,26,27,28,29,30]) (.binary .add 19 19 1)

/-- Store the selected words and advance the global cell counter. -/
def commitRow : Code := .seq (.store 30 21) (.seq (.ifEq 21 4 emit .nop) (.binary .add 18 18 1))

/-- Publish the global owner and emit the local task exactly for its designated team. -/
def body : Code := .seq gather commitRow

/-- The owner-filtered task producer, including publication of frame word 90. -/
def program : Code := .seq setup (.seq (.whileLt 18 5 body) (.store 17 19))

/-- The first twenty register readings at the boundary of a loop iteration. -/
def Layout.regValue (l : Layout) (i j : ℕ) (r : Reg) : ℕ :=
  [l.tails,1,2,3,l.team,l.cells,l.calls,l.banks,l.offsets+2*l.cables,l.sorted,
    l.sorted+l.padded,l.stops,l.scratch,l.bursts,l.scratchStride,l.burstStride,
    l.tasks,l.frame+90,i,j].getD r.val 0

/-- Values surviving until the next row and the two current row counters. -/
def Layout.Ready (l : Layout) (i j : ℕ) (z : NatState) : Prop :=
  ∀ r : Reg, r.val < 20 → z.reg r = l.regValue i j r

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTeam

/-!
# Native signed value of the typed cell-preparation and dispatch stage

The physical task table names the public and delivered source intervals. The team
constructs every packet, writes the returned pointer and length, and only then calls
its private machine on those words. The canonical trace prefix is unique and positive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellDispatch CellMacro.Generator CellSparse
open CompactMachine (CellInput)

/-- This stage physically prepares the typed packets and executes the owner-indexed calls. -/
def runCells : Code := .seq entry callOwnedCells

/-- All writes avoid the frame fields and the owner column of every call row. -/
structure ControlLayout {w : ℕ} (pub : Arg → Word w) (m : Memory w) (tasks : ℕ → Task)
    (count : ℕ) : Prop where
  /-- The team number and both call-table fields survive preparation. -/
  frame : ∀ j < count, ∀ k ∈ [0,14,15], (tasks j).Outside w ((pub 0).val+k)
  /-- Every recorded cell owner survives preparation. -/
  owners : ∀ j < count, ∀ i < (Frame.ofMemory pub m).count, (tasks j).Outside w ((Frame.ofMemory pub m).address i)

/-- The canonical directory still has its original team, base, count and owners. -/
theorem ControlLayout.survives {w : ℕ} {pub : Arg → Word w} {m : Memory w} {tasks : ℕ → Task} {count : ℕ}
    (h : ControlLayout pub m tasks count) :
    Frame.ofMemory pub (written m tasks count) = Frame.ofMemory pub m ∧
    ∀ i < (Frame.ofMemory pub m).count,
      written m tasks count ((Frame.ofMemory pub m).address i) = m ((Frame.ofMemory pub m).address i) := by
  have field (k : ℕ) (hk : k ∈ [0,14,15]) : written m tasks count ((pub 0).val+k) = m ((pub 0).val+k) :=
    preserve m tasks (i := 0) (Nat.zero_le _) _ (fun j _ hj => h.frame j hj k hk)
  constructor
  · simp only [Frame.ofMemory,show written m tasks count (pub 0).val = m (pub 0).val from field 0 (by simp),
      field 14 (by simp),field 15 (by simp)]
  · intro i hi
    exact preserve m tasks (i := 0) (Nat.zero_le _) _ (fun j _ hj => h.owners j hj i hi)

/-- Real pointer publication plus the compact argument relation for every owned cell. -/
structure PlacedRows {w : ℕ} (pub : Arg → Word w) (m : Memory w) (tasks : ℕ → Task)
    (count n : ℕ) (cells : ℕ → CellInput) : Prop where
  /-- An owned call row receives one task's actual pointer and word count. -/
  task : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
    ∃ j < count, (tasks j).callRow = (Frame.ofMemory pub m).address i ∧
      (tasks j).cell.payload = Packet.input (cells i).directory (cells i).privateWires (cells i).external
  /-- Each actual task obeys the square-root burst cap. -/
  cap : ∀ j < count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)

/-- The generator's semantic input determined by a physically placed set of sources. -/
def cellInput {Site : Type} (p : CellPacket.Placed Site) : CellInput :=
  ⟨p.directory,p.privateWires,p.external⟩

/-- When the owned task rows name their corresponding placed sources, their packet
contents follow from the actual chunk plan, including the original opaque site boxes. -/
theorem PlacedRows.of_placed {Site : Type} {w count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} (placed : ℕ → CellPacket.Placed Site)
    (row : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      ∃ j < count, (tasks j).callRow = (Frame.ofMemory pub m).address i ∧ (tasks j).cell = (placed i).task)
    (cap : ∀ j < count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)) :
    PlacedRows pub m tasks count n (fun i => cellInput (placed i)) := by
  refine ⟨?_,cap⟩
  intro i hi own
  obtain ⟨j,hj,address,task⟩ := row i hi own
  refine ⟨j,hj,address,?_⟩
  rw [task]
  exact (placed i).payload

/-- After all preparation tasks, every owned row points to its complete actual packet. -/
theorem PlacedRows.arguments {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ j < count, (tasks j).cell.Room w)
    (control : ControlLayout pub m tasks count) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∀ i < f.count, (mt (f.address i)).val = f.team →
      (mt (f.address i+1)).val + (mt (f.address i+2)).val ≤ 2^w ∧
      (mt (f.address i+2)).val ≤ TeamScales.width n (1/2) ∧
      TeamRAM.previous mt (f.burst mt i) =
        CompactFrame.pack w (Packet.input (cells i).directory (cells i).privateWires (cells i).external) := by
  intro f mt i hi own
  have owner := control.survives.2
  obtain ⟨j,hj,row,payload⟩ := placed.task i hi ((owner i hi) ▸ own)
  obtain ⟨ptr,num,read⟩ := layout.output_words m j hj (room j hj)
  rw [row] at ptr num read
  refine ⟨?_,?_,?_⟩
  · rw [ptr,num]; exact (room j hj).burstFit
  · rw [num]; exact placed.cap j hj
  · exact read.trans (congrArg (CompactFrame.pack w) payload)

/-- The full native machine witness for every owned row, in the final memory
written by the physical typed task batch. -/
theorem packedRows {w table count n d h : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (translate : Fragment IO) (hw : 0 < w)
    (placed : PlacedRows pub m tasks count n cells) (layout : Allocated w table count tasks)
    (room : ∀ j < count, (tasks j).cell.Room w) (control : ControlLayout pub m tasks count)
    (depth : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (compiler : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      ∃ t, translate.Runs t (io (Packet.bits (cells i).directory (cells i).privateWires) (cells i).external [])
        (io [] (cells i).external (serialized d ((cells i).directory.program (cells i).privateWires))) ∧
        2*CompactPacket.allowance w d (cells i) t ≤ n^25) :
    CompactMachine.PackedRows (Frame.ofMemory pub m) (written m tasks count) (CompactPacket.driver translate d h) n
      (fun i => Packet.input (cells i).directory (cells i).privateWires (cells i).external)
      (fun i => (cells i).stmt.expand []) := by
  have args := placed.arguments layout room control
  have owners := control.survives.2
  exact CompactPacket.packedRows translate cells hw (fun i hi own => (args i hi own).1)
    (fun i hi own => (args i hi own).2.1) (fun i hi own => (args i hi own).2.2)
    (fun i hi own => depth i hi ((owners i hi) ▸ own)) (fun i hi own => compiler i hi ((owners i hi) ▸ own))

/-- Complete chronological executions of this fixed preparation and dispatch table sum
to the product over the team's actual assigned cells. The private translator is used
only through true machine runs on the corresponding typed metadata. -/
theorem team_sum {w table count n d h : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (tasks : ℕ → Task) (cells : ℕ → CellInput) (translate : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count)
    (space : table+7*count ≤ 2^w) (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) (placed : PlacedRows pub m tasks count n cells)
    (directory : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (depth : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (compiler : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      ∃ t, translate.Runs t (io (Packet.bits (cells i).directory (cells i).privateWires) (cells i).external [])
        (io [] (cells i).external (serialized d ((cells i).directory.program (cells i).privateWires))) ∧
        2*CompactPacket.allowance w d (cells i) t ≤ n^25) :
    let gen := CompactPacket.driver translate d h
    let mac := CompactMachine.install gen n routines
    let f := Frame.ofMemory pub m
    ∃ pre t, Runs pub mac entry s m pre t (written m tasks count) ∧
      traceCost pre ≤ loadDirectory.slots+setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      let paths := CompactBatch.preparedHistories pre f pub (written m tasks count) (CompactMachine.choices gen n)
      (∀ bits es, TeamRAM.execute (runCells.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ paths ∧ es.map TeamRAM.Event.choices = bits) ∧
      ∑ es ∈ paths, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  intro gen mac f
  let mt := written m tasks count
  obtain ⟨pre,t,prep,cost,_⟩ := entry_run pub mac s m tasks frame width base len space layout source room
  obtain ⟨ff,owner⟩ := control.survives
  change Frame.ofMemory pub mt = f at ff
  change ∀ i < f.count, mt (f.address i) = m (f.address i) at owner
  have args := placed.arguments layout (fun i hi => (room i hi).2) control
  refine ⟨pre,t,prep,cost,?_,?_⟩
  · intro bits es
    have endRoom : (Frame.ofMemory pub mt).base + 3*(Frame.ofMemory pub mt).count ≤ 2^w := by
      rw [ff]
      exact directory
    rw [← ff]
    exact CompactBatch.mem_prepared_iff_of (by decide : entry.deterministic = true)
      (by decide : entry.withoutAccept = true) prep (CompactMachine.mem_choices gen n routines)
      (by omega) endRoom (es := es) (bits := bits)
  · have hw : 0 < w := by cases w with
      | zero => simp at frame
      | succ w => exact Nat.zero_lt_succ w
    rw [CompactBatch.sum_prepared_of (by decide : entry.unsigned = true) prep]
    rw [CompactPacket.sum_typed_directory pub translate cells hw (fun i hi own => (args i hi own).1)
      (fun i hi own => (args i hi own).2.1) (fun i hi own => (args i hi own).2.2)
      (fun i hi own => depth i hi ((owner i hi) ▸ own)) (fun i hi own => compiler i hi ((owner i hi) ▸ own))]
    have same : f.ownedRows mt 0 f.count = f.ownedRows m 0 f.count := by
      apply List.filter_congr
      intro i hi
      rw [owner i (by simpa using hi)]
    rw [same]

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalSweepStatic

/-! # Mixed local-load and global-width clock for an entire private box sweep

Each visited factor receives only a fixed-size table and polynomially bounded
scalar fields. The actual table traversal pays degree thirty-one in the size
of the complete one-copy input and output directories. The resulting degree
in the local load is sixty-two, independent of the scalar printer's degree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

set_option maxHeartbeats 1200000 in
private theorem sweep_product (a b s x L j d : ℕ) :
    a*(b*L^(j*d))^4*(s*x^2*L^j)^31 = a*b^4*s^31*x^62*L^(j*d*4+j*31) := by
  rw [mul_pow,mul_pow,mul_pow,pow_add]
  simp only [← pow_mul,Nat.reduceMul]
  ring

set_option maxHeartbeats 1200000 in
/-- The complete physical sweep handles arbitrary global identifier values when their
binary widths fit the supplied scale. All constants precede the directory and the order. -/
theorem sweepPrinter_meter_static_width (mode : Pass) (A T B j : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (params : Params) (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      ParamsWidth params (B*L^j) → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (sweepPrinter mode).meter (params,D) ≤ C*(M+1)^62*L^e := by
  obtain ⟨F,d,hF⟩ := printer_meter_fields_width mode T
  obtain ⟨K,hK⟩ := sweepPrinter_rows_meter mode
  let Q := F*(3*B+2)^d
  let S := (300*(8*A+4)+8*A+8)*(B+1)
  refine ⟨(K+1)*(Q+1)^4*S^31,j*d*4+j*31+1,by dsimp [S]; positivity,by omega,?_⟩
  intro params D p M U L hL hs hstore hraw hu hp ht
  let V := visitMax U params
  let X := M+1
  have hOne : 1 ≤ L^j := Nat.one_le_pow _ _ hL
  have hwidth := visitMax_cube_width hu hp
  have hw : ((V+1)^3).size+1 ≤ (3*B+2)*L^j := by
    change ((V+1)^3).size+1 ≤ 3*(B*L^j)+2 at hwidth
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have row (i : Fin D.blocks.length) (k : Fin (D.blocks[i.val]'i.isLt).factors.length) :
      (printer mode).meter (factorAt (visit (params,D) i (D.blocks[i.val]'i.isLt)) k) ≤ Q*L^(j*d) := by
    let x := factorAt (visit (params,D) i (D.blocks[i.val]'i.isLt)) k
    have hh := visitMax_bounds U params
    have hfields := visit_fields D params hraw hh.1 hh.2 i k
    have hm := hF x ((V+1)^3) hfields.1 hfields.2
      (resolved_tableBound D ht _ (List.getElem_mem ..) _ (List.getElem_mem ..))
    apply hm.trans ((Nat.mul_le_mul_left F (Nat.pow_le_pow_left hw d)).trans_eq ?_)
    simp only [Q,Nat.mul_pow,← pow_mul,Nat.mul_assoc]
  have hrun := hK (params,D) (Q*L^(j*d)) row
  have hsize := sweepSpan_static_width D p params hs hstore hraw hu hp
  have hspan : sweepSpan (params,D)+1 ≤ S*X^2*L^j := by
    apply hsize.trans
    calc (300*(8*A+4)+8*A+8)*(M+1)^2*(B*L^j) =
           (300*(8*A+4)+8*A+8)*B*X^2*L^j := by dsimp [X]; ring
         _ ≤ S*X^2*L^j := by dsimp only [S]; gcongr; omega
  have hR : 1 ≤ L^(j*d) := Nat.one_le_pow _ _ hL
  have hchild : Q*L^(j*d)+1 ≤ (Q+1)*L^(j*d) := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left hchild 4))
    (Nat.pow_le_pow_left hspan 31)
  calc (sweepPrinter mode).meter (params,D) ≤ _ := hrun
       _ ≤ _ := h
       _ = (K+1)*(Q+1)^4*S^31*(M+1)^62*L^(j*d*4+j*31) := sweep_product ..
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by omega))

/-- Specialization to polynomial numerical field values, including larger computed
parameters, gives a bound in the binary length of the global input order. -/
theorem sweepPrinter_meter_static (mode : Pass) (A T B j : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (params : Params) (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      ParamsBound params (B*(n+2)^j) → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (sweepPrinter mode).meter (params,D) ≤ C*(M+1)^62*(n.size+1)^e := by
  obtain ⟨C,e,hC,he,run⟩ := sweepPrinter_meter_static_width mode A T (B.size+j+1) 1
  refine ⟨C,e,hC,he,?_⟩
  intro params D p M U n hs hstore hraw hu hp ht
  have width (v : ℕ) (hv : v ≤ B*(n+2)^j) : v.size+1 ≤ (B.size+j+1)*(n.size+1)^1 := by
    have hb := CellMacro.Generator.size_of_polynomial_field hv
    rw [pow_one,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  exact run params D p M U (n.size+1) (by omega) hs hstore hraw (width _ hu)
    ⟨width _ hp.1,width _ hp.2.1,width _ hp.2.2⟩ ht

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellReportRowWidths

/-! # Binary sizes of the local procedures used by one indexed subtotal row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- The prefix cap, its scratch rectangle and the binary gadget index have
at most a constant times the largest raw field's bit length. -/
theorem report_params_width (D : Directory) (i : Fin D.reportedCounts.length) {p U : ℕ}
    (raw : RawFields D p U) :
    Local.ParamsWidth (D.visitCount,(D.visitCount+1)*(D.visitCount+1),i.val) (17*(U.size+1)) := by
  obtain ⟨h,_⟩ := report_params_bound D i (B := 1) (j := 1) (n := U) raw (by simp)
  have small (x : ℕ) (hx : x ≤ 3^6*(U+2)^6) : x.size+1 ≤ 17*(U.size+1) := by
    have h := size_of_polynomial_field hx
    rw [show (3^6 : ℕ).size = 10 by decide] at h
    omega
  exact ⟨small _ h.1,small _ h.2.1,small _ h.2.2⟩

private theorem scalar_meter {T : Type} {enc : T → List Bool} {f : ℕ → T} (p : Procedure Nat.bits enc f) :
    ∃ C d : ℕ, ∀ n, p.meter n ≤ C*(n.size+1)^d := by
  let d := p.bound.natDegree+1
  obtain ⟨C,h⟩ := Measured.of_degree Nat.size d (Nat.succ_pos _) p id
    (Nat.le_succ _) (H := 1) (by intro n; simp [Nat.size_eq_bits_len])
  exact ⟨C,d,h⟩

/-- After the true visit count is computed, the scalar initialization and
rectangle computation each run on its canonical binary encoding. -/
theorem scalarRow_polylog (B j : ℕ) : ∃ C k : ℕ, ∀ cap L : ℕ, 0 < L →
    cap.size+1 ≤ B*L^j → gadgetRectangle.meter cap + gadgetInit.meter cap ≤ C*L^k := by
  obtain ⟨P,d,hp⟩ := scalar_meter gadgetRectangle
  obtain ⟨Q,e,hq⟩ := scalar_meter gadgetInit
  refine ⟨P*B^d+Q*B^e,j*(d+e),fun cap L hL hc => ?_⟩
  have grow (a i : ℕ) (h : a ≤ i) : L^(j*a) ≤ L^(j*i) :=
    Nat.pow_le_pow_right hL (Nat.mul_le_mul_left _ h)
  have h₁ := (hp cap).trans (Nat.mul_le_mul_left P (Nat.pow_le_pow_left hc d))
  have h₂ := (hq cap).trans (Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hc e))
  rw [Nat.mul_pow,← pow_mul,← Nat.mul_assoc] at h₁ h₂
  rw [Nat.add_mul]
  exact Nat.add_le_add (h₁.trans (Nat.mul_le_mul_left _ (grow d (d+e) (by omega))))
    (h₂.trans (Nat.mul_le_mul_left _ (grow e (d+e) (by omega))))

/-- The localized terminal printer is polynomial in the global logarithmic
width, for every original report whose address count has that scale. -/
theorem terminalRow_polylog (B j R k : ℕ) : ∃ C e : ℕ, ∀ (D : Directory) (p U L : ℕ)
    (i : Fin D.reportedCounts.length), 0 < L → RawFields D p U → U.size+1 ≤ B*L^j →
    D.reportedCounts[i].length ≤ R*L^k →
    Finish.printer.meter (0,(D.visitCount+1)*(D.visitCount+1),D.visitCount,D.reportedCounts[i]) ≤ C*L^e := by
  obtain ⟨C,e,h⟩ := Finish.printer_polylog (17*B+R+1) (j+k)
  refine ⟨C,e,fun D p U L i hL raw hu hr => ?_⟩
  have plus : L-1+1 = L := by omega
  have hj := Nat.pow_le_pow_right hL (Nat.le_add_right j k)
  have hk := Nat.pow_le_pow_right hL (Nat.le_add_left k j)
  have hwidth := report_params_width D i raw
  have hnum : 17*(U.size+1) ≤ (17*B+R+1)*L^(j+k) := by
    calc _ ≤ 17*(B*L^j) := Nat.mul_le_mul_left _ hu
         _ = 17*B*L^j := (Nat.mul_assoc ..).symm
         _ ≤ _ := Nat.mul_le_mul (by omega) hj
  have he := h (0,(D.visitCount+1)*(D.visitCount+1),D.visitCount,D.reportedCounts[i]) (L-1)
  rw [plus] at he
  apply he
  · exact hr.trans (Nat.mul_le_mul (by omega) hk)
  · exact Nat.zero_le _
  · rw [Nat.size_eq_bits_len]; exact (Nat.le_succ _).trans (hwidth.2.1.trans hnum)
  · rw [Nat.size_eq_bits_len]; exact (Nat.le_succ _).trans (hwidth.1.trans hnum)
  · intro a ha
    have hu' := Nat.size_le_size ((raw.reports _ (List.getElem_mem i.isLt)).2 _ ha)
    rw [Nat.size_eq_bits_len]
    exact hu'.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
