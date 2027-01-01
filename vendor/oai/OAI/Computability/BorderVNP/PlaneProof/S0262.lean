module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0250
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0203
public import OAI.Computability.BorderVNP.PlaneProof.S0197

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeGroupDirectoryVolume

/-! # Incoming width in the published seven-word delivery directory

The group-weight pass reads the width at offset six in each compact row. These
widths account for the private tail and up to two live literal fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex RoutingISA VPVNP.BurstRAM
open scoped BigOperators

/-- Summing the actual width column over the published row count recovers the
total width of the compact list. -/
theorem published_deliveryWidth_eq {W : ℕ} (l : Cube.LabelIndex.Layout) (m : Memory W)
    (rows : List Directory.Row) (head : ℕ) (count : l.deliveryCount = rows.length)
    (before : head + 9 < l.deliveries)
    (fits : ∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2 ^ W) :
    let pub := Directory.ISA.publish m head l.deliveries rows
    (∑ j : Fin l.deliveryCount, (deliveryAt l (readings pub) j.val).2) =
      (rows.map Directory.Row.width).sum := by
  intro pub
  rw [count]
  have datum (i : Fin rows.length) : (deliveryAt l (readings pub) i.val).2 = (rows.get i).width :=
    congrArg Prod.snd (deliveryAt_publish m head l rows before i (fits i))
  simp only [datum]
  conv_rhs => rw [← List.ofFn_get rows, List.map_ofFn, List.sum_ofFn]
  rfl

/-- All incoming deliveries in the seven-word directory fit three literal
fields per processor when the live-field count is at most two. -/
theorem published_deliveryWidth_le {W : ℕ} (l : Cube.LabelIndex.Layout) (m : Memory W)
    (src : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (head : ℕ)
    (hp : 0 < src.processors) (hf : 0 < src.fields) (hb : 0 < src.block) (fields : src.fields ≤ 2)
    (tails : src.entries * src.description ≤ src.teams * src.processors * (src.literal / 2))
    (count : l.deliveryCount = (src.directory pp lp).length) (before : head + 9 < l.deliveries)
    (fits : ∀ i : Fin (src.directory pp lp).length,
      ∀ a ∈ (src.directory pp lp)[i.val].words, a < 2 ^ W) :
    let pub := Directory.ISA.publish m head l.deliveries (src.directory pp lp)
    (∑ j : Fin l.deliveryCount, (deliveryAt l (readings pub) j.val).2) ≤
      3 * src.teams * src.processors * src.literal := by
  intro pub
  calc
    _ = _ := published_deliveryWidth_eq l m (src.directory pp lp) head count before fits
    _ ≤ src.teams * ((src.fields + 1) * (src.processors * src.literal)) :=
      src.populated_width pp lp hp hf hb tails
    _ ≤ src.teams * (3 * (src.processors * src.literal)) := by
      gcongr
      omega
    _ = _ := by ring

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsPublishedStream

/-! # The public fragment scans consume the genuinely published seven-word rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Packing Diagonal.ExternalSew.Fragments
open DiagonalResidueRAM (word_val)

/-- Reading all counted seven-word records after publication gives the original
chronological directory, including empty and unused rows. -/
theorem rows_from_published {w : ℕ} (old : Memory w) (head base : ℕ) (D : Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (m : ℕ → ℕ) (original : readings old (head+8)=base) (apart : head+9<base)
    (room : (D.directory pp lp).length<2^w)
    (fit : ∀ i : Fin (D.directory pp lp).length, ∀ x ∈ (D.directory pp lp)[i.val].words, x<2^w) :
    let rows := D.directory pp lp
    let published := readings (Directory.ISA.publish old head base rows)
    let f := Layout.fromFrame head m
    m (head+8)=published (head+8) → m (head+9)=published (head+9) →
    (∀ a, base≤a → a<base+7*rows.length → m a=published a) →
    (List.range f.count).map (f.row m)=rows := by
  intro rows published f ptr count keep
  have samePtr := CableTriples.published_outside old head base rows (head+8) (by omega) (.inl (by omega))
  have baseEq : f.deliveries=base := ptr.trans ((congrArg Fin.val samePtr).trans original)
  have lenEq : f.count=rows.length := count.trans
    ((congrArg Fin.val (Directory.ISA.publish_read old head base rows apart).1).trans (word_val _ _ room))
  have demand (i : Fin rows.length) : f.row m i.val=rows[i.val] := by
    have atCol (k : ℕ) (hk : k<7) : m (base+7*i.val+k)=published (base+7*i.val+k) :=
      keep _ (by omega) (by have := i.isLt; omega)
    have first : m (base+7*i.val)=published (base+7*i.val) := atCol 0 (by decide)
    change Transmission.DataWriter.demandAt m (f.deliveries+7*i.val)=_
    rw [baseEq]
    have same : Transmission.DataWriter.demandAt m (base+7*i.val)=
        Transmission.DataWriter.demandAt published (base+7*i.val) := by
      simp only [Transmission.DataWriter.demandAt,first,atCol 1 (by decide),atCol 2 (by decide),
        atCol 3 (by decide),atCol 4 (by decide),atCol 5 (by decide),atCol 6 (by decide)]
    exact same.trans (Nat.mul_comm i.val 7 ▸ Transmission.DataWriter.demandAt_published old head base rows apart i (fit i))
  apply List.ext_getElem
  · simp [lenEq]
  · intro i hi hj
    simpa using demand ⟨i,hj⟩


/-- Later stages may change the cube banks while preserving the two directory frame
fields and the populated seven-word interval. The fragment emitter then reads exactly
the original chronological placement list, including when that list is empty. -/
theorem stream_from_published {w : ℕ} (old : Memory w) (head base : ℕ) (D : Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (m : ℕ → ℕ) (original : readings old (head+8)=base) (apart : head+9<base)
    (room : (D.directory pp lp).length<2^w)
    (fit : ∀ i : Fin (D.directory pp lp).length, ∀ x ∈ (D.directory pp lp)[i.val].words, x<2^w) :
    let rows := D.directory pp lp
    let published := readings (Directory.ISA.publish old head base rows)
    let f := Layout.fromFrame head m
    m (head+8)=published (head+8) → m (head+9)=published (head+9) →
    (∀ a, base≤a → a<base+7*rows.length → m a=published a) →
    f.stream m=Diagonal.ExternalSew.Fragments.stream f.host m (fun c => m (f.supplied+c)) rows := by
  intro rows published f ptr count keep
  exact congrArg (Diagonal.ExternalSew.Fragments.stream f.host m (fun c => m (f.supplied+c)))
    (rows_from_published old head base D pp lp m original apart room fit ptr count keep)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelPublishedVolume

/-! # Reading the physical traffic volume after both sparse tables are published -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort RoutingISA VPVNP.BurstRAM
open Cube.LabelIndex DiagonalResidueRAM
open scoped BigOperators Classical

/-- The three-word geometry output and the seven-word compact directory carry at
most the physical intercell wire volume plus the total delivery capacity. -/
theorem published_inputWidth {D s n C d k w b W : ℕ} (l : Cube.LabelIndex.Layout)
    {P : Type} {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n C d k w σ) (x : σ → Bool)
    (physical : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (hk : k ≤ b) (hw : w ≤ b) (wide : b ≤ W) (m : Memory W)
    (outputs : ∀ a : Fin (l.cableCount*3), m (l.cables+a.val) =
      word W (value fun j => (frame F hk hw).eval x (a,j)))
    (src : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (head : ℕ)
    (hp : 0 < src.processors) (hf : 0 < src.fields) (hb : 0 < src.block)
    (tails : src.entries*src.description ≤ src.teams*src.processors*(src.literal/2))
    (count : l.deliveryCount = (src.directory pp lp).length) (before : head+9 < l.deliveries)
    (hframe : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (src.directory pp lp).length, ∀ a ∈ (src.directory pp lp)[i.val].words, a < 2^W) :
    let rows := src.directory pp lp
    let pub := Directory.ISA.publish m head l.deliveries rows
    inputWidth l (readings pub) ≤ Diagonal.ExternalSew.intercellWidth N cell +
      src.teams*((src.fields+1)*(src.processors*src.literal)) := by
  intro rows pub
  change l.deliveryCount = rows.length at count
  have cables (i : Fin l.cableCount) : cableAt l (readings pub) i = row F x i :=
    (cableAt_publish m head l rows hframe (by simpa only [← count] using separate) i).trans
      (cableAt_outputs F hk hw wide x l m outputs i)
  have sumc : sumWidth (Cube.LabelIndex.Cable.width ∘ cableAt l (readings pub)) l.cableCount =
      Diagonal.ExternalSew.intercellWidth N cell := by
    rw [sumWidth_eq_fin]
    simp only [Function.comp_apply,cables,raw_width_sum N cell aux siteID edgeID portID F physical code]
    unfold Diagonal.ExternalSew.intercellWidth Shortening.testedWidth
    apply Fintype.sum_of_injective (fun e : N.CrossingEdge cell => e.val) Subtype.val_injective
    · intro e he
      have h : ¬ cell (N.src e) ≠ cell (N.dst e) := fun hc => he ⟨⟨e,hc⟩,rfl⟩
      simp [h]
    · intro e
      simp [e.property]
  have datum (i : Fin rows.length) : (deliveryAt l (readings pub) i).2 = (rows.get i).width :=
    congrArg Prod.snd (deliveryAt_publish m head l rows before i (fits i))
  have sumd : sumWidth (Prod.snd ∘ deliveryAt l (readings pub)) l.deliveryCount = (rows.map Directory.Row.width).sum := by
    rw [count,sumWidth_eq_fin]
    change (∑ i : Fin rows.length, (deliveryAt l (readings pub) i).2) = _
    simp only [datum]
    conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
    rfl
  unfold inputWidth
  rw [sumc,sumd]
  exact Nat.add_le_add_left (src.populated_width pp lp hp hf hb tails) _

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end
