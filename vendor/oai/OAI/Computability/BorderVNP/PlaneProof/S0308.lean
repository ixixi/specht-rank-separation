module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0297
public import Mathlib.Data.List.NodupEquivFin
public import OAI.Computability.BorderVNP.PlaneProof.S0265
public import OAI.Computability.BorderVNP.PlaneProof.S0169

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamPrivateKeysPacket

/-! # The private keys of an owned packet in native body order

Each owned antipodal endpoint supplies its demand lanes. An active supply
lane belongs to the tail side only when its edge avoids the chosen cut.
The slot order is the order of the finite native demand and supply rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.VertexIndex Tally VPVNP.MotifBase

open scoped Classical

variable {n d blocks h K : ℕ}

/-- Decode the private key of a physical body slot, skipping unused lanes,
crossing supplies and slots assigned to the opposite symbol group. -/
def packetPrivateKey (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (p : Packet n d blocks) (high : Bool) : BodySlot n b h s → Option (Assignment.BitIndex b s select)
  | .inl (e,j) =>
    if cornerBits p (Assignment.endVertex e) i = high then some (.inr (.inl (p,e,j))) else none
  | .inr (e,j) =>
    if hj : j.val < payload (onEdge s) (select p).2 e then
      if e.2 ≠ i ∧ cornerBits p e.1 i = high then some (.inr (.inr ⟨p,e,⟨j.val,hj⟩⟩)) else none
    else none

/-- Ordered keys for one high or low packet view in the actual physical body traversal. -/
def packetPrivateKeys (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (p : Packet n d blocks) (high : Bool) : List (Assignment.BitIndex b s select) :=
  (List.finRange (bodyWidth n b h s)).filterMap fun j =>
    packetPrivateKey b s select i p high ((bodyOrder n b h s).symm j)

private def keySlot {b s : ℕ} {select : Packet n d blocks → Selector n K h} :
    Assignment.BitIndex b s select → Option (BodySlot n b h s)
  | .inl _ => none
  | .inr (.inl (_,e,j)) => some (.inl (e,j))
  | .inr (.inr ⟨p,e,j⟩) => some (.inr (e,⟨j.val,j.isLt.trans_le (supplyWidth_le (select p) e s)⟩))

private theorem successful {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {p : Packet n d blocks} {high : Bool} {x : BodySlot n b h s} {k : Assignment.BitIndex b s select}
    (hk : packetPrivateKey b s select i p high x = some k) :
    packetBitView i k = some (p,high) ∧ keySlot k = some x := by
  rcases x with ⟨e,j⟩ | ⟨e,j⟩
  · simp only [packetPrivateKey] at hk
    split_ifs at hk with side
    · obtain rfl := Option.some.inj hk
      exact ⟨by simp [packetBitView,side],rfl⟩
  · simp only [packetPrivateKey] at hk
    split_ifs at hk with live side
    · obtain rfl := Option.some.inj hk
      exact ⟨by simp [packetBitView,side.1,side.2],rfl⟩

/-- The private list contains precisely the active packet bits assigned to this oriented view. -/
theorem packetPrivateKeys_mem (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) (k : Assignment.BitIndex b s select) :
    k ∈ packetPrivateKeys b s select i p high ↔ packetBitView i k = some (p,high) := by
  constructor
  · intro hk
    obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp hk
    exact (successful eq).1
  · intro hv
    have emit (x : BodySlot n b h s) (hx : packetPrivateKey b s select i p high x = some k) :
        k ∈ packetPrivateKeys b s select i p high := by
      exact List.mem_filterMap.mpr ⟨bodyOrder n b h s x,List.mem_finRange _,by rw [Equiv.symm_apply_apply,hx]⟩
    rcases k with z | (⟨p',e,j⟩ | ⟨p',e,j⟩)
    · cases hv
    · obtain ⟨rfl,side⟩ := Prod.mk.inj (Option.some.inj hv)
      apply emit (.inl (e,j))
      simp only [packetPrivateKey,ite_eq_left side]
    · by_cases cut : e.2 = i
      · simp [packetBitView,cut] at hv
      · rw [packetBitView,ite_eq_right cut] at hv
        obtain ⟨rfl,side⟩ := Prod.mk.inj (Option.some.inj hv)
        let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (select p') e s)⟩
        apply emit (.inr (e,lane))
        simp only [packetPrivateKey,lane,dite_eq_left j.isLt,ite_eq_left (And.intro cut side)]

/-- Every private key occurs once, since it recovers its own physical body address. -/
theorem packetPrivateKeys_nodup (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    (packetPrivateKeys b s select i p high).Nodup := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro j l lt k hk k' hk' eq
  subst k'
  exact lt.ne ((bodyOrder n b h s).symm.injective
    (Option.some.inj ((successful hk).2.symm.trans (successful hk').2)))

/-- Positions in the native private tape are in bijection with the bits of this packet and side. -/
noncomputable def packetPrivateKeysEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    Fin (packetPrivateKeys b s select i p high).length ≃
      {k : Assignment.BitIndex b s select // packetBitView i k = some (p,high)} :=
  (List.Nodup.getEquiv _ (packetPrivateKeys_nodup ..)).trans
    (Equiv.subtypeEquivProp (funext fun k => propext (packetPrivateKeys_mem b s select i p high k)))

/-- The actual private tape length counts exactly its assigned physical bits. -/
theorem packetPrivateKeys_length (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    (packetPrivateKeys b s select i p high).length =
      Fintype.card {k : Assignment.BitIndex b s select // packetBitView i k = some (p,high)} := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (packetPrivateKeysEquiv b s select i p high)

private theorem corner_eq (p : Packet n d blocks) (v : Vertex (n+1)) (i : Fin (n+1)) (high : Bool) :
    finTwoEquiv (v i) = ownerBit i p.1.2 high ↔ cornerBits p v i = high := by
  by_cases zero : i = 0
  · subst i
    cases hor : p.1.2 <;> cases hbit : finTwoEquiv (v 0) <;> cases high <;> simp [cornerBits,ownerBit,hor,hbit]
  · simp [cornerBits,ownerBit,zero]

/-- The native body consumes exactly the prescribed bits looked up in private key order. -/
theorem packetPrivateKeys_choices {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) {owner : Fin d → Team}
    (bits : Assignment.Choices b s select i owner) :
    ((bodyPositions (select p) i (ownerBit i p.1.2 high) (Assignment.demands bits p)
      (Assignment.supplies bits p)).map Position.digit).flatMap Digit.choices =
      (packetPrivateKeys b s select i p high).map (Assignment.lookup bits) := by
  rw [bodyPositions,List.ofFn_eq_map,List.map_map,List.flatMap_map,packetPrivateKeys,
    List.map_filterMap,List.filterMap_eq_flatMap_toList]
  apply List.flatMap_congr
  intro l _
  dsimp only [Function.comp_apply]
  cases hx : (bodyOrder n b h s).symm l with
  | inl z =>
    rcases z with ⟨e,j⟩
    simp only [ownedPosition,← show Assignment.endVertex e = (if e.2 then stop e.1 else start e.1) from rfl,
      corner_eq,packetPrivateKey]
    split_ifs <;> rfl
  | inr z =>
    rcases z with ⟨e,j⟩
    simp only [ownedPosition,packetPrivateKey,corner_eq]
    split_ifs <;> simp_all [Position.digit,Digit.choices,Assignment.supplies]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderBroadcast

/-! # The native common-header decoder computes the physical cube broadcast

Each field value below is the formal little-endian value in the manuscript's
raw declaration. The bounds checked by the machine accept every passing raw
declaration. Dense claimed rows and every column total have their mathematical
values after the ordinary word program, including empty or zero-valued fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA VPVNP.BurstRAM TeamContraction.JointHeader

variable {n d cap w : ℕ}

/-- Instantiate the native layout with the fixed widths of the physical cube broadcast. -/
def layout (n d cap header source dense totals : ℕ) : HeaderDecode.Layout :=
  ⟨header,source,d,n+1,Nat.clog 2 (n+1),Nat.clog 2 (cap+1),cap,dense,totals⟩

/-- The source fields are binary, and the only additional native input tests
are the legal ranges for the grouping coordinate and for the actual row words. -/
theorem valid_iff {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f)) :
    HeaderDecode.Valid (layout n d cap header source dense totals) (readings m) ↔
      readCode (n+1) f.1 < n+1 ∧ ∀ r j, readCode (cap+1) (f.2 r j) < cap+1 := by
  let l := layout n d cap header source dense totals
  have coord := read_bits (coordinate_bits hw hs)
  have check (k : Fin (d*d*(n+1))) (h : upper d (n+1) k.val) :
      SelectorRead.Valid (readings m) (l.start k.val) l.rw (cap+1) ↔ readCode (cap+1) (field f k) < cap+1 := by
    have digits := row_bits hw hs k h
    have hd := read_bits digits
    exact ⟨fun ok => hd ▸ ok.2, fun hr =>
      ⟨fun j hj => (digits ⟨j,hj⟩).trans_lt (Nat.lt_succ_of_le (Bool.toNat_le _)), hd.symm ▸ hr⟩⟩
  constructor
  · rintro ⟨hc,hr⟩
    refine ⟨coord ▸ hc.2, fun pair j => ?_⟩
    let st := Sym2.sortEquiv pair
    let k := CubeLengths.entryOrder d (n+1) (st.val,j)
    have h : upper d (n+1) k.val := (upper_iff _).mpr (by simpa [k] using st.property)
    have hh := (check k h).mp (hr k.val k.isLt h)
    simpa only [field,k,Equiv.symm_apply_apply,show Sym2.mk st.val.1 st.val.2 = pair from
      Sym2.sortEquiv.symm_apply_apply pair] using hh
  · rintro ⟨hc,hr⟩
    exact ⟨⟨fun j hj => (coordinate_bits hw hs ⟨j,hj⟩).trans_lt (Nat.lt_succ_of_le (Bool.toNat_le _)),
      coord.symm ▸ hc⟩, fun k hk h => (check ⟨k,hk⟩ h).mpr (hr _ _)⟩

/-- The row values of the decoder's actual shared-memory image agree with
all of the compact input words, with canonical zero padding below the diagonal. -/
theorem final_rows {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f))
    (apart : dense+d*d*(n+1) ≤ totals ∨ totals+(n+1) ≤ dense) :
    let l := layout n d cap header source dense totals
    CubeLengths.StoredRows (l.finalImage (readings m)) dense (fun r j => readCode _ (f.2 r j)) := by
  intro l a b j
  let k := CubeLengths.entryOrder d (n+1) ((a,b),j)
  change l.finalImage (readings m) (l.dense+k.val) = _
  rw [l.finalEntry (readings m) k.isLt apart]
  have hu : upper d (n+1) k.val ↔ a ≤ b := by simpa only [k,Equiv.symm_apply_apply] using upper_iff k
  by_cases hab : a ≤ b
  · have h := hu.mpr hab
    have he := read_bits (row_bits hw hs k h)
    change (if upper d (n+1) k.val then _ else 0) = if a ≤ b then _ else _
    rw [ite_eq_left h, ite_eq_left hab]
    simpa only [l,layout,HeaderDecode.Layout.start,field,k,Equiv.symm_apply_apply] using he
  · change (if upper d (n+1) k.val then _ else 0) = if a ≤ b then _ else _
    rw [ite_eq_right (mt hu.mp hab),ite_eq_right hab]

/-- The columns built by the word program are the genuine sums over unordered
physical row declarations, counted once even on the diagonal. -/
theorem final_totals {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f))
    (apart : dense+d*d*(n+1) ≤ totals ∨ totals+(n+1) ≤ dense) (j : Fin (n+1)) :
    let l := layout n d cap header source dense totals
    l.finalImage (readings m) (totals+j.val) = ∑ r, readCode _ (f.2 r j) := by
  intro l
  let z : CubeLengths.Layout := ⟨0,dense,l.entries,totals,n+1,0⟩
  have col := (final_rows header source dense totals hw hs apart).column_sum (l := z) rfl j
  change l.finalImage (readings m) (l.totals+j.val) = _
  rw [l.finalTotal (readings m) j.isLt,← col]
  apply Finset.sum_congr rfl
  intro k hk
  have lt : k*(n+1)+j.val < l.entries := by
    have h := Finset.mem_range.mp hk
    change k < d*d at h
    change k*(n+1)+j.val < (d*d)*(n+1)
    exact (Nat.add_lt_add_left j.isLt _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (n+1) h)
  exact (l.finalEntry (readings m) lt apart).symm

/-- A physically passing declaration always meets the native decoder's range
tests, because its entries are bounded by the actual column widths. -/
theorem valid_of_passing {blocks B K h s : ℕ} (select : Packet n d blocks → Selector n K h)
    (f : Broadcast n d (declarationCap n d blocks B h s)) (hf : passesBroadcast B s select f)
    (header source dense totals : ℕ) (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f)) :
    HeaderDecode.Valid (layout n d (declarationCap n d blocks B h s) header source dense totals) (readings m) := by
  apply (valid_iff header source dense totals hw hs).mpr
  obtain ⟨i,hi,hr⟩ := hf
  exact ⟨hi ▸ i.isLt,fun r j => Nat.lt_succ_of_le
    ((declared_entry_le B s select _ hr r j).trans (cutWidth_le_cap B s select j))⟩

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end
