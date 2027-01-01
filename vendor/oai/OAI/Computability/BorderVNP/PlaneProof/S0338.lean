module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0327
public import OAI.Computability.BorderVNP.PlaneProof.S0328
public import OAI.Computability.BorderVNP.PlaneProof.S0276
public import OAI.Computability.BorderVNP.PlaneProof.S0307
public import OAI.Computability.BorderVNP.PlaneProof.S0329
public import OAI.Computability.BorderVNP.PlaneProof.S0123
public import OAI.Computability.BorderVNP.PlaneProof.S0275
public import OAI.Computability.BorderVNP.PlaneProof.S0317

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPacketReadback

/-! # Reading owned vertex words after the chronological packet-row scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM Tally
open RoutingISA.OwnedVertex (bankAt)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0070 (vertex_iff)

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

/-- A visited packet changes memory only inside its own complete bank. -/
theorem visit_outside (p : Packet n d blocks) (z : State w) (a : ℕ)
    (away : a < bankAt D.base D.stride p ∨ bankAt D.base D.stride p + bankWidth n b h K s ≤ a) :
    (D.visit p z).mem a = z.mem a := by
  let base := bankAt D.base D.stride p
  have pre : (selectorPositions (D.select p)).length = selectorWidth n K h := List.length_ofFn
  have len : (D.body p).length = bodyWidth n b h s := List.length_ofFn
  have span : selectorWidth n K h+bodyWidth n b h s = bankWidth n b h K s := by
    simp [bodyWidth,bankWidth,supplyBase,Nat.add_assoc]
  change a < base ∨ base+bankWidth n b h K s ≤ a at away
  change image _ (base+selectorWidth n K h) (image _ base z.mem) a = _
  rw [image_outside _ _ _ (by rw [len]; omega)]
  exact image_outside _ _ _ (by rw [pre]; omega)

/-- A lane in a different packet bank survives the entire update. -/
theorem visit_other_bank (p q : Packet n d blocks) (ne : p ≠ q) (z : State w)
    (stride : bankWidth n b h K s ≤ D.stride) (j : Fin (bankWidth n b h K s)) :
    (D.visit q z).mem (bankAt D.base D.stride p+j.val) = z.mem (bankAt D.base D.stride p+j.val) := by
  apply D.visit_outside
  have different : packetIndex p ≠ packetIndex q := fun eq => ne (packetIndex_injective eq)
  rcases lt_or_gt_of_ne different with less | more
  · have st := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt less)
    rw [Nat.succ_mul] at st
    exact Or.inl (by unfold bankAt; have := j.isLt; omega)
  · have st := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt more)
    rw [Nat.succ_mul] at st
    exact Or.inr (by unfold bankAt; omega)

/-- A predicate preserved by every selected update holds after every prefix of the row. -/
theorem before_invariant (m : Memory w) (P : Memory w → Prop) (initial : P m)
    (keep : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ z : State w,
      P z.mem → P (D.visit p z).mem) (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    P (D.before m k).mem := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
    by_cases ok : packetTrialValid t
    · rw [D.before_visit m t ok]
      exact keep _ (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property _ (ih (by omega))
    · rw [D.before_skip m t ok]
      exact ih (by omega)

/-- The bank of a selected packet at the end of its row equals its own chronological update. -/
theorem final_word (m : Memory w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) (j : Fin (bankWidth n b h K s)) :
    let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
    let a := bankAt D.base D.stride p+j.val
    (D.before m (packetTrials n d blocks)).mem a = (D.visit p (D.before m t.val.val)).mem a := by
  intro t a
  have he : D.packet t.val t.property = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have done (k : ℕ) (lo : t.val.val+1 ≤ k) (hi : k ≤ packetTrials n d blocks) :
      (D.before m k).mem a = (D.visit p (D.before m t.val.val)).mem a := by
    induction lo with
    | refl => rw [D.before_visit m t.val t.property,he]
    | @step l prev ih =>
      let u : Fin (packetTrials n d blocks) := ⟨l,hi⟩
      by_cases ok : packetTrialValid u
      · rw [D.before_visit m u ok]
        have ne : p ≠ D.packet u ok := by
          intro eq
          have er : packetRowEquiv D.axis D.pair t = packetRowEquiv D.axis D.pair ⟨u,ok⟩ := Subtype.ext (he.trans eq)
          have ev := congrArg (fun k : {t : Fin (packetTrials n d blocks) // packetTrialValid t} => k.val.val)
            ((packetRowEquiv D.axis D.pair).injective er)
          change t.val.val = l at ev
          exact Nat.not_succ_le_self l (ev ▸ prev)
        exact (D.visit_other_bank p _ ne _ stride j).trans (ih (by omega))
      · rw [D.before_skip m u ok]
        exact ih (by omega)
  exact done _ t.val.isLt le_rfl

/-- The full selector, demand, and supply inputs of an owned vertex after the actual row scan. -/
theorem final_vertexAt (m : Memory w) (hw : 0 < w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) (v : Vertex (n+1))
    (owned : vertexLabel p v D.axis = groupSymbol p D.axis D.high) :
    VertexAt (D.before m (packetTrials n d blocks)).mem (bankAt D.base D.stride p)
      (D.select p) v (D.demand p) (D.supply p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
  have atVisit := image_vertexAt hw (bankAt D.base D.stride p) (D.before m t.val.val).mem (D.select p)
    D.axis (ownerBit D.axis p.1.2 D.high) v ((vertex_iff ..).mp owned) (D.demand p) (D.supply p)
  change VertexAt (D.visit p (D.before m t.val.val)).mem _ _ _ _ _ at atVisit
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,bound⟩)).trans (atVisit.selector j)
  · intro e atV j
    have bound := (demandOffset_range (K := K) e j).2
    have below : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,below⟩)).trans (atVisit.demand e atV j)
  · intro e atV j
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,(supplyOffset_range (b := b) (D.select p) e j).2⟩)).trans
      (atVisit.supply e atV j)

end PacketRowData
end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterGlobalCrossKeys

/-! # Reassembling every strict row into one global shared-cut assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase

variable {n d blocks h K : ℕ}

/-- The active bits crossing one grouping cut: selected-axis supply lanes
and singleton slots with different endpoint symbols on this axis. -/
abbrev GlobalCrossBit (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :=
  (Σ p : Packet n d blocks, CrossLane (select p) i s) ⊕
    {z : SingleSlot n d blocks (h*b) // z.1.val.1 i ≠ z.1.val.2 i}

private def sortedSymbols (a b : Fin d) (ne : a ≠ b) : Symbols d :=
  if lt : a < b then ⟨(a,b),lt⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt lt) ne.symm⟩

private theorem sortedSymbols_row (a b : Fin d) (ne : a ≠ b) :
    Sym2.mk a b = Sym2.mk (sortedSymbols a b ne).val.1 (sortedSymbols a b ne).val.2 := by
  unfold sortedSymbols
  split <;> first | rfl | exact Sym2.eq_swap

private theorem symbols_inj {x y : Symbols d} (h : Sym2.mk x.val.1 x.val.2 = Sym2.mk y.val.1 y.val.2) : x = y := by
  rcases Sym2.eq_iff.mp h with h | ⟨h₁,h₂⟩
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have lt := x.property
    rw [h₁,h₂] at lt
    exact (y.property.not_gt lt).elim

private theorem singleton_ne {b : ℕ} {i : Fin (n+1)} {sym : Symbols d} {z : SingleSlot n d blocks (h*b)}
    (row : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2) : z.1.val.1 i ≠ z.1.val.2 i := by
  intro eq
  have hr : (itemRow i (.inr z : Item n d blocks (h*b))).IsDiag := Sym2.mk_isDiag_iff.mpr eq
  exact sym.property.ne (Sym2.mk_isDiag_iff.mp (row ▸ hr))

/-- Forget the row tag while retaining the complete physical bit identity. -/
def globalOfRow {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d} :
    RowCrossBit b s select i sym → GlobalCrossBit b s select i
  | .inl ⟨p,k⟩ => .inl ⟨p.val,k⟩
  | .inr z => .inr ⟨z.val,singleton_ne z.property⟩

private theorem same_single_row {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {x y : Symbols d} (eq : x = y) (z : SingleSlot n d blocks (h*b))
    (hx : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk x.val.1 x.val.2)
    (hy : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk y.val.1 y.val.2) :
    (⟨x,.inr ⟨z,hx⟩⟩ : Σ t, RowCrossBit b s select i t) = ⟨y,.inr ⟨z,hy⟩⟩ := by
  subst y; rfl

/-- A shared singleton chooses the increasing representative of its two symbols;
a cut supply uses the increasing symbol pair of its physical packet. -/
def globalCrossBitEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :
    (Σ sym : Symbols d, RowCrossBit b s select i sym) ≃ GlobalCrossBit b s select i where
  toFun x := globalOfRow x.2
  invFun
    | .inl ⟨p,k⟩ => ⟨p.1.1 i,.inl ⟨⟨p,rfl⟩,k⟩⟩
    | .inr ⟨z,ne⟩ => ⟨sortedSymbols _ _ ne,.inr ⟨z,sortedSymbols_row _ _ ne⟩⟩
  left_inv := by
    rintro ⟨sym,⟨⟨p,hp⟩,k⟩ | ⟨z,hz⟩⟩
    · subst sym; rfl
    · let ne := singleton_ne hz
      have he : sortedSymbols _ _ ne = sym := symbols_inj ((sortedSymbols_row _ _ ne).symm.trans hz)
      exact same_single_row he z _ _
  right_inv := by rintro (⟨p,k⟩|⟨z,hz⟩) <;> rfl

/-- Product of the actual raw suffix types over all strict symbol rows. -/
abbrev StrictCrossWords (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :=
  (sym : Symbols d) → {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i}

/-- A single assignment on the physical shared cut is equivalent to arbitrary
raw suffix words of the declared lengths on all strict rows simultaneously. -/
noncomputable def globalCrossEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :
    (GlobalCrossBit b s select i → Bool) ≃ StrictCrossWords b s select i :=
  ((globalCrossBitEquiv b s select i).symm.arrowCongr (Equiv.refl Bool)).trans <|
    (Equiv.piCurry (fun (_ : Symbols d) _ => Bool)).trans (Equiv.piCongrRight (rowCrossEquiv b s select i))

/-- Each component of the global equivalence emits the native row keys in order. -/
theorem globalCrossEquiv_apply (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (f : GlobalCrossBit b s select i → Bool) (sym : Symbols d) :
    ((globalCrossEquiv b s select i) f sym).val = (rowCrossKeys b s select i sym).map (fun k => f (globalOfRow k)) := rfl

/-- Native payload identity of an active cut bit. -/
def globalBitIndex {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} :
    GlobalCrossBit b s select i → Assignment.BitIndex b s select
  | .inl ⟨p,k⟩ => .inr (.inr ⟨p,(k.1,i),k.2⟩)
  | .inr z => .inl z.val

private theorem globalBitIndex_injective {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} :
    Function.Injective (globalBitIndex (b := b) (s := s) (select := select) (i := i)) := by
  rintro (⟨p,v,j⟩|⟨z,ne⟩) (⟨p',v',j'⟩|⟨z',ne'⟩) he <;> cases he <;> rfl

/-- The region chosen by the paper's physical routing for every shared row key. -/
theorem route_rowBit {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {sym : Symbols d} (owner : Fin d → Team) (x : RowCrossBit b s select i sym) :
    Assignment.route i owner (globalBitIndex (globalOfRow x)) = .inl (Sym2.mk sym.val.1 sym.val.2) := by
  rcases x with ⟨p,k⟩ | z
  · simp only [globalOfRow,globalBitIndex,Assignment.route,ite_true]
    exact congrArg Sum.inl ((packet_itemRow_eq_iff (width := h*b) i sym p.val).mpr p.property)
  · simp only [globalOfRow,globalBitIndex,Assignment.route,ite_eq_right (singleton_ne z.property)]
    exact congrArg Sum.inl z.property

private theorem global_of_shared {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {owner : Fin d → Team} {r : Sym2 (Fin d)} (k : Assignment.BitIndex b s select) (hr : Assignment.route i owner k = .inl r) :
    ∃ x : GlobalCrossBit b s select i, globalBitIndex x = k := by
  rcases k with z | (a | ⟨p,⟨v,j⟩,a⟩)
  · by_cases eq : z.1.val.1 i = z.1.val.2 i
    · simp [Assignment.route,eq] at hr
    · exact ⟨.inr ⟨z,eq⟩,rfl⟩
  · simp [Assignment.route] at hr
  · by_cases eq : j = i
    · subst j; exact ⟨.inl ⟨p,v,a⟩,rfl⟩
    · simp [Assignment.route,eq] at hr

/-- The key type of a strict raw row is exactly the corresponding shared fiber
of `Assignment.Choices`, including when both groups belong to one team. -/
noncomputable def rowChoiceEquiv {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (sym : Symbols d) :
    RowCrossBit b s select i sym ≃ {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl (Sym2.mk sym.val.1 sym.val.2)} := by
  refine Equiv.ofBijective (fun x => ⟨globalBitIndex (globalOfRow x),route_rowBit owner x⟩) ⟨?_,?_⟩
  · intro x y he
    have eq := globalBitIndex_injective (congrArg Subtype.val he)
    have eq' : (⟨sym,x⟩ : Σ t, RowCrossBit b s select i t) = ⟨sym,y⟩ := (globalCrossBitEquiv b s select i).injective eq
    cases eq'; rfl
  · rintro ⟨k,hk⟩
    obtain ⟨x,rfl⟩ := global_of_shared k hk
    obtain ⟨⟨row,key⟩,rfl⟩ := (globalCrossBitEquiv b s select i).surjective x
    have same : row = sym := symbols_inj (Sum.inl.inj ((route_rowBit owner key).symm.trans hk))
    subst row
    exact ⟨key,rfl⟩

/-- The unordered routing row of a shared bit, with its unique increasing representative. -/
def globalRow {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    (x : GlobalCrossBit b s select i) : Symbols d := ((globalCrossBitEquiv b s select i).symm x).1

/-- Every shared bit actually routes to its reconstructed row. -/
theorem route_global {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    (owner : Fin d → Team) (x : GlobalCrossBit b s select i) :
    Assignment.route i owner (globalBitIndex x) = .inl (Sym2.mk (globalRow x).val.1 (globalRow x).val.2) := by
  obtain ⟨⟨sym,k⟩,rfl⟩ := (globalCrossBitEquiv b s select i).surjective x
  simp only [globalRow,Equiv.symm_apply_apply]
  exact route_rowBit owner k

/-- The raw common-bit domain accounts for the entire shared half of the
existing physical assignment. Diagonal unordered rows have empty shared fibers. -/
noncomputable def globalSharedIndex {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) : GlobalCrossBit b s select i ≃
      (Σ r : Sym2 (Fin d), {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r}) := by
  let g (x : GlobalCrossBit b s select i) : Σ r : Sym2 (Fin d), {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r} :=
    ⟨Sym2.mk (globalRow x).val.1 (globalRow x).val.2,globalBitIndex x,route_global owner x⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y hxy
    exact globalBitIndex_injective (congrArg (fun q => q.2.val) hxy)
  · rintro ⟨r,k,hr⟩
    obtain ⟨x,rfl⟩ := global_of_shared k hr
    have same : r = Sym2.mk (globalRow x).val.1 (globalRow x).val.2 := Sum.inl.inj (hr.symm.trans (route_global owner x))
    subst r
    exact ⟨x,rfl⟩

/-- The private half of the physical choices, retaining the actual owning team. -/
abbrev PrivateBitChoices {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) :=
  (t : Team) → {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr t} → Bool

/-- Physical distributed choices are exactly the raw suffixes for every strict
row and the original private team bits. This includes same-owner strict rows. -/
noncomputable def choiceWordsEquiv {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) : Assignment.Choices b s select i owner ≃
      StrictCrossWords b s select i × PrivateBitChoices b s select i owner := by
  let Shared := (r : Sym2 (Fin d)) → {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r} → Bool
  let split : Assignment.Choices b s select i owner ≃ Shared × PrivateBitChoices b s select i owner :=
    ⟨fun f => (fun r => f (.inl r),fun t => f (.inr t)),fun fg r => match r with
      | .inl r => fg.1 r | .inr t => fg.2 t,
      fun f => by funext r; cases r <;> rfl,fun _ => rfl⟩
  let shared : Shared ≃ (GlobalCrossBit b s select i → Bool) :=
    (Equiv.piCurry (fun (_ : Sym2 (Fin d)) _ => Bool)).symm.trans ((globalSharedIndex b s select i owner).symm.arrowCongr (Equiv.refl Bool))
  exact split.trans ((shared.trans (globalCrossEquiv b s select i)).prodCongr (Equiv.refl _))

private theorem lookup_at_region {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h}
    {i : Fin (n+1)} {owner : Fin d → Team} (f : Assignment.Choices b s select i owner) (k : Assignment.BitIndex b s select)
    {r : Assignment.Region d Team} (eq : Assignment.route i owner k = r) : f r ⟨k,eq⟩ = Assignment.lookup f k := by
  subst r; rfl

/-- The common suffix emitted by `choiceWordsEquiv` is exactly the physical
crossing stream formed by lookup in the existing distributed assignment. -/
theorem choiceWordsEquiv_shared {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (f : Assignment.Choices b s select i owner) (sym : Symbols d) :
    (((choiceWordsEquiv b s select i owner) f).1 sym).val = commonCrossings b i sym select
      (fun p e j => Assignment.lookup f (.inr (.inr ⟨p,e,j⟩))) (fun z => Assignment.lookup f (.inl z)) := by
  rw [commonCrossings_eq_keys]
  apply List.map_congr_left
  intro x _
  let k := globalOfRow x
  change f (.inl (Sym2.mk (globalRow k).val.1 (globalRow k).val.2)) ⟨globalBitIndex k,route_global owner k⟩ = _
  rw [lookup_at_region f (globalBitIndex k) (route_global owner k)]
  cases x <;> rfl

/-- The team component of the equivalence is the original private routing fiber. -/
theorem choiceWordsEquiv_private {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (f : Assignment.Choices b s select i owner) (t : Team) :
    ((choiceWordsEquiv b s select i owner) f).2 t = f (.inr t) := rfl

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamPrivateKeysTrials

/-! # Private choices in the order of the native packet and singleton trials

Each accepted packet contributes the choices from its body slots. An accepted
singleton contributes its bits when the two symbols at the grouping coordinate
coincide. Rejected trials contribute the empty list to both native scans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned RoutingISA.Owned

/-- The packet row consumes the private digits of each visited body in trial order. -/
theorem PacketRowData.rowChoices_eq_visits {n d blocks b h K s : ℕ}
    (D : PacketRowData n d blocks b h K s) :
    rowChoices packetTrialValid D.choices = (packetVisits blocks D.axis D.pair).flatMap
      fun p => ((D.body p).map Position.digit).flatMap Digit.choices := by
  rw [← D.all_words, rowChoices, List.ofFn_eq_map, ← List.flatMap_def]
  apply List.flatMap_congr
  intro t _
  by_cases ok : packetTrialValid t <;>
    simp [PacketRowData.choices, PacketRowData.trialWords, packetTrial, ok, PacketRowData.packet]

/-- A diagonal row consumes every visited singleton bit in slot order. A strict
row reads its singleton bits from the shared stream and consumes no private choices. -/
theorem SingleRowData.rowChoices_eq_visits {n d blocks width : ℕ}
    (D : SingleRowData n d (blocks * width)) :
    rowChoices D.selected D.localBits = if D.left = D.right then
      (singleVisits blocks width D.axis D.left D.right).map D.slotBit else [] := by
  by_cases diag : D.left = D.right
  · rw [ite_eq_left diag, singleVisits, List.map_flatMap, rowChoices, List.ofFn_eq_map,
      ← List.flatMap_def]
    apply List.flatMap_congr
    intro t _
    rw [D.localBits_eq, ite_eq_left diag, D.candidate_bits]
  · simp [rowChoices, D.localBits_eq, diag]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterCommonDecoder

/-! # The complete shared lists of one advertised declaration

The selector prefix is decoded before the dependent crossing suffix. A passing
declaration fixes the grouping coordinate and the advertised lengths in all
rows. Each accepted collection of shared words corresponds to exactly one
complete selector tuple and one assignment to every shared cut bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks b h K s : ℕ}

/-- Payload of a valid declaration before any group-private bits are read. -/
abbrev DeclaredShared (blocks b h K s : ℕ) (D : LengthDeclaration n d) :=
  (u : {u : Packet n d blocks → Selector n K h // passesLengths b s u D}) ×
    ((sym : Symbols d) → RowCrossBit b s u.val D.1 sym → Bool)

/-- Actual shared words in native execution order, one selector prefix and one cut suffix per strict row. -/
def sharedWords (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) : List Bool :=
  commonSelectors a.1.val D.1 sym ++ (rowCrossKeys b s a.1.val D.1 sym).map (a.2 sym)

/-- Format checks on the complete raw lists followed by the physical row and coordinate tests on decoded selectors. -/
structure AcceptsShared (blocks b h K s : ℕ) (D : LengthDeclaration n d) (raw : Symbols d → List Bool) : Prop where
  /-- The raw width is exactly that of the shared transmission row. -/
  lengths : ∀ sym, (raw sym).length = rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2) +
    D.2 (Sym2.mk sym.val.1 sym.val.2) D.1
  /-- Each of the native selector reads returns a valid in-range ordinal. -/
  selectors : ∀ sym, (decodeSelectors n K h (packetVisits blocks D.1 sym).length
    ((raw sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)))).isSome
  /-- Once the selector prefixes fix the summands, their true widths and first minimum are checked. -/
  declaration : ∀ select : Packet n d blocks → Selector n K h,
    (∀ sym : Symbols d, (raw sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      commonSelectors select D.1 sym) → passesLengths b s select D

private theorem sharedPrefix (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) :
    (sharedWords D a sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      commonSelectors a.1.val D.1 sym := by
  rw [sharedWords,← commonSelectors_length a.1.val D.1 sym,List.take_append_length]

private theorem sharedSuffix (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) :
    (sharedWords D a sym).drop (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      (rowCrossKeys b s a.1.val D.1 sym).map (a.2 sym) := by
  rw [sharedWords,← commonSelectors_length a.1.val D.1 sym,List.drop_append_length]

/-- Encoding a physical shared payload passes all actual shared-list and declaration tests. -/
theorem sharedWords_accept (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) :
    AcceptsShared blocks b h K s D (sharedWords D a) := by
  constructor
  · intro sym
    simp only [sharedWords,List.length_append,List.length_map,commonSelectors_length,rowCrossKeys_length,a.1.property.1]
  · intro sym
    rw [sharedPrefix,commonSelectors_decode]
    rfl
  · intro select prefixes
    have eq := commonSelectors_injective D.1 (fun sym => (prefixes sym).symm.trans (sharedPrefix D a sym))
    exact eq ▸ a.1.property

/-- Each accepted set of routed raw lists has one physical shared payload, with
its full selector tuple and its exact active cut-lane values. -/
theorem sharedWords_iff (D : LengthDeclaration n d) (raw : Symbols d → List Bool) :
    AcceptsShared blocks b h K s D raw ↔ ∃! a : DeclaredShared blocks b h K s D, sharedWords D a = raw := by
  constructor
  · intro accepted
    let width (sym : Symbols d) := rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)
    let prefixBits (sym : Symbols d) := (raw sym).take (width sym)
    obtain ⟨select,sel,unique⟩ := (validPrefixes_iff_existsUnique (blocks := blocks) (K := K) (h := h)
      D.1 prefixBits).mp accepted.selectors
    have passing := accepted.declaration select sel
    have slen (sym : Symbols d) :
        ((raw sym).drop (width sym)).length = subtotals itemRow (crossCount b s select) D.1
          (Sym2.mk sym.val.1 sym.val.2) D.1 := by
      rw [List.length_drop,accepted.lengths,← passing.1]
      exact Nat.add_sub_cancel_left ..
    let payload (sym : Symbols d) := (rowCrossEquiv b s select D.1 sym).symm
      ⟨(raw sym).drop (width sym),slen sym⟩
    let a : DeclaredShared blocks b h K s D := ⟨⟨select,passing⟩,payload⟩
    have emits : sharedWords D a = raw := by
      funext sym
      have suffix := congrArg Subtype.val ((rowCrossEquiv b s select D.1 sym).apply_symm_apply
        ⟨(raw sym).drop (width sym),slen sym⟩)
      change commonSelectors select D.1 sym ++ (rowCrossKeys b s select D.1 sym).map (payload sym) = _
      change (rowCrossKeys b s select D.1 sym).map (payload sym) = (raw sym).drop (width sym) at suffix
      rw [← sel sym,suffix]
      exact List.take_append_drop ..
    refine ⟨a,emits,?_⟩
    rintro ⟨⟨select',passing'⟩,pay'⟩ he
    let a' : DeclaredShared blocks b h K s D := ⟨⟨select',passing'⟩,pay'⟩
    have hsel := unique select' (fun sym => by
      change (raw sym).take (width sym) = _
      rw [← congrFun he sym]
      exact sharedPrefix D a' sym)
    subst select'
    have eq : pay' = payload := by
      funext sym
      apply (rowCrossEquiv b s select D.1 sym).injective
      apply Subtype.ext
      have hh := congrArg (List.drop (width sym)) (congrFun (he.trans emits.symm) sym)
      exact (sharedSuffix D _ sym).symm.trans (hh.trans (sharedSuffix D a sym))
    subst pay'
    rfl
  · rintro ⟨a,he,_⟩
    exact he ▸ sharedWords_accept D a

/-- Bijection used to replace the sum over passing physical shared words with the sum over the mathematical payloads. -/
noncomputable def declaredSharedEquiv (blocks b h K s : ℕ) (D : LengthDeclaration n d) :
    DeclaredShared blocks b h K s D ≃ {raw : Symbols d → List Bool // AcceptsShared blocks b h K s D raw} := by
  refine Equiv.ofBijective (fun a => ⟨sharedWords D a,sharedWords_accept D a⟩) ⟨?_,?_⟩
  · intro a a' he
    have ha := (sharedWords_iff D (sharedWords D a)).mp (sharedWords_accept D a)
    exact ha.unique rfl (congrArg Subtype.val he).symm
  · intro raw
    obtain ⟨a,he,_⟩ := (sharedWords_iff D raw.val).mp raw.property
    exact ⟨a,Subtype.ext he⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterRawPacket

/-! # A returning packet validates its raw selector independently of the crossing data -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.OwnedVertex Physical Physical.VertexIndex VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem body_noSelector (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) :
    Mode.selector ∉ bodyModes b s u i owner := by
  intro member
  obtain ⟨pos,mem,eqn⟩ := List.mem_map.mp member
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem
  change (ownedPosition u i owner (fun _ _ => false) (fun _ _ => false) ((bodyOrder n b h s).symm k)).digit.mode = .selector at eqn
  generalize hc : (bodyOrder n b h s).symm k = slot at eqn
  cases slot with
  | inl q => rcases q with ⟨e,j⟩; simp only [ownedPosition] at eqn; split_ifs at eqn <;> cases eqn
  | inr q => rcases q with ⟨e,j⟩; simp only [ownedPosition] at eqn; split_ifs at eqn <;> cases eqn

private theorem decodeOwner_valid (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (r : Bank w) (m : Memory w) (base : ℕ) (owner : OwnerInput (K := K) (h := h) p i high r)
    (addr : readings r 24 = base) (two : 2 < 2^w) (room : base+selectorWidth n K h ≤ 2^w)
    {es t mt} (run : Runs pub mac decodeOwner r m es t mt) :
    SelectorRead.Valid (readings m) base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
  obtain ⟨y,my,_,_,_,setup,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨_,_,_,_,_,read,_⟩ := Runs.seq_iff.mp rest
  have prim := effect_runs pub mac false r m selectorShape (by decide)
  obtain ⟨_,eqR,eqM⟩ := setup.unique_of_deterministic (by decide) prim
  subst y
  subst my
  have count : Fintype.card (Selector n K h) ≤ 2^w := owner.count.symm.le.trans (r 9).isLt.le
  have fit := Nat.clog_le_of_le_pow count
  let first := effect false r m selectorShape
  have p24 : readings first.bank 24 = base := addr
  have p41 : readings first.bank 41 = selectorWidth n K h := owner.bits
  have p42 : readings first.bank 42 = Fintype.card (Selector n K h) := owner.count
  exact ((SelectorRead.reader_run first.bank m base _ _ p24 p41 p42 two fit room).sound read).1

/-- Every return of the complete packet callback accepts the actual raw
selector chunk, advances exactly that selector cursor, and stores the recovered
selector rank. The body may copy arbitrary words from any crossing pointer. -/
theorem rawPacket_return (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (bs : List Bool) (len : bs.length = selectorWidth n K h) (sel base : ℕ)
    (r : Bank w) (m : Memory w) (owner : OwnerInput (K := K) (h := h) p i high r)
    (rsel : r 36 = word w sel) (addr : readings r 24 = base)
    (keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base+bankWidth n b h K s ≤ 2^w) (input : Resident src m sel bs)
    (off : ∀ j < bs.length, base+j ∉ src) {es t mt}
    (run : Runs pub mac (ownedPacket n b h K s) r m es t mt) :
    ∃ u : Selector n K h, bs = selectorStream u ∧ SelectorRead.Stored (readings mt) base u ∧
      t 36 = word w (sel+selectorWidth n K h) ∧ (∀ j : Reg, j.val < 36 → t j = r j) ∧
      ∀ x, x < base ∨ base+bankWidth n b h K s ≤ x → mt x = m x := by
  have span : selectorWidth n K h+bodyWidth n b h s = bankWidth n b h K s := by
    simp only [bodyWidth,bankWidth,supplyBase,Nat.add_assoc]
  have prefixRoom : base+selectorWidth n K h ≤ 2^w := by omega
  have one := (Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt keys)
  have two : 2 < 2^w := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n+1)).trans_lt
    ((le_max_right ..).trans_lt keys)
  let c : Cursor := ⟨sel,(r 37).val,base⟩
  obtain ⟨a,fs,copied,hcursor,low⟩ := rawCopy_run (pub := pub) (mac := mac) src c bs len r m rsel
    (Fin.ext (word_val _ _ (r 37).isLt).symm)
    (Fin.ext (addr.trans (word_val _ _ (addr ▸ (r 24).isLt)).symm))
    input (fun j hj => ⟨off j hj,by change base+j < _; omega⟩)
  let img := rawImage bs base m
  obtain ⟨y,my,_,_,_,head,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨v,mv,_,_,_,copy,decode⟩ := Runs.seq_iff.mp head
  have det : (copySelectors n K h).deterministic = true := (Bool.and_eq_true_iff.mp ownedPrefix_deterministic).1
  obtain ⟨_,eqR,eqM⟩ := copy.unique_of_deterministic det copied
  subst v
  subst mv
  have stable (j : Reg) (hj : j.val < 36) : a j = r j :=
    low j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,59,60] : List Reg)) j hj)
  have en : OwnerInput (K := K) (h := h) p i high a := by
    obtain ⟨hu,ho,hg,hi,hn,hb,hk⟩ := owner
    constructor <;> apply Eq.trans (congrArg Fin.val (stable _ (by decide))) <;> assumption
  have a24 := (congrArg Fin.val (stable 24 (by decide))).trans addr
  have valid := decodeOwner_valid p i high a img base en a24 two prefixRoom decode
  obtain ⟨u,spelled,stored⟩ := rawImage_selector len one valid
  obtain ⟨z,gs,canonical,_,_,key,place,side,keep⟩ := decodeOwner_run (pub := pub) (mac := mac)
    p i high u a img base en a24 stored keys prefixRoom
  obtain ⟨_,eqR,eqM⟩ := decode.unique_of_deterministic (by decide) canonical
  subst y
  subst my
  have preserved (j : Reg) (hj : j.val < 39 ∨ j=59) :=
    keep j ((by decide : ∀ j : Reg, j.val < 39 ∨ j=59 → j ∉ decodeScratch) j hj)
  have d1 := (preserved 59 (by decide)).trans hcursor.2.2.2
  obtain ⟨ds,modes,_,endReg,endMem⟩ := (scatterPacket_iff u i (ownerBit i p.1.2 high) z img d1 key place side keys).mp tail
  let init := Function.update z (58 : Reg) 0
  have count : ds.length = bodyWidth n b h s := by
    simpa only [bodyModes,bodyPositions,List.length_map,List.length_ofFn] using congrArg List.length modes
  have frame := result_frame ds init img (base+bs.length) d1
    ((preserved 38 (by decide)).trans hcursor.2.2.1) (by omega)
  have none := modes ▸ body_noSelector (b := b) (s := s) u i (ownerBit i p.1.2 high)
  refine ⟨u,spelled,?_,?_,?_,?_⟩
  · intro j
    have hbefore : base+j.val < base+bs.length := by rw [len]; exact Nat.add_lt_add_left j.isLt _
    exact (congrArg Fin.val ((congrFun endMem _).trans (frame.2.2.1 _ (.inl hbefore)))).trans (stored j)
  · rw [endReg,frame.2.2.2 none]
    exact len ▸ (preserved 36 (by decide)).trans hcursor.1
  · intro j hj
    have held := (by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,60] : List Reg) ∧ j ≠ 58) j hj
    exact (congrFun endReg j).trans ((frame.2.1 j held.1).trans
      ((Function.update_of_ne held.2 ..).trans ((preserved j (.inl (by omega))).trans (stable j hj))))
  · intro x hx
    apply (congrFun endMem x).trans
    apply (frame.2.2.1 x (by omega)).trans
    apply image_outside
    rw [List.length_map]
    omega

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterRawPrefixChunks

/-! # Reconstructing the physical selector prefix from the native trial reads

A valid packet trial consumes one fixed-width chunk at the compact rank of
that trial. An invalid trial consumes zero bits. These chunks reconstruct
the entire received selector stream and its decoding, also for width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned RoutingISA.OwnedVertex Tally VPVNP.BurstRAM

variable {n d blocks w : ℕ}

/-- Bits read from the received list at a fixed start and width. -/
def rawChunk (raw : List Bool) (off width : ℕ) : List Bool := (raw.drop off).take width

/-- A completely represented chunk has the native read width. -/
theorem rawChunk_length (raw : List Bool) (off width : ℕ) (fits : off+width ≤ raw.length) :
    (rawChunk raw off width).length = width := by
  simp only [rawChunk,List.length_take,List.length_drop]
  omega

/-- The chunk is present at the physical shared-row base plus its exact offset. -/
theorem Resident.chunk {src : Set ℕ} {m : Memory w} {base : ℕ} {raw : List Bool}
    (res : Resident src m base raw) (off width : ℕ) (bound : off ≤ raw.length) :
    Resident src m (base+off) (rawChunk raw off width) := by
  let preBits := raw.take off
  let suffix := raw.drop off
  let endWords := suffix.drop width
  have split : preBits ++ rawChunk raw off width ++ endWords = raw := by
    simp only [preBits,rawChunk,endWords,suffix,List.append_assoc,List.take_append_drop]
  have slice := Resident.slice preBits (rawChunk raw off width) endWords (split ▸ res)
  simpa only [preBits,List.length_take,Nat.min_eq_left bound] using slice

/-- The exact compact selector interval of one native packet trial. -/
def selectorChunk (K h : ℕ) (raw : List Bool) (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) : List Bool :=
  rawChunk raw (selectedPrefix (blocks := blocks) i pair t.val * selectorWidth n K h) (selectorWidth n K h)

/-- Every valid trial's selector interval is in range in the received fixed-width row. -/
theorem selectorChunk_fits (K h : ℕ) (raw : List Bool) (i : Fin (n+1)) (pair : Symbols d)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (t : Fin (packetTrials n d blocks)) (ht : packetTrialValid t) :
    selectedPrefix (blocks := blocks) i pair t.val * selectorWidth n K h + selectorWidth n K h ≤ raw.length := by
  rw [len,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (selectedPrefix_capacity i pair t ht)

/-- The compact counter advances exactly on valid native trials. -/
theorem selectedPrefix_next (i : Fin (n+1)) (pair : Symbols d) (t : Fin (packetTrials n d blocks)) :
    selectedPrefix (blocks := blocks) i pair (t.val+1) = selectedPrefix (blocks := blocks) i pair t.val +
      (if packetTrialValid t then 1 else 0) := by
  unfold selectedPrefix
  rw [Finset.sum_range_succ]
  by_cases good : packetTrialValid t <;> simp [packetAtNat,packetTrial,t.isLt,good]

/-- The actual common prefix of a row is fixed by the chunks consumed at all
valid native trials. The accumulator skips invalid trials in their native order. -/
theorem raw_eq_commonSelectors_of_chunks {K h : ℕ} (u : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t),
      selectorChunk K h raw i pair t = selectorStream (u (packetRowEquiv i pair ⟨t,ok⟩).val)) :
    raw = commonSelectors u i pair := by
  let emit (t : Fin (packetTrials n d blocks)) := (packetTrial i pair t).toList.flatMap (selectorStream ∘ u)
  let off (k : ℕ) := selectedPrefix (blocks := blocks) i pair k * selectorWidth n K h
  have pre (k : ℕ) (hk : k ≤ packetTrials n d blocks) : raw.take (off k) = trialPrefix emit k := by
    induction k with
    | zero => simp [off,selectedPrefix,trialPrefix]
    | succ k ih =>
      let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
      rw [show k+1 = t.val+1 from rfl,trialPrefix_step emit t]
      by_cases ok : packetTrialValid t
      · have inc : off (t.val+1) = off t.val + selectorWidth n K h := by
          simp only [off,selectedPrefix_next,ite_eq_left ok,Nat.add_mul,Nat.one_mul]
        rw [inc,List.take_add,ih (by omega)]
        change trialPrefix emit t.val ++ selectorChunk K h raw i pair t = trialPrefix emit t.val ++ emit t
        rw [chunks t ok]
        simp only [emit,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,Function.comp_apply]
      · have skip : off (t.val+1) = off t.val := by simp only [off,selectedPrefix_next,ite_eq_right ok,Nat.add_zero]
        rw [skip,ih (by omega)]
        change trialPrefix emit t.val = trialPrefix emit t.val ++ emit t
        simp only [emit,packetTrial,dite_eq_right ok,Option.toList_none,List.flatMap_nil,List.append_nil]
  have all := pre _ le_rfl
  rw [show off (packetTrials n d blocks) = raw.length from (congrArg (· * selectorWidth n K h)
    (selectedPrefix_end i pair)).trans len.symm,List.take_length,trialPrefix_full] at all
  simpa only [commonSelectors,packetVisits,List.filterMap_eq_flatMap_toList,List.flatMap_assoc,emit] using all

/-- Per-trial physical witnesses, including any observed packet-bank property,
glue to a single selector function on this row. Extending it to packets in
other rows uses the same valid trial ordinal, even when there are no selectors. -/
theorem exists_selectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (P : Packet n d blocks → Selector n K h → Prop)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t), ∃ x : Selector n K h,
      selectorChunk K h raw i pair t = selectorStream x ∧ P (packetRowEquiv i pair ⟨t,ok⟩).val x) :
    ∃ u : Packet n d blocks → Selector n K h, raw = commonSelectors u i pair ∧
      ∀ p : {p : Packet n d blocks // p.1.1 i = pair}, P p.val (u p.val) := by
  classical
  choose x hit holds using chunks
  let rank (p : Packet n d blocks) := (packetRowEquiv i (p.1.1 i)).symm ⟨p,rfl⟩
  let u (p : Packet n d blocks) := x (rank p).val (rank p).property
  have here (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
      u (packetRowEquiv i pair t).val = x t.val t.property := by
    have back : rank (packetRowEquiv i pair t).val = t := (packetRowEquiv i pair).symm_apply_apply t
    exact congrArg (fun z => x z.val z.property) back
  refine ⟨u,raw_eq_commonSelectors_of_chunks u i pair raw len (fun t ok => (hit t ok).trans
    (congrArg selectorStream (here ⟨t,ok⟩)).symm),?_⟩
  intro p
  obtain ⟨t,rfl⟩ := (packetRowEquiv i pair).surjective p
  rw [here]
  exact holds t.val t.property

/-- Accepted per-trial chunks make the literal row decoder succeed on the whole incoming prefix. -/
theorem decodeSelectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)), packetTrialValid t → ∃ x : Selector n K h,
      selectorChunk K h raw i pair t = selectorStream x) :
    (decodeSelectors n K h (packetVisits blocks i pair).length raw).isSome := by
  obtain ⟨u,rfl,_⟩ := exists_selectors_of_chunks i pair raw len (fun _ _ => True)
    (fun t ok => (chunks t ok).imp (fun _ eq => ⟨eq,trivial⟩))
  rw [commonSelectors_decode]
  rfl


/-- The native trial checks over all strict rows determine exactly one global
selector tuple, including when the declared alphabet has no strict pairs. -/
theorem unique_selectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (raw : Symbols d → List Bool)
    (len : ∀ pair, (raw pair).length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ pair (t : Fin (packetTrials n d blocks)), packetTrialValid t → ∃ x : Selector n K h,
      selectorChunk K h (raw pair) i pair t = selectorStream x) :
    ∃! u : Packet n d blocks → Selector n K h, ∀ pair, raw pair = commonSelectors u i pair :=
  (validPrefixes_iff_existsUnique i raw).mp (fun pair => decodeSelectors_of_chunks i pair (raw pair)
    (len pair) (chunks pair))

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end
