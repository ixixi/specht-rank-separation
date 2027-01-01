module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0307
public import OAI.Computability.BorderVNP.PlaneProof.S0092
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0308

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeVisitTeams

/-! # The full cube product from actual ordered team vertex lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeVisits

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.VertexIndex
open FiniteDiagonal
open scoped Classical BigOperators
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0307 (ordered_nodup)

variable {n d : ℕ} {Team : Type*} [DecidableEq Team]

/-- The row appended at a true square-table ordinal when the team owns the first symbol. -/
noncomputable def teamRow (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) (q : Fin (d*d)) :
    List (Packet n d blocks × Vertex (n+1)) :=
  let v := TeamRows.pairAt d q
  if owner v.1=t then orderedRow axis blocks v.1 v.2 else []

/-- The exact list of vertices written by the team scan in successive directed row order. -/
noncomputable def teamList (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    List (Packet n d blocks × Vertex (n+1)) :=
  (List.finRange (d*d)).flatMap (teamRow axis blocks owner t)

theorem mem_teamRow (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) (q : Fin (d*d))
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ teamRow axis blocks owner t q ↔ key axis pv=TeamRows.pairAt d q ∧ owner (TeamRows.pairAt d q).1=t := by
  by_cases h : owner (TeamRows.pairAt d q).1=t <;> simp [teamRow,h,mem_orderedRow]

/-- The list is exhaustive on the true grouping-symbol ownership fiber. -/
theorem mem_teamList (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ teamList axis blocks owner t ↔ owner (vertexLabel pv.1 pv.2 axis)=t := by
  simp only [teamList,List.mem_flatMap,List.mem_finRange,true_and,mem_teamRow]
  constructor
  · rintro ⟨q,keyEq,who⟩
    rwa [← keyEq,key_fst] at who
  · intro who
    let q := finProdFinEquiv (key axis pv)
    have keyEq : key axis pv=TeamRows.pairAt d q := (finProdFinEquiv.symm_apply_apply (key axis pv)).symm
    exact ⟨q,keyEq,by rwa [← keyEq,key_fst]⟩

/-- A packet vertex cannot reappear in a different directed row or at a different
dense rank in the same row. This includes the co-located case. -/
theorem teamList_nodup (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    (teamList axis blocks owner t).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => ?_,(List.nodup_finRange (d*d)).imp ?_⟩
  · by_cases h : owner (TeamRows.pairAt d q).1=t
    · simpa only [teamRow,h,ite_true] using ordered_nodup axis blocks (TeamRows.pairAt d q).1 (TeamRows.pairAt d q).2
    · simp [teamRow,h]
  · intro q r ne
    exact List.disjoint_left.mpr fun pv hq hr => ne (finProdFinEquiv.symm.injective
      (((mem_teamRow ..).mp hq).1.symm.trans ((mem_teamRow ..).mp hr).1))

/-- The emitted ordinal is a bijective numbering of the true owned vertex fiber. -/
noncomputable def teamEquiv (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    Fin (teamList axis blocks owner t).length ≃ {pv : Packet n d blocks × Vertex (n+1) // owner (vertexLabel pv.1 pv.2 axis)=t} := by
  let xs := teamList axis blocks owner t
  let f (j : Fin xs.length) : {pv : Packet n d blocks × Vertex (n+1) // owner (vertexLabel pv.1 pv.2 axis)=t} :=
    ⟨xs.get j,(mem_teamList ..).mp (List.get_mem xs j)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact (teamList_nodup axis blocks owner t).injective_get (congrArg Subtype.val h)
  · intro pv
    obtain ⟨j,hj⟩ := List.get_of_mem ((mem_teamList axis blocks owner t pv.val).mpr pv.property)
    exact ⟨j,Subtype.ext hj⟩

/-- Product over the genuine distributed directory, preserving every field entry
at the packet and vertex reached by its true native scan ordinal. -/
theorem team_product [Fintype Team] {R : Type*} [CommMonoid R]
    (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (val : Packet n d blocks × Vertex (n+1) → R) :
    (∏ t : Team, ∏ j : Fin (teamList axis blocks owner t).length, val ((teamList axis blocks owner t).get j)) =
      ∏ pv : Packet n d blocks × Vertex (n+1), val pv := by
  refine Eq.trans (Finset.prod_congr rfl (fun t _ => (teamEquiv axis blocks owner t).prod_comp (fun pv => val pv.val))) ?_
  exact Fintype.prod_fiberwise (fun pv : Packet n d blocks × Vertex (n+1) => owner (vertexLabel pv.1 pv.2 axis)) val

variable {b h K s D blocks : ℕ} {F Sing : Type*} [CommRing F] [Fintype Team]

/-- The scalar actually stored for each owned visit at a fully assigned post-cube term. -/
def selected (entry : TableEntry n b h K s → F) (a : CubeTerm (Packet n d blocks) Sing n b h K s D)
    (pv : Packet n d blocks × Vertex (n+1)) : F :=
  entry (Tally.packetEntry D b s (a.2.2.1 pv.1) pv.2 (a.2.1 pv.1) (a.2.2.2 pv.1))

/-- On the actual selected cube term, the native team products are exactly all the
selected vertex-table factors. The axis and owner can be the public greedy allocation
computed from this term's selectors. -/
theorem cube_product (axis : Fin (n+1)) (owner : Fin d → Team) (entry : TableEntry n b h K s → F)
    (a : CubeTerm (Packet n d blocks) Sing n b h K s D) :
    (∏ t : Team, ∏ j : Fin (teamList axis blocks owner t).length, selected entry a ((teamList axis blocks owner t).get j)) =
      cubeTermWeight (fun _ => entry) (fun _ _ => 1) a := by
  rw [team_product,Fintype.prod_prod_type]
  simp only [cubeTermWeight,one_mul]
  rfl

end FiniteEvaluator.CubeVisits

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamPrivateKeysRows

/-! # Ordered private keys of each actual grouping-symbol view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks b h K s : ℕ} (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))

/-- The local private part of a strict row follows the mixed-radix packet
counter and the native body order within each selected packet. -/
def strictPrivateKeys (b s : ℕ) (pair : Symbols d) (high : Bool) : List (Assignment.BitIndex b s select) :=
  (packetVisits blocks i pair).flatMap fun p => packetPrivateKeys b s select i p high

/-- The endpoint's packet scan contains exactly its own physical private bits. -/
theorem strictPrivateKeys_mem (b s : ℕ) (pair : Symbols d) (high : Bool) (k : Assignment.BitIndex b s select) :
    k ∈ strictPrivateKeys select i b s pair high ↔ privateView i k = some (symbolView pair high) := by
  simp only [strictPrivateKeys,List.mem_flatMap,mem_packetVisits,packetPrivateKeys_mem,privateView_strict]

/-- No two packets in a directed row share a private bit identity. -/
theorem strictPrivateKeys_nodup (b s : ℕ) (pair : Symbols d) (high : Bool) :
    (strictPrivateKeys select i b s pair high).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun p _ => packetPrivateKeys_nodup b s select i p high,(packetVisits_nodup blocks i pair).imp ?_⟩
  intro p q ne
  exact List.disjoint_left.mpr fun k hp hq => ne (congrArg Prod.fst (Option.some.inj
    (((packetPrivateKeys_mem ..).mp hp).symm.trans ((packetPrivateKeys_mem ..).mp hq))))

/-- On the diagonal the private loop emits one guess for each selected
singleton slot. In a strict row only the packet body has private positions. -/
def rowPrivateKeys (b s : ℕ) (v : Fin d × Fin d) : List (Assignment.BitIndex b s select) :=
  if lo : v.1 < v.2 then strictPrivateKeys select i b s ⟨v,lo⟩ false
  else if hi : v.2 < v.1 then strictPrivateKeys select i b s ⟨v.swap,hi⟩ true
  else (singleVisits blocks (h*b) i v.1 v.2).map Sum.inl

/-- A private physical bit appears in precisely its directed row. -/
theorem rowPrivateKeys_mem (b s : ℕ) (v : Fin d × Fin d) (k : Assignment.BitIndex b s select) :
    k ∈ rowPrivateKeys select i b s v ↔ privateView i k = some v := by
  obtain ⟨a,c⟩ := v
  rcases lt_trichotomy a c with lo | rfl | hi
  · exact (show rowPrivateKeys select i b s (a,c) = strictPrivateKeys select i b s ⟨(a,c),lo⟩ false by
      simp [rowPrivateKeys,lo]) ▸ strictPrivateKeys_mem select i b s ⟨(a,c),lo⟩ false k
  · rw [privateView_diagonal]
    simp only [rowPrivateKeys,lt_self_iff_false,dite_false,List.mem_map,mem_singleVisits]
    constructor
    · rintro ⟨z,⟨hs,ht⟩,rfl⟩
      exact ⟨z,rfl,hs,ht⟩
    · rintro ⟨z,rfl,hs,ht⟩
      exact ⟨z,⟨hs,ht⟩,rfl⟩
  · have eq : rowPrivateKeys select i b s (a,c) = strictPrivateKeys select i b s ⟨(c,a),hi⟩ true := by
      simp [rowPrivateKeys,hi,hi.not_gt]
    rw [eq]
    exact strictPrivateKeys_mem select i b s ⟨(c,a),hi⟩ true k

/-- Native trials visit each private position of a directed row at most once. -/
theorem rowPrivateKeys_nodup (b s : ℕ) (v : Fin d × Fin d) : (rowPrivateKeys select i b s v).Nodup := by
  unfold rowPrivateKeys
  split
  · exact strictPrivateKeys_nodup ..
  · split
    · exact strictPrivateKeys_nodup ..
    · exact (singleVisits_nodup ..).map Sum.inl_injective

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderBroadcastRun

/-! # Physical execution of the compact cube header parser

The mode bit, geometry profile, and previous saved common-header copy fix the
source addresses. On a physical broadcast segment the native decoder rejects
precisely the out-of-range fields. Every returned row and total is read from
the shared memory produced by the actual ordinary team instruction sequence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA VPVNP.BurstRAM TeamContraction.JointHeader

variable {n d cap w : ℕ}

/-- Execute the parser on the actual copied common header. The native test
accepts exactly the legal raw coordinate and entry values, and its concrete
memory image supplies the physical declaration arrays and their sums. -/
theorem program_from_copy (f : Broadcast n d cap) (geometry : List Bool) (claims : List (List Bool))
    (extra header saved dense totals : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w)
    (copied : FlatAt m saved (TeamContraction.JointHeader.padded
      (TeamContraction.JointHeader.spelling (geometry++spelling f) claims) extra)) :
    let source := saved+1+geometry.length
    let l := layout n d cap header source dense totals
    0 < w → HeaderDecode.Fits l w → HeaderDecode.AtFrame l (readings pub) (readings m) →
      (pub 0).val+63 < 2^w → header+12 < 2^w → totals+(n+1) ≤ 2^w →
      (dense+l.entries ≤ totals ∨ totals+(n+1) ≤ dense) →
      (header+5 < totals ∨ totals+(n+1) ≤ header+5) → d*d*cap < 2^w →
      TestRun pub mac HeaderDecode.program r m (HeaderDecode.cost l + HeaderTotals.cost (n+1) (d*d))
        (readCode (n+1) f.1 < n+1 ∧ ∀ pair j, readCode (cap+1) (f.2 pair j) < cap+1)
        (fun z => z.mem = l.finalImage (readings m) ∧ z.mem (header+5) = readCode (n+1) f.1 ∧
          CubeLengths.StoredRows z.mem dense (fun pair j => readCode (cap+1) (f.2 pair j)) ∧
          ∀ j : Fin (n+1), z.mem (totals+j.val) = ∑ pair, readCode (cap+1) (f.2 pair j)) := by
  intro source l hw fit atFrame primary head dst apart different sum
  have raw : FlatAt m source (spelling f) := from_common_header geometry claims extra copied
  apply (HeaderDecode.program_run (mac := mac) l r m fit atFrame primary head dst apart sum).mono le_rfl
    (valid_iff header source dense totals hw raw)
  intro z image
  rw [image]
  exact ⟨rfl,(l.finalCoordinate _ fit.different different).trans (read_bits (coordinate_bits hw raw)),
    final_rows header source dense totals hw raw apart,final_totals header source dense totals hw raw apart⟩

/-- Only the paper's unique passing raw word can represent a successful cube
length declaration. Conversely that word gives a successful length declaration. -/
theorem word_passes_iff {blocks B K h s : ℕ} (select : Packet n d blocks → Selector n K h)
    (raw : Fin (length n d (declarationCap n d blocks B h s)) → Bool) :
    passesBroadcast B s select ((wordEquiv n d _).symm raw) ↔
      raw = spellingWord (broadcast B s select) := by
  rw [passesBroadcast_iff,Equiv.symm_apply_eq]
  rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end
