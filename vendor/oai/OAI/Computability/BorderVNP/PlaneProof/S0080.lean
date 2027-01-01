module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0055
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0066
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import OAI.Computability.BorderVNP.PlaneProof.S0074
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.Analysis.Complex.Circle
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0017

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteTeamReplay

/-! # Exact field-valued replay leaves

A dictionary key records exactly the binary instructions taken on a bounded stack
execution. Its value is the field element returned by the accepting state. An accepted
zero is a dictionary entry. A rejecting instruction or a timeout has no entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldReplay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K] {F : Type*}

private def consChoice {V : Type*} (b : Bool) : (List Bool × V) ↪ List Bool × V where
  toFun z := (b :: z.1, z.2)
  inj' := by rintro ⟨xs,u⟩ ⟨ys,v⟩ eq; simpa using eq

private theorem disjoint_prefix {V : Type*} (lo hi : Finset (List Bool × V)) :
    Disjoint (lo.map (consChoice false)) (hi.map (consChoice true)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨⟨xs,u⟩,_,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨⟨ys,v⟩,_,eq⟩ := Finset.mem_map.mp hq
  change (true :: ys,v) = (false :: xs,u) at eq
  simp at eq

private theorem mem_prefix {V : Type*} (b : Bool) (bs : List Bool) (v : V)
    (l : Finset (List Bool × V)) :
    (bs,v) ∈ l.map (consChoice b) ↔ ∃ tail, bs = b :: tail ∧ (tail,v) ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨ys,u⟩,hu,he⟩ := Finset.mem_map.mp h
    change (b :: ys,u) = (bs,v) at he
    cases he
    exact ⟨ys,rfl,hu⟩
  · rintro ⟨tail,rfl,h⟩
    exact Finset.mem_map.mpr ⟨(tail,v),h,rfl⟩

/-- Exact choice strings paired with their field output, up to the given tick bound.
The leading choice bit keeps the child dictionaries disjoint. -/
def leaves (C : StackCode K Q) (w : Q → F) : ℕ → Q → Stacks K → Finset (List Bool × F)
  | 0, _, _ => ∅
  | n+1, q, s => match C q with
    | .push i b u => leaves C w n u (Function.update s i (b :: s i))
    | .pop i f => leaves C w n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto u => leaves C w n u s
    | .choose l h => (leaves C w n l s).map (consChoice false) |>.disjUnion
        ((leaves C w n h s).map (consChoice true)) (disjoint_prefix ..)
    | .halt ok => if ok then {([],w q)} else ∅

/-- At a binary row the first consumed bit uniquely determines the child dictionary. -/
theorem mem_choose_iff (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (l h : Q) (op : C q = .choose l h) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w (t+1) q s ↔
      (∃ tail, bs = false :: tail ∧ (tail,v) ∈ leaves C w t l s) ∨
      (∃ tail, bs = true :: tail ∧ (tail,v) ∈ leaves C w t h s) := by
  rw [leaves,op]
  simp only [Finset.mem_disjUnion,mem_prefix]

/-- The sum of the accepting dictionary entries is the native stack field value. -/
theorem paths_eq_sum [Field F] (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q) (s : Stacks K) :
    FieldStack.paths C w t q s = ∑ p ∈ leaves C w t q s, p.2 := by
  induction t generalizing q s with
  | zero => simp [FieldStack.paths, leaves]
  | succ t ih =>
    cases op : C q with
    | choose l h => simp only [FieldStack.paths, leaves, op, ih, Finset.sum_disjUnion, Finset.sum_map]; rfl
    | halt b => cases b <;> simp [FieldStack.paths, leaves, op]
    | _ => simp [FieldStack.paths, leaves, op, ih]

private theorem mem_test_iff [DecidableEq F] (C : StackCode K Q) (w : Q → F)
    (t : ℕ) (q : Q) (s : Stacks K) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w t q s ↔
      (bs,true) ∈ TeamContraction.Replay.leaves C (fun u => decide (w u = v)) t q s := by
  induction t generalizing q s bs with
  | zero => simp [leaves,TeamContraction.Replay.leaves]
  | succ t ih =>
    cases op : C q with
    | choose l h =>
      let check := fun u => decide (w u = v)
      rw [leaves,TeamContraction.Replay.leaves,op]
      change (bs,v) ∈ ((leaves C w t l s).map (consChoice false)).disjUnion
        ((leaves C w t h s).map (consChoice true)) _ ↔
        (bs,true) ∈ (TeamContraction.Replay.leaves C check t l s).map (consChoice false) ∪
          (TeamContraction.Replay.leaves C check t h s).map (consChoice true)
      simp only [Finset.mem_disjUnion,Finset.mem_union,mem_prefix,ih,check]
    | halt b => cases b <;> simp [leaves, TeamContraction.Replay.leaves,op,eq_comm]
    | _ => simp [leaves,TeamContraction.Replay.leaves,op,ih]

/-- A dictionary entry is exactly a native accepting replay at the stated clock, with
all of its choice bits consumed and the indicated scalar returned by its terminal state. -/
theorem mem_leaves_iff (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w t q s ↔ ∃ k < t, ∃ u out,
      StackRuns (replay C) k (q,bs) s (u,[]) out ∧ C u = .halt true ∧ w u = v := by
  classical
  rw [mem_test_iff, TeamContraction.Replay.mem_leaves_iff]
  simp

/-- A complete consumed choice tape determines at most one field output, including zero. -/
theorem output_unique (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) {v v' : F}
    (hv : (bs,v) ∈ leaves C w t q s) (hv' : (bs,v') ∈ leaves C w t q s) : v = v' := by
  obtain ⟨_,_,u,_,run,halt,rfl⟩ := (mem_leaves_iff ..).mp hv
  obtain ⟨_,_,u',_,run',halt',rfl⟩ := (mem_leaves_iff ..).mp hv'
  have he := TeamContraction.Replay.terminal_unique run run'
    (show replay C (u,[]) = .halt true by simp [replay,halt])
    (show replay C (u',[]) = .halt true by simp [replay,halt'])
  exact congrArg w (congrArg Prod.fst he.2.1)

end FieldReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteContraction

/-! # Exact finite-field contractions in §§7–8

The live contraction uses the actual field-valued universal program. A proposed
batch network is substituted at the same exterior slots but summed with an
independent internal assignment. Through adaptive packing the substituted
value becomes the sum of products of the contracted cell tables. Each routed
assignment of a fixed expansion term is counted once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing Diagonal
open VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The batched finite-field tensor of Theorem 3.4, as a bit tensor with one
external port per processor input bit. -/
noncomputable def tensorPower (F : Type*) [Field F] [Fintype F] (n r : ℕ)
    (x : Ports (fun _ : Fin r × Fin n => 1)) : F :=
  ∏ j : Fin r, FPath.U F (fun i => x (j,i) 0)

/-- Restrict the exterior bits of a recursively packed network to a particular
original copy. The remaining indices are its original terminal types and widths. -/
def copyPorts {P : Type} {bits : P → ℕ} (b K : ℕ) : (t : ℕ) →
    Ports (packWidth bits b K t) → PackPorts Unit b K t → Ports bits
  | 0, x, i => fun p => x (i.1,p)
  | t+1, x, i => copyPorts b K t (fun p => x (i.1,p)) i.2

omit [Fintype F] in
/-- Original copies inside a pack have independent internal indices. -/
theorem unshortened_copies {P : Type} {bits : P → ℕ} {D : ℕ}
    (B : ValuedPack F D bits) (b K t : ℕ) (x : Ports (packWidth bits b K t)) :
    (unshortened B b K t).tensor x =
      ∏ i : PackPorts Unit b K t, B.tensor (copyPorts b K t x i) := by
  induction t with
  | zero =>
    calc
      _ = ∏ i : Fin b, B.tensor (fun p => x (i,p)) :=
        Network.parallel_value (fun _ : Fin b => B.1) (fun _ => B.2) x
      _ = _ := by
        change _ = ∏ i : Fin b × Unit, B.tensor (fun p => x (i.1,p))
        rw [Fintype.prod_prod_type]
        simp
  | succ t ih =>
    calc
      _ = ∏ i : Fin K, (unshortened B b K t).tensor (fun p => x (i,p)) :=
        Network.parallel_value (fun _ : Fin K => (unshortened B b K t).1)
          (fun _ => (unshortened B b K t).2) x
      _ = _ := by
        change _ = ∏ i : Fin K × PackPorts Unit b K t, B.tensor (copyPorts b K t (fun p => x (i.1,p)) i.2)
        rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun i _ => ih (fun p => x (i,p))

variable {n r D b K : ℕ}
private abbrev unitBits (n r : ℕ) := fun _ : Fin r × Fin n => 1

/-- With one bit assignment for the shared live links, the exterior values of each
original network copy can be read by the same physical pin layout. -/
noncomputable def live {Wire : Type*} [Fintype Wire] (t : ℕ)
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) : F :=
  ∑ links, ∏ team : PackPorts Unit b K t, tensorPower F n r (copyPorts b K t (inputs links) team)

/-- Substituting a network for each team preserves the live scalar contraction
if and only insofar as the network is used on inputs where the batched identity holds. -/
theorem live_eq_substituted {Wire : Type*} [Fintype Wire] (t : ℕ)
    (B : ValuedPack F D (unitBits n r))
    (computes : ∀ x, B.tensor x = tensorPower F n r x)
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) :
    live t inputs = ∑ substitutedLinks, (unshortened B b K t).tensor (inputs substitutedLinks) := by
  apply Finset.sum_congr rfl
  intro links _
  rw [unshortened_copies]
  exact Finset.prod_congr rfl fun _ _ => (computes _).symm

/-- The exact adaptive history and its independently assigned cell interiors give
the substituted value in the finite-field model. No invertibility of any local
entry, including zero weights, is required. -/
theorem live_eq_cell_expansion {Wire Cell : Type} [Fintype Wire] [Fintype Cell] [DecidableEq Cell]
    (B : ValuedPack F D (unitBits n r)) (computes : ∀ x, B.tensor x = tensorPower F n r x)
    (t : ℕ) (select : ∀ l (child : Fin K → ValuedPack F D (packWidth (unitBits n r) b K l)),
      Shortening.History (parallelPacks child))
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) :
    let epoch := fun l child => replacementProfiles (select l child)
    let H := packHistory (unshortened B b K 0) epoch t
    ∀ (cells : (h : H.Index) → (H.term h).1.Site → Cell)
      (pos : Cell → {x : EuclideanSpace ℝ (Fin D) // ‖x‖ ≤ 1}),
    live t inputs = ∑ links, ∑ h : H.Index,
      let pack := H.term h
      (pack.1.cellNetwork (cells h) pos).value (pack.1.cellTables (cells h) pos pack.2) (inputs links) := by
  intro epoch H cells pos
  rw [live_eq_substituted t B computes]
  apply Finset.sum_congr rfl
  intro links _
  rw [show (unshortened B b K t).tensor (inputs links) =
      ∑ h : H.Index, (H.term h).tensor (inputs links) from
    value_packHistory B epoch (exactEpoch_of_replacements select) t (inputs links)]
  exact Finset.sum_congr rfl fun h _ => (Network.value_cellNetwork _ _ _ _ _).symm

omit [Fintype F] in
/-- The routed header, two checked hops, and padding have exactly one compatible
physical assignment for each fixed contraction term. This also counts the unit term
with its single all-zero padding assignment. -/
theorem sum_routed {R : ℕ} (hR : 2 < R) (width : Fin R → Fin R → ℕ)
    {Header Pad : Type*}
    [Fintype (Routing.Messages hR width Header Pad)] (fixed : Routing.Block R)
    (header : Header) (high payload : Fin R → Fin R → ℕ → Bool) (v : F) :
    (∑ m : Routing.Messages hR width Header Pad,
      if Routing.Checks hR width fixed header high payload m then v else 0) = v := by
  obtain ⟨chosen,ok,unique⟩ := Routing.existsUnique_messages (Pad := Pad) hR width fixed header high payload
  have he m : Routing.Checks hR width fixed header high payload m ↔ m = chosen :=
    ⟨unique m, fun h => h ▸ ok⟩
  simp [he]

/-- Compile one weighted validator for every processor, with its own literal prefix
in the physical input, then evaluate the product over all team and link choices. -/
theorem native_contraction {Port State : Type} [DecidableEq Port] [Fintype Port] [Fintype State]
    (input : Port) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (code : StackCode Port State) (factor terminal : State → F) (start : State) :
    ∃ program : Program, ∀ᶠ n : ℕ in atTop, ∀ (Wire Proc : Type) [Fintype Wire] [Fintype Proc]
      (layout : Proc → Fin n → InputSlot Empty Wire) (tails : Proc → List (InputSlot Empty Wire)),
      (∀ s, List.ofFn (layout s) = (programPrefix program).map InputSlot.literal ++ tails s) →
      (∑ links, ∏ proc, FPath.U F (fun j => (layout proc j).read Empty.elim links)) =
      ∑ links, ∏ proc, FieldStack.productPaths code factor terminal (n^u) start
        (StackCompiler.labeledInput input
          (programPrefix program ++ (tails proc).map (InputSlot.read Empty.elim links))) := by
  obtain ⟨program,hprog⟩ := FieldStack.eventually_product_program input u hu hexp code factor terminal start
  refine ⟨program,?_⟩
  filter_upwards [hprog] with n hn
  intro Wire Proc _ _ layout tails hprefix
  refine Finset.sum_congr rfl fun links _ => Finset.prod_congr rfl fun s _ => ?_
  let word := fun j => (layout s j).read Empty.elim links
  have hr : List.ofFn word = programPrefix program ++ (tails s).map (InputSlot.read Empty.elim links) := by
    change List.ofFn (InputSlot.read Empty.elim links ∘ layout s) = _
    rw [← List.map_ofFn, hprefix s, List.map_append, List.map_map]
    simp [InputSlot.read, Function.comp_def]
  have hlen := congrArg List.length hr.symm
  rw [List.length_ofFn] at hlen
  have h := hn ((tails s).map (InputSlot.read Empty.elim links)) hlen
  rw [← hr] at h ⊢
  change FPath.U F (List.ofFn word).get = _ at h
  simpa only [FPath.U_eq_paths, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] using h

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocalTallies

/-! # Reading per-team tallies after the two ends of a packet are separated -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerSites

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}
    (sites : PowerSites Team Param Gadget b N tags)

/-- The independent incident cable words read by every original site. -/
abbrev LocalEdges (N : Network D P bits) :=
  (v : N.Site) → (e : {e : N.Edge // N.src e = v ∨ N.dst e = v}) → Fin (N.width e.val) → Bool

/-- The external port words read by every original site. -/
abbrev LocalPorts (N : Network D P bits) :=
  (v : N.Site) → (i : {i : P // N.attach i = v}) → Fin (bits i.val) → Bool

variable (edges : LocalEdges N) (ports : LocalPorts N)

/-- The bit at an original weighted unary site after its cable word has been supplied. -/
noncomputable def localUse (t : Team) (p : Param) (j : Fin b) : Bool :=
  let v := sites.site (t,p,j)
  decide ((counters (tags v (edges v) (ports v))).1 ≠ 0)

variable [Fintype Team] [Fintype Param]

/-- The binary powers still form exactly one word per parameter and batch
when different sites receive independent words at former wire ends. -/
theorem sum_local_exponents :
    (∑ v, (counters (tags v (edges v) (ports v))).1) =
      ∑ t, batchExponent (sites.localUse edges ports t) := by
  let localTags : N.Tables (Entry Param Gadget) := fun v _ _ => tags v (edges v) (ports v)
  let frozen : PowerSites Team Param Gadget b N localTags :=
    ⟨sites.site, fun w _ _ => sites.named w _ _, fun v h _ _ => sites.other v h _ _⟩
  exact frozen.sum_exponents (fun _ _ => false) (fun _ _ => false)

variable {Extra E : Type*} [Fintype Extra]
    (extra : Extra → Entry Param Gadget) (owner : N.Site ⊕ Extra → Team)

/-- Assign host and cube entries to their actual owner teams before taking
scalar subtotals. Only the original weighted sites supply parameter bits. -/
noncomputable def localTally : Tally Team Param Gadget b where
  powers := sites.localUse edges ports
  counts t g := ∑ v : {v : N.Site ⊕ Extra // owner v = t},
    (counters (v.val.elim (fun w => tags w (edges w) (ports w)) extra)).2 g

/-- Interpret a passing assigned term, including all the scalar factors
chosen by the independent cube selectors. This formula uses the same
per-team counters read by the entry processor. -/
theorem interpret_local_product [Field E] [Fintype Gadget] (values : Gadget → E)
    (hscalar : ∀ i, (counters (extra i)).1 = 0)
    (hpass : (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) ≠ 0) :
    interpret values ((∏ v, tags v (edges v) (ports v)) * (∏ i, extra i)) =
      monomial (sites.localTally edges ports extra owner).exponents
        ((sites.localTally edges ports extra owner).coefficient values) := by
  let factors : N.Site ⊕ Extra → Entry Param Gadget :=
    Sum.elim (fun v => tags v (edges v) (ports v)) extra
  have hsplit : (∏ v, factors v) = (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) :=
    Fintype.prod_sum_type factors
  rw [← hsplit] at hpass ⊢
  have hp := Finset.prod_ne_zero_iff.mp hpass
  rw [counters_prod factors (fun i => hp i (Finset.mem_univ _)), interpret_passed]
  have hμ : (∑ v, (counters (factors v)).1) = (sites.localTally edges ports extra owner).exponents := by
    rw [Fintype.sum_sum_type]
    simp only [factors, Sum.elim_inl, Sum.elim_inr, hscalar, Finset.sum_const_zero, add_zero]
    exact sites.sum_local_exponents edges ports
  rw [hμ, Finsupp.prod_pow]
  apply congrArg (monomial _)
  unfold Tally.coefficient
  apply Finset.prod_congr rfl
  intro g _
  apply congrArg (fun i : ℕ => values g ^ i)
  rw [Finsupp.finsetSum_apply]
  exact (Fintype.sum_fiberwise owner (fun v => (counters (factors v)).2 g)).symm

/-- The coarse degree budget remains valid for every row of the final packet expansion. -/
theorem local_degree_le :
    (sites.localTally edges ports extra owner).exponents.degree ≤
      Fintype.card Team * Fintype.card Param * (2 ^ b - 1) :=
  exponent_degree_le _

end Diagonal.CellEntries.PowerSites

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenAddressCost

/-!
# Charged length of a simultaneous profile replacement

The joint profile retains the unselected part of the exterior once. Its
other cables partition into hooks and internal profile cables at the
individual seed addresses, including their selector wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A] {H : Type*} [PseudoMetricSpace H] (t : AddressPartition N A)
variable (place : N.Site → H)
variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
variable (sites : ∀ a, (G a).Site → H)

/-- Independent seed networks keep their own site placements. -/
def AddressPartition.parallelSites : (t.parallel G).Site → H :=
  fun v => sites v.1 v.2

/-- The selected old length is the sum over seeds. -/
theorem AddressPartition.selectedLength_sum :
    selectedLength N place t.selected = ∑ a, selectedLength N place (t.part a) := by
  let f := fun c : ↥t.selected => (N.width c.val : ℝ) * dist (place (N.src c.val)) (place (N.dst c.val))
  exact (t.edgeIndex.sum_comp f).symm.trans (Fintype.sum_sigma _)

/-- Internal charged cost of the joint profile is the sum over seed gadgets. -/
theorem AddressPartition.placedCost_parallel :
    placedCost (t.parallel G) (t.parallelSites G sites) = ∑ a, placedCost (G a) (sites a) :=
  Fintype.sum_sigma _

/-- Each endpoint hook belongs to the unique seed that selected its interval. -/
theorem AddressPartition.hookCost_parallel :
    hookCost (t.parallel G) (t.parallelSites G sites) (oldEndpoint N t.selected place) =
      ∑ a, hookCost (G a) (sites a) (oldEndpoint N (t.part a) place) := by
  let f := fun q : N.CutPorts t.selected => (N.cutWidths t.selected q : ℝ) *
    dist (oldEndpoint N t.selected place q) (t.parallelSites G sites ((t.parallel G).attach q))
  refine (t.portIndex.sum_comp f).symm.trans ((Fintype.sum_sigma _).trans ?_)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro q _
  change f (t.includePort a q) = _
  dsimp only [f]
  rw [t.attach_include G a q]
  cases q <;> rfl

/-- One profile's actual charged output: it loses all matched old wires and
pays for all hooks and profile interiors. -/
theorem AddressPartition.chargedLength_parallel (charged : N.Edge → Bool)
    (hc : ∀ a c, c ∈ t.part a → charged c = true) :
    chargedLength ((N.cut t.selected).sew (t.parallel G))
        (Sum.elim place (t.parallelSites G sites)) (profileCharges N t.selected _ charged) =
      chargedLength N place charged - (∑ a, selectedLength N place (t.part a)) +
        ∑ a, (placedCost (G a) (sites a) + hookCost (G a) (sites a) (oldEndpoint N (t.part a) place)) := by
  have hall (c : N.Edge) (hc' : c ∈ t.selected) : charged c = true := by
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hc'
    exact hc a c ha
  rw [chargedLength_replace N place charged t.selected hall, t.selectedLength_sum place,
    t.placedCost_parallel, t.hookCost_parallel, Finset.sum_add_distrib]

/-- Geometric data selected by the motion and bin at a single seed. -/
structure SeedChart (I : Type*) [Fintype I] (D : ℕ) where
  /-- Half the common length of matched segments. -/
  radius : ℝ
  /-- Directions of the representative orthogonal crossing. -/
  axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ)
  /-- Representative center in the lifted host. -/
  center : HyperbolicHost I

variable {I : Type*} [Fintype I]

/-- Actual host position of an inserted site. -/
noncomputable def SeedChart.atSite (c : SeedChart I D) (z : EuclideanSpace ℝ (Fin D)) :=
  shiftTo c.center (productChart (c.radius • c.axes z))

/-- Canonical endpoint toward which an old slot is hooked. -/
noncomputable def SeedChart.atTerminal (c : SeedChart I D) (q : Fin D × Bool) :=
  shiftTo c.center (productLine (c.axes (antipodalPosition q)) c.radius)

variable {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : A → ℕ)
variable (p : Pack D P bits K) (u : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (u.part a) (j a * m))

/-- Total charged length of the actual network for a joint histogram tuple. -/
noncomputable def combinedLength (oldSites : p.layout.Site → HyperbolicHost I)
    (charged : p.layout.Edge → Bool) (charts : A → SeedChart I D) (q : ProfileCounts e j) : ℝ :=
  let nets := seedNetwork e j u b q
  let host := fun a v => (charts a).atSite ((nets a).position v)
  chargedLength ((p.layout.cut u.selected).sew (u.parallel nets))
    (Sum.elim oldSites (u.parallelSites nets host)) (profileCharges p.layout u.selected _ charged)

/-- For every simultaneous profile, the sewn pack saves a fixed fraction
of the sum of the actually matched old lengths. The constants precede
the pack, seed addresses, subdivisions, and public counts. -/
theorem combinedLength_saving (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {A : Type} [Fintype A] (u : AddressPartition p.layout A)
      (j : A → ℕ) (b : ∀ a, Bundle p.layout (u.part a) (j a * m))
      (oldSites : p.layout.Site → HyperbolicHost I) (charged : p.layout.Edge → Bool)
      (charts : A → SeedChart I D),
      (∀ a, (charts a).radius ∈ Set.Icc (0 : ℝ) h) →
      (∀ a c, c ∈ u.part a → charged c = true) →
      (∀ a (c : ↥(u.part a)), dist (oldSites (p.layout.src c.val)) (oldSites (p.layout.dst c.val)) =
        2*(charts a).radius) →
      (∀ a (q : p.layout.CutPorts (u.part a)), dist (oldEndpoint p.layout (u.part a) oldSites q)
        ((charts a).atTerminal ((b a).terminal q)) ≤ ν/4*(charts a).radius) →
      ∀ q : ProfileCounts e j, combinedLength e j p u b oldSites charged charts q ≤
        chargedLength p.layout oldSites charged - (ν/2) * ∑ a, selectedLength p.layout oldSites (u.part a) := by
  obtain ⟨ν, hν, h, hh, save⟩ := Bundle.paid_host_saving (I := I) e hD hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro P bits p A _ u j b oldSites charged charts hr hc hl hn q
  let nets := seedNetwork e j u b q
  let sites := fun a v => (charts a).atSite ((nets a).position v)
  have hlocal (a : A) : placedCost (nets a) (sites a) +
      hookCost (nets a) (sites a) (oldEndpoint p.layout (u.part a) oldSites) ≤
      selectedLength p.layout oldSites (u.part a) - ν/2 * selectedLength p.layout oldSites (u.part a) := by
    have h' := save (charts a).radius (hr a) p.layout oldSites charged (u.part a) (hc a)
      (j a) (b a) (q a).val (profileCounts_total e j q a) (charts a).axes (charts a).center (hl a) (hn a)
    have hx := chargedLength_replace p.layout oldSites charged (u.part a) (hc a) (nets a) (sites a)
    change chargedLength ((p.layout.cut (u.part a)).sew (nets a)) (Sum.elim oldSites (sites a))
      (profileCharges p.layout (u.part a) (nets a) charged) ≤ _ at h'
    linarith only [hx, h']
  unfold combinedLength
  rw [u.chargedLength_parallel oldSites nets sites charged hc]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ => hlocal a
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  linarith only [ht]

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPowerTransport

/-! # Transporting the original unary sites through public rewiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}

/-- Boolean factors carry no powers of the parse parameters. -/
theorem guard_noPower (ok : Prop) [Decidable ok] :
    (counters (if ok then (1 : Entry Param Gadget) else 0)).1 = 0 := by
  split <;> rfl

/-- An entire packed product of scalar gadget entries has zero parameter tally. -/
theorem scalar_product_noPower {I : Type*} [Fintype I] (position : I → Gadget) :
    (counters (∏ i, gadget (Param := Param) (position i))).1 = 0 := by
  rw [counters_prod (fun i => gadget (Param := Param) (position i)) (fun _ => WithZero.coe_ne_zero)]
  simp [gadget]

/-- All three kinds of local box in a profile preserve the zero parameter
tally. The center and terminals check the shared selector, while the bank
accumulates gadget counts over the selected copies. -/
theorem profile_noPower {E : Type*} [Field E] (e : PaidIdentity E D m)
    (pos : e.Entry → Gadget) (j : ℕ) (h : Fin e.count → ℕ) (first : Fin D × Bool)
    (v : (e.profile j h).Site) (a x) :
    (counters (profileTags (Param := Param) e pos j h first v a x)).1 = 0 := by
  rcases v with ⟨⟩ | u | ⟨k,w⟩
  · exact guard_noPower _
  · exact guard_noPower _
  · exact scalar_product_noPower (I := Fin (h k)) _

namespace PowerSites

variable (sites : PowerSites Team Param Gadget b N tags)

/-- Replacing a bundle of cables by an arbitrary network of scalar factors
preserves the injection of the original unary sites. The claim uses
independent incident inputs even for the two ends of a cut cable. -/
noncomputable def cutSew (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (inner : G.Tables (Entry Param Gadget))
    (hzero : ∀ v z x, (counters (inner v z x)).1 = 0) :
    PowerSites Team Param Gadget b ((N.cut S).sew G)
      ((N.cut S).sewTables G (N.cutTables S tags) inner) where
  site := sites.site.trans Function.Embedding.inl
  named w _ _ := sites.named w _ _
  other v hv z x := by
    rcases v with old | new
    · apply sites.other old _ _ _
      rintro ⟨w,rfl⟩
      exact hv ⟨w,rfl⟩
    · exact hzero new _ _

/-- Splitting a wire into its ordered bands changes only the lookup
of a local input word. The surviving unary vertices retain their names. -/
noncomputable def bands {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J) :
    PowerSites Team Param Gadget b (N.bands label) (N.bandTables label tags) where
  site := sites.site
  named w _ _ := sites.named w _ _
  other v hv _ _ := sites.other v hv _ _

/-- Adding intermediate sites on routed cables creates only equality guards. -/
noncomputable def subdivision (routes : Network.WireRoutes N) :
    PowerSites Team Param Gadget b (N.subdivide routes) (N.subdivideTables routes tags) where
  site := sites.site.trans Function.Embedding.inl
  named w _ _ := sites.named w _ _
  other v hv z x := by
    rcases v with old | new
    · apply sites.other old _ _ _
      rintro ⟨w,rfl⟩
      exact hv ⟨w,rfl⟩
    · exact guard_noPower _

end PowerSites

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzInjectivity

/-!
# Uniform local injectivity of the congruence covers

The base group brings any center into one compact Dirichlet tile. Normality of
each deeper level preserves the subgroup under this conjugation. Properness of
the action bounds the conjugates moving points of the tile a fixed distance,
and the nested congruence groups eventually exclude all those except the identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane
open scoped Pointwise MatrixGroups

/-- For any fixed displacement bound, all sufficiently deep levels exclude nonidentity
translations of that size uniformly over the centers in the hyperbolic plane. -/
theorem eventually_no_short_move (r : ℝ) :
    ∃ l, ∀ d ≥ l, ∀ (u : gamma d) (z : ℍ), dist (gammaSL d u • z) z ≤ r → u = 1 := by
  obtain ⟨R,_,hR⟩ := dirichlet_bounded 1
  let B := Metric.closedBall I (r+R)
  let S := {g : SL(2,ℝ) | (g • dirichlet 1 ∩ B).Nonempty}
  have hS : IsCompact S := ProperSMul.isCompact_setOfPred_inter_nonempty (dirichlet_compact 1)
    (ProperSpace.isCompact_closedBall I (r+R))
  obtain ⟨l,hl⟩ := eventually_identity_on_compact (hS.image continuous_subtype_val)
  refine ⟨l,?_⟩
  intro d hd u z hu
  obtain ⟨v,hv⟩ := exists_mem_dirichlet 1 z
  let w : gamma d := ⟨v.val * u.val * v.val⁻¹, (gammaNormal d).conj_mem _ u.2 _⟩
  have hw : gammaSL d w * gammaSL 1 v = gammaSL 1 v * gammaSL d u := by
    apply Subtype.ext
    change split (↑(v.val*u.val*v.val⁻¹) : Order) * split v.val.val = split v.val.val * split u.val.val
    rw [← map_mul,← map_mul]
    apply congrArg split
    change (((v.val*u.val)*v.val⁻¹)*v.val : Orderˣ).val = (v.val*u.val).val
    rw [mul_assoc (v.val*u.val),inv_mul_cancel,mul_one]
  have hm : gammaSL d w ∈ S := by
    let y := gammaSL 1 v • z
    refine ⟨gammaSL d w • y,⟨y,hv,rfl⟩,?_⟩
    change dist (gammaSL d w • y) I ≤ r+R
    have he : gammaSL d w • y = gammaSL 1 v • (gammaSL d u • z) := by
      change gammaSL d w • (gammaSL 1 v • z) = _
      rw [← mul_smul,hw,mul_smul]
    have he' : dist (gammaSL d w • y) y ≤ r := by
      rw [he]
      exact (dist_smul (gammaSL 1 v) (gammaSL d u • z) z) ▸ hu
    exact (dist_triangle _ y I).trans (add_le_add he' (hR hv))
  have he := hl d hd w ⟨gammaSL d w,hm,rfl⟩
  change v.val * u.val * v.val⁻¹ = 1 at he
  exact Subtype.ext (by simpa [mul_assoc] using congrArg (fun a : Orderˣ => v.val⁻¹*a*v.val) he)

/-- In sufficiently deep quotients no translated copy of an endpoint shortens a distance
inside a ball of a prescribed radius. This is the distance-preservation part of lifting balls. -/
theorem eventually_ball_distances (r : ℝ) :
    ∃ l, ∀ d ≥ l, ∀ (o x y : ℍ), x ∈ Metric.closedBall o r → y ∈ Metric.closedBall o r →
      ∀ u : gamma d, dist x y ≤ dist x (gammaSL d u • y) := by
  obtain ⟨l,hl⟩ := eventually_no_short_move (4*r)
  refine ⟨l,?_⟩
  intro d hd o x y hx hy u
  by_contra! h
  have he : dist x y ≤ r+r := (dist_triangle x o y).trans
    (add_le_add hx (by simpa [dist_comm] using hy))
  have hm : dist (gammaSL d u • y) y ≤ 4*r := by
    have hh := dist_triangle (gammaSL d u • y) x y
    rw [dist_comm (gammaSL d u • y) x] at hh
    linarith
  have h1 := hl d hd u y hm
  simp [h1] at h

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckFrames

/-!
# Modular labels for geometric tiles and finite motion tables

The congruence quotient by left cosets and the frame construction's right
cosets represent exactly the same tile. Normality is essential here: the
correspondence takes each representative to its matrix image, without
inverting it. Thus the group operation in the modular label is compatible
with the correction table of §5.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The faithful matrix parametrization of the base lattice. -/
noncomputable def baseFrame : gamma 1 ≃* lattice 1 :=
  MonoidHom.ofInjective (gammaSL_injective 1)

private theorem mem_frame_iff (d : ℕ) (x : gamma 1) :
    gammaSL 1 x ∈ lattice d ↔ x.val ∈ gamma d := by
  constructor
  · rintro ⟨y,hy⟩
    have he : y.val = x.val := Units.ext (split_injective (congrArg Subtype.val hy))
    exact he ▸ y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩, rfl⟩

/-- The deck group and the geometric frame tile addresses are in bijection
using the image of each integral quaternion representative. -/
noncomputable def deckTileEquiv (d : ℕ) : Deck d ≃ Tile d :=
  Quotient.congr baseFrame.toEquiv (fun x y => by
    rw [QuotientGroup.leftRel_apply,QuotientGroup.rightRel_apply]
    change x.val⁻¹*y.val ∈ gamma d ↔ gammaSL 1 y * (gammaSL 1 x)⁻¹ ∈ lattice d
    rw [← map_inv, ← map_mul, mem_frame_iff]
    exact ⟨(gammaNormal d).mem_comm, (gammaNormal d).mem_comm⟩)

/-- The correspondence on representatives has the same orientation as the
matrix motion in the manuscript. -/
theorem deckTileEquiv_rep (d : ℕ) (x : gamma 1) :
    deckTileEquiv d (x : Deck d) = tile d (baseFrame x) := rfl

/-- Four congruence coordinates test equality of geometric tile labels. -/
theorem tile_eq_iff_address (d : ℕ) (x y : gamma 1) :
    tile d (baseFrame x) = tile d (baseFrame y) ↔
      (addressHom d x).val = (addressHom d y).val := by
  rw [← deckTileEquiv_rep, ← deckTileEquiv_rep, (deckTileEquiv d).injective.eq_iff,
    ← (deckAddress_injective d).eq_iff, ← Units.val_inj]
  rfl

/-- The finite correction table acts directly on deck labels. -/
noncomputable def motionDeck {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) :
    Deck (d+2*a) → Deck d :=
  (deckTileEquiv d).symm ∘ motionAddress hg hd ∘ deckTileEquiv (d+2*a)

/-- On an integral representative the transported correction has exactly the
geometric output address produced by the full frame formula. -/
theorem motionDeck_rep {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : gamma 1) :
    deckTileEquiv d (motionDeck hg hd (x : Deck (d+2*a))) =
      tile d (correction hg (baseFrame x)) := by
  simp only [motionDeck,Function.comp_apply,Equiv.apply_symm_apply,deckTileEquiv_rep,
    motionAddress_tile]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzPolygon

/-!
# Geodesic sides of the compact Dirichlet tile

On a bounded neighborhood of the closed tile, only finitely many translates of
the base site can contribute a bisector. The hyperbolic bisectors in upper
half-plane coordinates are vertical lines or circles with center on the real axis.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set UpperHalfPlane

/-- The boundary of the tile lies on finitely many bisectors to distinct translated sites. -/
theorem dirichlet_frontier_bisectors (l : ℕ) :
    ∃ s : Finset (gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧
      ∀ z ∈ frontier (dirichlet (l+1)), ∃ u ∈ s, dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  obtain ⟨r,_,hr⟩ := dirichlet_bounded (l+1)
  let b := r + 1
  let K := Metric.closedBall I (2*b)
  have hf := finite_sites (l+1) (ProperSpace.isCompact_closedBall I (2*b))
  let s := hf.toFinset.erase 1
  have hs (u : gamma (l+1)) : u ∈ s ↔ u ≠ 1 ∧ dist (gammaSL (l+1) u • I) I ≤ 2*b := by
    rw [Finset.mem_erase,hf.mem_toFinset]; rfl
  refine ⟨s,fun u hu => (hs u).mp hu |>.1,?_⟩
  intro z hz
  have hzD : z ∈ dirichlet (l+1) := by
    have h := frontier_subset_closure hz
    rwa [(dirichlet_compact _).isClosed.closure_eq] at h
  by_contra! no
  let U : Set ℍ := Metric.ball I b ∩ ⋂ u ∈ s, {v : ℍ | dist v I < dist v (gammaSL (l+1) u • I)}
  have hopen : IsOpen U := Metric.isOpen_ball.inter (s.finite_toSet.isOpen_biInter
    (fun _ _ => isOpen_lt (by fun_prop) (by fun_prop)))
  have hmem : z ∈ U := by
    refine ⟨(hr hzD).trans_lt (lt_add_one r),?_⟩
    exact mem_iInter₂.mpr fun u hu => lt_of_le_of_ne (hzD u) (no u hu)
  have hsub : U ⊆ dirichlet (l+1) := by
    intro v hv u
    by_cases hu : u ∈ s
    · exact (mem_iInter₂.mp hv.2 u hu).le
    by_cases he : u = 1
    · simp [he]
    have hd : 2*b < dist (gammaSL (l+1) u • I) I :=
      lt_of_not_ge (fun h => hu ((hs _).2 ⟨he,h⟩))
    have ht := dist_triangle I v (gammaSL (l+1) u • I)
    have hball : dist v I < b := hv.1
    rw [dist_comm I v,dist_comm I (gammaSL (l+1) u • I)] at ht
    linarith
  exact hz.2 (interior_maximal hsub hopen hmem)

private theorem bisector_equation {w z : ℍ} (h : dist z I = dist z w) :
    w.im*(z.re^2+z.im^2+1) = (z.re-w.re)^2 + z.im^2 + w.im^2 := by
  have e := congrArg Real.cosh h
  rw [cosh_dist',cosh_dist',I_re,I_im,sub_zero,one_pow,mul_one] at e
  field_simp [z.im_ne_zero,w.im_ne_zero] at e
  linarith only [e]

/-- Distinct-site bisectors are geodesic lines in the upper half-plane model. -/
theorem bisector_line_or_circle {w : ℍ} (hw : w ≠ I) :
    (∃ a : ℝ, ∀ z : ℍ, dist z I = dist z w → z.re = a) ∨
    (∃ a R : ℝ, 0 < R ∧ ∀ z : ℍ, dist z I = dist z w →
      (z.re-a)^2 + z.im^2 = R^2) := by
  by_cases hy : w.im = 1
  · left
    have hx : w.re ≠ 0 := by
      intro h
      apply hw
      exact UpperHalfPlane.ext (Complex.ext (h.trans I_re.symm) (hy.trans I_im.symm))
    refine ⟨w.re/2,fun z h => ?_⟩
    have e := bisector_equation h
    rw [hy] at e
    have prod : w.re * (z.re - w.re/2) = 0 := by linarith only [e]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left hx)
  · right
    let t := w.im - 1
    let k := w.re/t
    have ht : t ≠ 0 := sub_ne_zero.mpr hy
    have hp : 0 < w.im*(1+k^2) := mul_pos w.im_pos (by positivity)
    refine ⟨-k,Real.sqrt (w.im*(1+k^2)),Real.sqrt_pos.mpr hp,?_⟩
    intro z h
    rw [Real.sq_sqrt hp.le]
    have e := bisector_equation h
    dsimp [k]
    field_simp [ht]
    dsimp [t]
    linear_combination (w.im-1) * e

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFrameCoordinates

/-! # Position and fiber coordinates for real special-linear frames

The standard section of the action at `I` has positive diagonal. The remaining matrix
fixes `I` and is precisely a unit complex rotation. This circle is the double cover of the
physical unit tangent circle; a fiber parameter `w` rotates a tangent vector by `w²`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix UpperHalfPlane

/-- Standard orthogonal matrices fixing `I` in the upper half plane. -/
noncomputable def spin (w : Circle) : SL :=
  ⟨!![(w : ℂ).re, (w : ℂ).im; -(w : ℂ).im, (w : ℂ).re], by
    simpa [Matrix.det_fin_two, Complex.normSq_apply] using w.normSq_coe⟩

/-- Multiplication on the rotation circle agrees with multiplication of its frame matrices. -/
theorem spin_mul (a b : Circle) : spin (a*b) = spin a * spin b := by
  apply Subtype.ext
  change (spin (a*b) : Mat) = (spin a : Mat) * (spin b : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- A point in the rotation fiber fixes `I`. -/
theorem spin_fixes_I (w : Circle) : spin w • I = I := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero (spin w) I)]
  simp [spin]
  ring_nf
  simp

/-- The stabilizer equation over the complex numbers determines both diagonal and
both off-diagonal entries of the matrix. -/
private theorem stabilizer_entries (g : SL) (h : g • I = I) :
    g 1 1 = g 0 0 ∧ g 1 0 = -g 0 1 := by
  have he := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero g I)] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [Complex.mul_re, Complex.mul_im] at hr hi
  constructor <;> linarith

/-- Recover the unit complex number from a matrix in the stabilizer. -/
noncomputable def spinOf (g : SL) (hg : g • I = I) : Circle :=
  ⟨⟨g 0 0, g 0 1⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    have h := g.property
    rw [Matrix.det_fin_two] at h
    obtain ⟨hd,hc⟩ := stabilizer_entries g hg
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at h
    rw [hd,hc] at h
    have hs : Complex.normSq (⟨g 0 0, g 0 1⟩ : ℂ) = 1 := by simpa [Complex.normSq_apply] using h
    rw [Complex.normSq_eq_norm_sq] at hs
    nlinarith [norm_nonneg (⟨g 0 0, g 0 1⟩ : ℂ)]⟩

/-- Extracting the circle coordinate and forming its matrix recovers the stabilizer element. -/
theorem spin_spinOf (g : SL) (hg : g • I = I) : spin (spinOf g hg) = g := by
  obtain ⟨hd,hc⟩ := stabilizer_entries g hg
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, spinOf, hc, hd]

/-- Removing the section from a frame leaves an element of the rotation stabilizer. -/
theorem section_residual_fixes (g : SL) : ((g • I).toSL2R⁻¹ * g) • I = I := by
  rw [mul_smul, inv_smul_eq_iff, toSL2R_smul_I]

/-- Fiber parameter of a real frame, relative to the canonical positive-diagonal section. -/
noncomputable def spinCoordinate (g : SL) : Circle :=
  spinOf ((g • I).toSL2R⁻¹ * g) (section_residual_fixes g)

/-- Reconstruction of a frame from its position and fiber parameter. -/
theorem section_mul_spinCoordinate (g : SL) : (g • I).toSL2R * spin (spinCoordinate g) = g := by
  rw [spinCoordinate, spin_spinOf, mul_inv_cancel_left]

/-- Recovering the fiber parameter is continuous. -/
theorem continuous_spinCoordinate : Continuous spinCoordinate := by
  have h : Continuous fun g : SL => (g • I).toSL2R⁻¹ * g :=
    (continuous_toSL2R.comp (continuous_id.smul continuous_const)).inv.mul continuous_id
  apply Continuous.subtype_mk
  have hm : Continuous fun g : SL => (⟨g 0 0, g 0 1⟩ : ℂ) := by
    have he (g : SL) : (⟨g 0 0, g 0 1⟩ : ℂ) = ↑(g 0 0) + ↑(g 0 1) * Complex.I := by
      apply Complex.ext <;> simp
    simp_rw [he]
    fun_prop
  exact hm.comp h

/-- Continuity of the frame matrix of a unit complex rotation. -/
theorem continuous_spin : Continuous spin := by
  apply Continuous.subtype_mk
  change Continuous fun z : Circle => !![(z : ℂ).re,(z : ℂ).im;-(z : ℂ).im,(z : ℂ).re]
  fun_prop

/-- The real frame group splits as position and a circular fiber. -/
noncomputable def frameCoordinates : SL ≃ₜ ℍ × Circle where
  toFun g := (g • I, spinCoordinate g)
  invFun p := p.1.toSL2R * spin p.2
  left_inv := section_mul_spinCoordinate
  right_inv p := by
    have h : (p.1.toSL2R * spin p.2) • I = p.1 := by rw [mul_smul, spin_fixes_I, toSL2R_smul_I]
    apply Prod.ext h
    apply Circle.coe_injective
    change (spinCoordinate (p.1.toSL2R * spin p.2) : ℂ) = _
    change (⟨(((_ • I).toSL2R)⁻¹ * (p.1.toSL2R * spin p.2)) 0 0,
      (((_ • I).toSL2R)⁻¹ * (p.1.toSL2R * spin p.2)) 0 1⟩ : ℂ) = _
    rw [h, inv_mul_cancel_left]
    rfl
  continuous_toFun := (continuous_id.smul continuous_const).prodMk continuous_spinCoordinate
  continuous_invFun := (continuous_toSL2R.comp continuous_fst).mul (continuous_spin.comp continuous_snd)

/-- Left translation in frame coordinates changes the base point by the Möbius action
and rotates its circle fiber by a factor depending only on the old base point. -/
theorem translate_frameCoordinates (g : SL) (p : ℍ × Circle) :
    frameCoordinates (g * frameCoordinates.symm p) =
      (g • p.1, spinCoordinate (g * p.1.toSL2R) * p.2) := by
  apply frameCoordinates.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change g * (p.1.toSL2R * spin p.2) = (g • p.1).toSL2R * spin (_ * _)
  rw [spin_mul, ← mul_assoc, ← mul_assoc]
  have h := section_mul_spinCoordinate (g*p.1.toSL2R)
  rw [mul_smul, toSL2R_smul_I] at h
  rw [h]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBooleanPowerSites

/-! # Tagged physical unary sites after Boolean input rewiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {X W Param Gadget : Type} {s b : ℕ} [Fintype X] [Fintype W] [Fintype Param]
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)

/-- Integral formal-polynomial entry of each selected binary exponent position. -/
noncomputable def powerWeight (j : Param × Fin b) (z : Bool) : MvPolynomial Param ℤ :=
  if z then MvPolynomial.X j.1 ^ (2^j.2.val) else 1

/-- Named unary factors read the supplying wire. All other physical entries are Boolean checks. -/
noncomputable def powerTags : (layout c weighted).network.Tables (Entry Param Gadget) :=
  fun v a x => if hj : ∃ j, weightSite c weighted j = v then
    let j := hj.choose
    unary j.1 j.2.val (a ⟨weightEdge c weighted j,Or.inr ((weightEdge_dst ..).trans hj.choose_spec)⟩ 0)
  else if (layout c weighted).tables (factor c powerWeight) v a x = 1 then 1 else 0

/-- The tagged entry of the indicated site reads exactly its original count bit. -/
theorem powerTags_at (j : Param × Fin b) (a x) :
    powerTags (Gadget := Gadget) c weighted (weightSite c weighted j) a x =
      unary j.1 j.2.val (a ⟨weightEdge c weighted j, Or.inr (weightEdge_dst ..)⟩ 0) := by
  have h : ∃ t, weightSite c weighted t = weightSite c weighted j := ⟨j,rfl⟩
  have he := (weightSite c weighted).injective h.choose_spec
  simp only [powerTags, dite_eq_left h, he]
  congr 1
  apply congrArg (fun e => a e 0)
  exact Subtype.ext (congrArg (weightEdge c weighted) he)

/-- All fine weight occurrences remain distinct after replacing the visible inputs
with public slots, private interior edges and Boolean constants. -/
noncomputable def powerSites : PowerSites Unit Param Gadget b (layout c weighted).network (powerTags c weighted) where
  site := { toFun := fun w => weightSite c weighted w.2
            inj' := fun _ _ h => Prod.ext (Subsingleton.elim ..) ((weightSite c weighted).injective h) }
  named := by
    rintro ⟨_,p,j⟩ a x
    change (counters (powerTags (Gadget := Gadget) c weighted (weightSite c weighted (p,j)) a x)).1 = 0 ∨
      (counters (powerTags (Gadget := Gadget) c weighted (weightSite c weighted (p,j)) a x)).1 =
        Finsupp.single p (2^j.val)
    rw [powerTags_at]
    cases a ⟨weightEdge c weighted (p,j),Or.inr (weightEdge_dst ..)⟩ 0
    · exact Or.inl rfl
    · exact Or.inr rfl
  other := by
    intro v hv a x
    have h : ¬ ∃ j, weightSite c weighted j = v := fun ⟨j,hj⟩ => hv ⟨((),j),hj⟩
    simp only [powerTags,dite_eq_right h]
    split <;> rfl

/-- The tagged table interpreted over any coefficient ring is exactly the
scalar extension of the corresponding Boolean verifier with integral weights. -/
theorem powerTags_interpret {E : Type*} [CommRing E] (values : Gadget → E) (v a x) :
    interpret values (powerTags c weighted v a x) =
      map (Int.castRingHom E) ((layout c weighted).tables (factor c powerWeight) v a x) := by
  by_cases h : ∃ j, weightSite c weighted j = v
  · obtain ⟨j,rfl⟩ := h
    rw [powerTags_at,interpret_unary,weight_table]
    cases a ⟨weightEdge c weighted j,Or.inr (weightEdge_dst ..)⟩ 0 <;> simp [powerWeight]
  · rcases other_tables_zero_one c weighted powerWeight v (fun j he => h ⟨j,he.symm⟩) a x with hv | hv <;>
      simp [powerTags,h,hv]

/-- Interpretation specializes the entire physical network, summing every private bit. -/
theorem powerTags_value {E : Type*} [CommRing E] (values : Gadget → E) (x : X → Bool) :
    (layout c weighted).network.value (fun v z y => interpret values (powerTags c weighted v z y)) (fun i _ => x i) =
      map (Int.castRingHom E) ((layout c weighted).network.value
        ((layout c weighted).tables (factor c powerWeight)) (fun i _ => x i)) := by
  simp_rw [powerTags_interpret]
  exact Crossing.Network.value_mapTables _ _ _ _

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end
