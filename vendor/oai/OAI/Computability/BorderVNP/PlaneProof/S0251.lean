module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0243
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0119

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativePreparedRoute

/-! # Native argument preparation after the true routing choices

A successful deterministic public geometry and directory prefix is shared by every
preparation path. Each admitted sender word then gives one route return. Its post-fold
memory and its bank are the input for the physical argument preparation, retaining
any further guesses made by that code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Transmission
open scoped BigOperators Classical

variable {w : ℕ}

/-- Public geometry, interval layout and group emission before the four native routing stages. -/
def beforeRoute (epochs groups : Code) : Code := .block [epochs,Packing.Directory.ISA.program,groups]

private theorem prepare_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (epochs groups arguments : Code) :
    Runs pub mac (prepareExpansion epochs groups arguments) s m es t mt ↔
      Runs pub mac (.seq (beforeRoute epochs groups) (.seq route arguments)) s m es t mt :=
  Runs.block_append_iff (a := [epochs,Packing.Directory.ISA.program,groups]) (b := [route,arguments])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

variable (epochs groups arguments : Code) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (pre : Runs pub mac (beforeRoute epochs groups) s m es t mt)
    (det : (beforeRoute epochs groups).deterministic = true)

include pre det in
/-- On rejected routed inputs, completing the entire argument preparation is impossible. -/
theorem prepare_empty_of_route (empty : IsEmpty (Returns route pub mac t mt)) :
    IsEmpty (Returns (prepareExpansion epochs groups arguments) pub mac s m) := by
  constructor
  rintro ⟨⟨fs,z,mz⟩,r⟩
  obtain ⟨_,_,_,_,_,start,next⟩ := Runs.seq_iff.mp ((prepare_iff epochs groups arguments).mp r)
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic det start
  obtain ⟨u,mu,hs,_,_,rt,_⟩ := Runs.seq_iff.mp next
  exact empty.false ⟨(hs,u,mu),rt⟩

/-- Appending each possible native argument construction to its particular routed
state identifies every complete preparation return, with exact multiplicities. -/
noncomputable def prepareRouteEquiv {B : Type*} (routePaths : B ≃ Returns route pub mac t mt) :
    (Σ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) ≃
      Returns (prepareExpansion epochs groups arguments) pub mac s m := by
  let go (a : Σ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :
      Returns (prepareExpansion epochs groups arguments) pub mac s m :=
    ⟨(es ++ ((routePaths a.1).val.1 ++ a.2.val.1),a.2.val.2),
      (prepare_iff epochs groups arguments).mpr (pre.seq ((routePaths a.1).property.seq a.2.property))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have he : (es++((routePaths a).val.1++x.val.1),x.val.2) =
      (es++((routePaths b).val.1++y.val.1),y.val.2) := congrArg Subtype.val eq
    obtain ⟨h,state⟩ := Prod.mk.inj he
    have same := List.append_cancel_left h
    obtain ⟨ev,reg,mem⟩ := (routePaths a).property.eq_of_shared_events (routePaths b).property same
    have ab : a = b := routePaths.injective (Subtype.ext (Prod.ext ev (Prod.ext reg mem)))
    subst b
    have xy : x = y := Subtype.ext (Prod.ext (List.append_cancel_left same) state)
    subst y
    rfl
  · rintro ⟨⟨fs,z,mz⟩,r⟩
    obtain ⟨_,_,_,_,rfl,start,next⟩ := Runs.seq_iff.mp ((prepare_iff epochs groups arguments).mp r)
    obtain ⟨rfl,rfl,rfl⟩ := pre.unique_of_deterministic det start
    obtain ⟨v,mv,rs,«as»,rfl,rt,ra⟩ := Runs.seq_iff.mp next
    obtain ⟨b,rb⟩ := routePaths.surjective ⟨(rs,v,mv),rt⟩
    have e := congrArg Subtype.val rb
    change (routePaths b).val = (rs,v,mv) at e
    have eqs : (routePaths b).val.2.1 = v := congrArg (fun x => x.2.1) e
    have eqm : (routePaths b).val.2.2 = mv := congrArg (fun x => x.2.2) e
    refine ⟨⟨b,⟨(«as»,z,mz),eqs ▸ eqm ▸ ra⟩⟩,?_⟩
    apply Subtype.ext
    change (es ++ ((routePaths b).val.1 ++ «as»),(z,mz)) = _
    rw [e]

/-- Exact chronological guess and post-state components, including all subsequent
argument-preparation choices after the public and physical routing history. -/
theorem prepareRouteEquiv_val {B : Type*} (routePaths : B ≃ Returns route pub mac t mt)
    (b : B) (x : Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :
    (prepareRouteEquiv epochs groups arguments pre det routePaths ⟨b,x⟩).val =
      (es ++ ((routePaths b).val.1 ++ x.val.1),x.val.2) := rfl

/-- In particular a fitted deterministic typed argument constructor gives a single
complete preparation for each admitted physical sender word. Its actual output bank
and memory are precisely the constructor's output. -/
noncomputable def deterministicPreparationEquiv {B : Type*} (routePaths : B ≃ Returns route pub mac t mt)
    (argDet : arguments.deterministic = true)
    (build : ∀ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :
    B ≃ Returns (prepareExpansion epochs groups arguments) pub mac s m := by
  let choice : B ≃ (Σ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :=
    { toFun b := ⟨b,build b⟩
      invFun p := p.1
      left_inv _ := rfl
      right_inv := fun ⟨b,x⟩ => by
        obtain ⟨he,hr,hm⟩ := (build b).property.unique_of_deterministic argDet x.property
        have eq : build b = x := Subtype.ext (Prod.ext he (Prod.ext hr hm))
        exact congrArg (Sigma.mk b) eq }
  exact choice.trans (prepareRouteEquiv epochs groups arguments pre det routePaths)

/-- The chronological value after deterministic argument initialization. -/
theorem deterministicPreparationEquiv_val {B : Type*} (routePaths : B ≃ Returns route pub mac t mt)
    (argDet : arguments.deterministic = true)
    (build : ∀ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) (b : B) :
    (deterministicPreparationEquiv epochs groups arguments pre det routePaths argDet build b).val =
      (es ++ ((routePaths b).val.1 ++ (build b).val.1),(build b).val.2) := rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorNativeLayout

/-! # Physical descriptor and source invariants for the exterior pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM RationalHitting.StackLanguage

/-- True initial source rows and bits, checked at their absolute addresses. -/
structure Stored {w : ℕ} (m : Memory w) (table tailBase : ℕ) (ss : List Span) (tail : List Bool) : Prop where
  rows : ∀ i : Fin ss.length, Row m (table+3*i.val) ss[i]
  sources : ∀ r ∈ ss, r.Reads m
  reports : CompactWrite.Source m tailBase tail

/-- All real source addresses and exclusive output cursors fit. Each input
interval is disjoint from the complete compact destination. -/
structure Room (w table tailBase dst outLen : ℕ) (ss : List Span) (tail : List Bool) : Prop where
  tableFits : table+3*ss.length<2^w
  sourcesFit : ∀ r ∈ ss, r.source+r.bits.length<2^w
  reportFits : tailBase+tail.length<2^w
  outputFits : dst+outLen<2^w
  tableApart : CompactWrite.Disjoint table (3*ss.length) dst outLen
  sourcesApart : ∀ r ∈ ss, CompactWrite.Disjoint r.source r.bits.length dst outLen
  reportApart : CompactWrite.Disjoint tailBase tail.length dst outLen

/-- The serialized contribution of one interval before the remaining list. -/
def recordBits (pos : ℕ) (r : Span) : List Bool :=
  true :: (codeWord (r.start-pos).bits ++ codeWord r.bits)

theorem record_length (pos : ℕ) (r : Span) :
    (recordBits pos r).length=1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length := by
  simp only [recordBits,List.length_cons,List.length_append]; omega

theorem encode_cons (width pos : ℕ) (tail : List Bool) (r : Span) (ss : List Span) :
    encode width tail pos (r::ss)=recordBits pos r++encode width tail r.stop ss := by
  simp only [encode,recordBits,List.cons_append,List.append_assoc]

/-- Removing the first descriptor and its serialized prefix preserves all address bounds. -/
theorem Room.next {w table tb dst k l : ℕ} {r : Span} {ss : List Span} {tail : List Bool}
    (room : Room w table tb dst (k+l) (r::ss) tail) : Room w (table+3) tb (dst+k) l ss tail := by
  have ht := room.tableFits
  simp only [List.length_cons,Nat.mul_succ] at ht
  refine ⟨by omega,fun x hx => room.sourcesFit x (.tail _ hx),room.reportFits,?_,?_,
    fun x hx => (split_apart (room.sourcesApart x (.tail _ hx))).2,(split_apart room.reportApart).2⟩
  · have := room.outputFits
    omega
  · have sep := (split_apart room.tableApart).2
    simp only [List.length_cons,Nat.mul_succ,CompactWrite.Disjoint] at sep ⊢
    omega

theorem Output.unchanged_at {u z : NatState} {bs : List Bool} (effect : Output u bs z)
    {a n j : ℕ} (apart : CompactWrite.Disjoint a n (u.reg 20) bs.length) (lo : a ≤ j) (hi : j<a+n) :
    z.mem j=u.mem j := by
  rw [effect.memory,CellPacketEncode.putDigits_outside _ _ _ _ (by rcases apart with h | h <;> omega)]

/-- Every remaining triple, its original live source, and the raw suffix
survive the exact physical prefix writes. -/
theorem Stored.next {w table tb k : ℕ} {s t : Bank w} {m mt : Memory w} {r : Span} {ss : List Span}
    {tail prefixBits : List Bool} (stored : Stored m table tb (r::ss) tail)
    (room : Room w table tb (readings s 20) (prefixBits.length+k) (r::ss) tail)
    (effect : Output (.ofWords s m) prefixBits (.ofWords t mt)) : Stored mt (table+3) tb ss tail := by
  refine ⟨?_,fun x hx => effect.source (split_apart (room.sourcesApart x (.tail _ hx))).1
    (stored.sources x (.tail _ hx)),effect.source (split_apart room.reportApart).1 stored.reports⟩
  intro i
  have head : Row m (table+3+3*i.val) ss[i] := by
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 3] using stored.rows i.succ
  have saved (j : ℕ) (hj : j<3) : readings mt (table+3+3*i.val+j)=readings m (table+3+3*i.val+j) := by
    apply effect.unchanged_at (split_apart room.tableApart).1
    · omega
    · have bound := i.isLt
      simp only [List.length_cons,Nat.mul_succ]
      omega
  exact ⟨(saved 0 (by decide)).trans head.logical,(saved 1 (by decide)).trans head.physical,
    (saved 2 (by decide)).trans head.length⟩

/-- The exclusive end of every ordered prefix stays in the declared logical bank. -/
theorem ordered_bound {width pos : ℕ} {ss : List Span} (ordered : Ordered width pos ss) : pos ≤ width := by
  induction ss generalizing pos with
  | nil => exact ordered
  | cons r rs ih => exact ordered.1.trans ((Nat.le_add_right ..).trans (ih ordered.2))

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellReportObservationFacts

/-! # Range and size of a genuine observed scalar count word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every stored named scalar is one of the declared report coordinates. -/
def Factor.IDRange (n : ℕ) : Factor → Prop
  | .gadget _ ids => ∀ i ∈ ids, i<n
  | _ => True

theorem Factor.IDBound.range {f : Factor} {n : ℕ} (h : f.IDBound (n-1)) (positive : 0<n) : f.IDRange n := by
  cases f with
  | gadget => intro i hi; exact (h i hi).trans_lt (by omega)
  | _ => trivial

private theorem factor_seen {f : Factor} {n : ℕ} (hf : f.IDRange n) (bank : ℕ → Bool)
    (off copy : ℕ) {o : Bool × Option ℕ} (run : f.observe bank off copy = some o) :
    ∀ i, o.2=some i → i<n := by
  cases f with
  | gadget ws ids =>
    cases ha : ids[word bank (ws.map (off+·))]? with
    | none => simp [Factor.observe,ha] at run
    | some k =>
      have eq := Option.some.inj (show some (false,some k)=some o by simpa only [Factor.observe,ha,Option.map_some] using run)
      subst o
      intro i hki
      have e : k=i := Option.some.inj hki
      exact e ▸ hf k (List.mem_of_getElem? ha)
  | sign ws rs =>
    cases ha : rs[word bank (ws.map (off+·))]? <;> simp only [Factor.observe,ha,Option.map_none,Option.map_some] at run
    all_goals cases run <;> simp
  | truth | unary =>
    simp only [Factor.observe] at run
    split at run <;> cases run
    simp

private theorem list_seen {n : ℕ} (os : List Occurrence) (h : ∀ o ∈ os, o.factor.IDRange n) (bank : ℕ → Bool)
    {out : List (Bool × Option ℕ)}
    (seen : os.mapM (fun o => o.factor.observe bank o.offset o.copy) = some out) :
    (∀ i ∈ out.filterMap Prod.snd, i<n) ∧ out.length=os.length := by
  induction os generalizing out with
  | nil => simp at seen; subst out; simp
  | cons o os ih =>
    cases first : o.factor.observe bank o.offset o.copy with
    | none => simp [List.mapM_cons,first] at seen
    | some a =>
      cases tail : os.mapM (fun o => o.factor.observe bank o.offset o.copy) with
      | none => simp [List.mapM_cons,first,tail] at seen
      | some rest =>
        simp [List.mapM_cons,first,tail] at seen
        subst out
        obtain ⟨ids,length⟩ := ih (fun x hx => h x (.tail _ hx)) tail
        refine ⟨?_,by simp [length]⟩
        intro i hi
        rcases a with ⟨b,tag⟩
        cases tag with
        | none => exact ids i hi
        | some j =>
          rcases List.mem_cons.mp hi with eq|hi
          · exact eq ▸ factor_seen (h o List.mem_cons_self) bank o.offset o.copy first j rfl
          · exact ids i hi

/-- The observed IDs are in the true table directory and each multiplicity
is at most the actual number of factor visits. -/
theorem Directory.observed_range_counts {D : Directory} {n : ℕ}
    (stored : ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.IDRange n) (bank : ℕ → Bool) {out : List (Bool × Option ℕ)}
    (seen : D.guardedObservations bank=some out) :
    (∀ i ∈ out.filterMap Prod.snd, i<n) ∧ ∀ i, (out.filterMap Prod.snd).count i ≤ D.visitCount := by
  have oc (o : Occurrence) (ho : o ∈ D.occurrences) : o.factor.IDRange n := by
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp ho
    cases r with
    | box id base copies stride =>
      change o ∈ (List.range copies).flatMap (fun i => (D.boxes.getD id []).map
        (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hr
      obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨f,hf,e⟩ := List.mem_map.mp hm
      subst o
      by_cases hi : id < D.boxes.length
      · rw [List.getD_eq_getElem _ _ hi] at hf
        exact stored _ (List.getElem_mem hi) f hf
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)] at hf
        cases hf
    | _ => cases hr
  obtain ⟨hr,hl⟩ := list_seen D.occurrences oc bank (Directory.guarded_some.mp seen).2
  refine ⟨hr,fun i => (List.count_le_length ..).trans ?_⟩
  have bound := List.length_filterMap_le Prod.snd out
  rw [hl] at bound
  exact bound.trans_eq D.visitCount_eq.symm

end CellSparse

end BorderVNP
end Computability
end OAI

end
