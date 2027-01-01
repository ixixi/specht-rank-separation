module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0380
public import OAI.Computability.BorderVNP.PlaneProof.S0403
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0400

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalExtractedBirthPredicate

/-! # The predicate recovered from arbitrary raw physical private bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open scoped Classical

variable {J : Type*} (slabs : J → Slab) (mult : J → ℕ)

/-- In each original tile, the guessed fine-wire digits of all copies
are precisely the digits assigned by the independent source witness. -/
def birthPredicate (z : BottomChoices slabs mult) (j : J) (w : ℕ → Bool) : Prop :=
  ∀ (i : Fin (mult j)) (k : Fin (slabs j).guessed), w (i.val*(slabs j).stride+k.val) = z j i k

variable {D ns : ℕ} {P Cell : Type} [Fintype P] [DecidableEq Cell] {widths : P → ℕ}
    (N : Network D P widths) (cell : N.Site → Cell) (siteID : N.Site ↪ Fin ns)
    (state : Site.Programs N) (host : J ↪ N.Site)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type*}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (q : Routed (b:=b) (s:=s) owners)

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)

/-- Actual original-site tape read from the beginning of its own current
staging slab, before validating any of its retained rows. -/
noncomputable def rawBirth (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (v : N.Site) : Fin (state v).birth.work → Bool :=
  let bank := privateStaging N cell size (cell v) (raw (cell v))
  (state v).originalWord (siteWords N cell (cell v) siteID size bank ⟨v,rfl⟩)

omit [DecidableEq Cell] in
/-- Even on malformed, unvalidated work vectors, extracting the bottom
choices fixes exactly the native offset-zero original digits of every
retained site. Fresh sites have the vacuous carried predicate. -/
theorem extracted_compatible (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool) (v : N.Site) :
    let z := extractBottom N cell siteID size owners slabs mult whereAt q raw
    carryPred host (birthPredicate slabs mult z) v (extendWork (rawBirth N cell siteID state raw v)) := by
  intro z j hv
  subst v
  intro i k
  let site := host j
  let loc := retainedLocation N state host slabs mult birthWidth j
  let L := state site
  have fits : k.val < (slabs j).stride := by
    have sfit := (slabs j).fineFits
    have h := k.isLt
    simp only [Slab.stride,Slab.orig,bottomStride]
    omega
  let offset : Fin (slabs j).stride := ⟨k.val,fits⟩
  let ordinal := finProdFinEquiv (i,offset)
  have index : ordinal.val = i.val*(slabs j).stride+k.val := by
    dsimp [ordinal,finProdFinEquiv,offset]
    ac_rfl
  have lim : i.val*(slabs j).stride+k.val < (state site).birth.work :=
    index ▸ ((birthWidth j).symm ▸ ordinal.isLt)
  change (if h : i.val*(slabs j).stride+k.val < (state site).birth.work then
    rawBirth N cell siteID state raw site ⟨_,h⟩ else false) = (BottomLocation.read N cell siteID size loc raw i) offset
  rw [dite_eq_left lim]
  let actual := siteWords N cell (cell site) siteID size (privateStaging N cell size (cell site) (raw (cell site)))
    ⟨site,rfl⟩
  change actual _ = actual _
  apply congrArg actual
  apply Fin.ext
  change i.val*(slabs j).stride+k.val = 0+ordinal.val
  rw [Nat.zero_add]
  exact index.symm

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedHistoryTags

/-! # All original work predicates and birth observations on the terminal history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0298 (move)
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget Hidden : Type} [Field K] [Field E] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {V : ℕ → ℕ → Type} [∀ j i, Fintype (V j i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ t ht, (M t ht).F.SiteRows) {cap : ℕ → ℕ}
    (ports : ∀ t, Port (fan S) P t ↪ Fin (cap t))
    (layout : ∀ t ht, (M t ht).FieldRows (rows t ht) (ports t) (ports (t+1)))
    (y : e.Entry → E) (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)


include layout in
/-- One actual machine step transports its private programs, specialized tags
and retained host map together along the very same dependent profile choice. -/
theorem stepPrivatePrograms_tagModels {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (tags : ∀ j, @Tracked _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp ((c j).val.pack.layout))
    (pred : ∀ j, (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge (ports n) (old j) (@Tracked.tags _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp _ (tags j)) num (pred j))
    (q : (M.epoch n c).Index) :
    TagModels ((M.epoch n c).term q).val.pack.layout ((M.epoch n c).term q).val.rows.edge (ports (n+1))
      (M.stepPrivatePrograms rows (num ∘ pos) hn c old q) (@Tracked.tags _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp _ (EnrichedOuterReplay.advance M y hy pos n c tags q)) num
      (carryPred (enrichedStepHosts M hn c q).site (fun v => pred v.1 v.2)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  let tracks := fun z : Admissible good (n+1) => @Tracked _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp (z.val.pack.layout)
  let models (z : ProfileSum (Admissible good (n+1))) (p : family z) (h : hosts z) (a : ∀ j, tracks (z.term j)) :=
    ∀ j, TagModels (z.term j).val.pack.layout (z.term j).val.rows.edge (ports (n+1)) (p j) (@Tracked.tags _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp _ (a j)) num
      (carryPred (h j).site (fun v => pred v.1 v.2))
  have carry {z t : ProfileSum (Admissible good (n+1))} (e : z=t) (p : family t) (h : hosts t)
      (a : ∀ j, tracks (t.term j)) (ok : models t p h a) :
      models z ((congrArg family e).mpr p) ((congrArg hosts e).mpr h) (move (V:=tracks) e.symm a) := by
    subst t
    exact ok
  have eqn : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  unfold EnrichedOuterReplay.advance
  rw [dite_eq_left hn]
  exact carry eqn ((M n hn).privatePrograms (rows n hn) c old (num ∘ pos))
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames) (EnrichedOuterReplay.emit (M n hn) y hy pos c tags)
    ((M n hn).privatePrograms_tagModels (rows n hn) (ports n) (ports (n+1)) (layout n hn) y hy pos num c old tags pred prior) q

variable (bottom : Admissible good 0) (progs : Site.Programs bottom.val.pack.layout)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)
    (condition : Hidden → bottom.val.pack.layout.Site → (ℕ → Bool) → Prop)
    (seed : ∀ h, TagModels bottom.val.pack.layout bottom.val.rows.edge (ports 0) progs (base h).tags num (condition h))

include layout seed in
/-- Every original private birth obeys exactly its own copy's predicate throughout
the complete attained public history, on the physical sparse edge and port names. -/
theorem historyPrivatePrograms_tagModels (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index)
    (z : Fin ((fan S)^n) → Hidden) :
    let state := ((packHistory bottom M.epoch n).term q).val
    let tag := Outer.term (fun _ (s : Admissible good _) => s.val.pack.layout) bottom M.epoch base
      (EnrichedOuterReplay.advance M y hy pos) n z q
    let names := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) n (fun _ => ())
    let pred := fun v => condition (z (names v).1) (names v).2
    TagModels state.pack.layout state.rows.edge (ports n) (M.historyPrivatePrograms rows (num ∘ pos) bottom progs n hn q)
      (@Tracked.tags _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp _ tag) num (carryPred (enrichedNestedHosts M bottom n hn q).site pred) := by
  induction n with
  | zero =>
    intro state tag names pred v
    exact (seed (z 0) v).congrPred fun g => (carryPred_old (Retains.id bottom.val.pack.layout).site pred v (extendWork g)).symm
  | succ n ih =>
    intro state tag names pred
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c i := H.term (q.1 i)
    let old i := M.historyPrivatePrograms rows (num ∘ pos) bottom progs n h.le (q.1 i)
    let block (i : Fin (fan S)) (j : Fin ((fan S)^n)) := z (copyIndex (fan S) n (i,j))
    let child i := Outer.term (fun _ (s : Admissible good _) => s.val.pack.layout) bottom M.epoch base
      (EnrichedOuterReplay.advance M y hy pos) n (block i) (q.1 i)
    let orig := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) n (fun _ => ())
    let keep i := enrichedNestedHosts M bottom n h.le (q.1 i)
    let childPred i := carryPred (keep i).site (fun v => condition (block i (orig v).1) (orig v).2)
    have next := M.stepPrivatePrograms_tagModels rows ports layout y hy pos num h c old child childPred
      (fun i => ih h.le (q.1 i) (block i)) q.2
    have lifts : carryPred (Retains.parallel keep).site pred = (fun v => childPred v.1 v.2) :=
      carryPred_parallel keep pred
    have join := (congrArg (carryPred (enrichedStepHosts M h c q.2).site) lifts.symm).trans
      (carryPred_trans (Retains.parallel keep).site (enrichedStepHosts M h c q.2).site pred)
    intro v
    exact (next v).congrPred fun g => Iff.of_eq (congrFun (congrFun join v) (extendWork g))

include layout seed in
/-- The row-major flattened terminal presents every original independent work
predicate on its actual retained physical host, and every scalar read belongs
to the specialized tag at that site's exact incidence input. -/
theorem terminalPrivatePrograms_tagModels (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((fan S)^T) → Hidden) :
    let state := ((packHistory bottom M.epoch T).term q).val
    TagModels (flattenPack T state.pack).layout state.rows.edge (Flat.portRows T (ports T))
      (M.terminalPrivatePrograms rows (num ∘ pos) bottom progs q)
      (@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _ (@Tracked.flat _ _ _ _ _ _ _ (Replay.batchFinite (fan S) Team T) inferInstance _ _ _ (EnrichedOuterReplay.terminal M y hy pos bottom base q z))) num
      (carryPred (enrichedOuterHosts M bottom q).site (fun v => condition (z v.1) v.2)) := by
  intro state
  let orig := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
  let nested := enrichedNestedHosts M bottom T le_rfl q
  let pred := fun v : (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout.Site =>
    condition (z v.1) v.2
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base q z
  let p : Pack D _ _ (Entry Param Gadget) := ⟨state.pack.layout,@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _ tag⟩
  have old := M.historyPrivatePrograms_tagModels rows ports layout y hy pos num bottom progs base condition seed T le_rfl q z
  have flat := TagModels.flatten T p state.rows.edge (ports T)
    (M.historyPrivatePrograms rows (num ∘ pos) bottom progs T le_rfl q) num (carryPred nested.site (pred ∘ orig)) old
  have same : carryPred nested.site (pred ∘ orig) = carryPred (enrichedOuterHosts M bottom q).site pred := by
    rw [←carryPred_equiv orig pred]
    exact carryPred_trans orig.symm.toEmbedding nested.site pred
  intro v
  exact (flat v).congrPred fun g => Iff.of_eq (congrFun (congrFun same v) (extendWork g))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalCellFiniteTagged

/-! # The native cell guard classifies the true finite owner's staged physical term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse Diagonal.CellEntries
open scoped Classical

variable {D m np ns C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (c : Fin C)
variable (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np)
variable (state : Site.Programs N) (owner : Fin ns → ℕ)
local notation3 "key" => fun v => (cell v).val
local notation3 "progs" => fun v => (state v).program
local notation3 "size" => fun v => (state v).program.size
local notation3 "widths" => FinalReports.bank_sizes N cell progs c

private def recast {s : Site} {x y : Fin s.incoming → Bool} {Param Gadget : Type*}
    {ok : (Fin s.work → Bool) → Prop} {tag : Entry Param Gadget} {num : Gadget ↪ ℕ}
    (eq : x=y) (h : s.TagRead y ok tag num) : s.TagRead x ok tag num where
  work := h.work
  observations := h.observations
  chosen := h.chosen
  read g os good := eq ▸ h.read g os good
  count := h.count

/-- Every site of the finite cell appears in its native sorted owner list. -/
theorem mem_sites_of_owner {V : Type} (id : V ↪ Fin ns) (owner : Fin ns → ℕ) (v : V) (c : ℕ) (atCell : owner (id v)=c) :
    v ∈ sites id owner c :=
  List.mem_filterMap.mpr ⟨id v,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [atCell]⟩,Function.partialInv_left id.injective v⟩

/-- The actual merged directory reads the supplied, wire and site banks of the
original finite cell. Passing characterizes all its owned physical sites, even
when its public row list is empty or some site emits no observations. -/
theorem guarded_finite_tagged_iff {Param Gadget : Type*} (number : Gadget ↪ ℕ)
    (tag : N.Site → Entry Param Gadget) (compatible : (v : N.Site) → (Fin (state v).birth.work → Bool) → Prop)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c size) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (read : (v : {v : N.Site // cell v=c}) → (state v.val).birth.TagRead
      ((state v.val).retention.readInput (Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size))
      (compatible v.val) (tag v.val) number)
    (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (selected : ∀ v : {v : N.Site // cell v=c}, compatible v.val ((state v.val).originalWord (siteWords N cell c siteID size a v)))
    (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c.val
    let obs := fun v : N.Site => if hv : cell v=c then (read ⟨v,hv⟩).observations else []
    (directory owner N key siteID edgeID portID progs c.val reports).guardedObservations
      (lookup (bank N cell c size g a x)) = some out ↔
      live.flatMap obs=out ∧ ∀ v : {v : N.Site // cell v=c},
        let inputs := Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size
        tag v.val ≠ 0 ∧ siteWords N cell c siteID size a v =
          Fin.append ((state v.val).retention.complete inputs (read v).work) inputs := by
  intro live obs
  let fromNat (v : {v : N.Site // key v=c.val}) : {v : N.Site // cell v=c} := ⟨v.val,Fin.ext v.property⟩
  let gn := g ∘ Fin.cast widths.1
  let xn := x ∘ Fin.cast widths.2.2
  let an := a ∘ Fin.cast widths.2.1
  let actual (v : {v : N.Site // cell v=c}) := Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size
  let native (v : {v : N.Site // key v=c.val}) := currentInput N key edgeID portID state c.val gn xn v
  have inputEq (v : {v : N.Site // key v=c.val}) : native v = actual (fromNat v) :=
    congrArg (· ∘ Fin.cast (state v.val).size) (FinalTies.canonical_nat N cell c progs edgeID portID (fromNat v) g x)
  let numRead (v : {v : N.Site // key v=c.val}) :=
    recast (congrArg (state v.val).retention.readInput (inputEq v)) (read (fromNat v))
  have siteEq (v : {v : N.Site // key v=c.val}) :
      siteWords N key c.val siteID size an v = siteWords N cell c siteID size a (fromNat v) :=
    FinalTies.siteWords_nat N cell c progs siteID a (fromNat v)
  have sel (v : {v : N.Site // key v=c.val}) :
      compatible v.val ((state v.val).originalWord (siteWords N key c.val siteID size an v)) := by
    rw [siteEq v]
    exact selected (fromNat v)
  have checked := guarded_tagged_iff N key siteID edgeID portID state owner c.val gn xn number tag compatible
    numRead reports ho birthLocal schema relative an sel out
  let chunks := fun v : N.Site => if hv : key v=c.val then (numRead ⟨v,hv⟩).observations else []
  have same : live.flatMap chunks=live.flatMap obs := by
    apply List.flatMap_congr
    intro v hv
    have he := (ho v).symm.trans (site_owner siteID owner hv)
    have eqn : cell v=c := Fin.ext he
    simp only [chunks,obs,dite_eq_left (show key v=c.val from he),dite_eq_left eqn]
    rfl
  have banks := FinalTies.bank_nat N cell c progs g a x
  change bank N key c.val size gn an xn=bank N cell c size g a x at banks
  constructor
  · intro returned
    obtain ⟨flat,all⟩ := checked.mp (banks ▸ returned)
    refine ⟨same.symm.trans flat,?_⟩
    intro v
    have hv := mem_sites_of_owner siteID owner v.val c.val ((ho v.val).trans (congrArg Fin.val v.property))
    let vn : {v : N.Site // key v=c.val} := ⟨v.val,congrArg Fin.val v.property⟩
    have one := all v.val hv
    change tag v.val≠0 ∧ siteWords N key c.val siteID size an vn =
      Fin.append ((state v.val).retention.complete (native vn) (read v).work) (native vn) at one
    rw [siteEq vn,inputEq vn] at one
    exact one
  · rintro ⟨flat,all⟩
    rw [← banks]
    apply checked.mpr
    refine ⟨same.trans flat,?_⟩
    intro v hv
    let vn : {v : N.Site // key v=c.val} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
    change tag v≠0 ∧ siteWords N key c.val siteID size an vn =
      Fin.append ((state v).retention.complete (native vn) (read (fromNat vn)).work) (native vn)
    rw [siteEq vn,inputEq vn]
    exact all (fromNat vn)

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTapePreTransport

/-! # The complete subdivision tape at the named input of the first inner node

The named directory, the routed leaf, and the inherited private program carry
separate equalities of their physical layout. This transport identifies their
true owner numbers and complete row lists with the raw subdivision writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Shortening.PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

private theorem tape_at_names {D d j V E np w : ℕ} {P K R B : Type} [Field K]
    {bits : P → ℕ} (fin outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (hl : j = d)
    (hp : init.pack = p) (hr : HEq init.routes r) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    (dir : Directory z V E) (hv : V = (s.subdivide ⌈L/δ⌉₊).sites) (he : E = (s.subdivide ⌈L/δ⌉₊).edges)
    (hd : HEq dir (RouteRows.initialDirectory p r row dummy hδ))
    (old : @Site.Programs D P fin bits p.layout) (port : P ↪ Fin np)
    (tape : FrozenTape.Schema R B) (x : FrozenTape.Pins R B w → Bool)
    (rawImage : tape.Image x ((row.siteRoutes r δ).site.trans Fin.valEmbedding)
      (fun v => (@Subdivision.subdividePrivatePrograms D _ _ np P fin bits p.layout
        (r.routes δ) row.edge (row.siteRoutes r δ).edge port old v).program)) :
    let orig := congrArg Pack.layout hp.symm
    let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
    let raw := RowTrace.sameRows orig row
    let new := raw.siteRoutes init.routes δ
    let prior := @samePrivatePrograms D P fin bits _ _ orig old
    let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
      (init.routes.routes δ) raw.edge new.edge port (changePrivateInstance _ prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
    tape.Image x (dir.sites.trans Fin.valEmbedding) (fun v => (actual v).program) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p; subst V; subst E
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  obtain rfl := eq_of_heq hd
  exact rawImage

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

/-- The raw child image compiled from its true route is precisely the full private tape of
the named installed child passed to the next node. Both the physical keys and the rows are
transported through the compilation's stored equalities. -/
theorem installedTape_image (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (i : Fin (fan S))
    (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites)
    {R B : Type} (tape : FrozenTape.Schema R B) (x : FrozenTape.Pins R B w → Bool)
    (rawImage : let p := (c i).val.pack
      let r := routes deep ht c i
      let row := (c i).val.rows
      let new := row.siteRoutes r S.radius
      tape.Image x (new.site.trans Fin.valEmbedding)
        (fun v => (Subdivision.subdividePrivatePrograms p.layout (r.routes S.radius) row.edge new.edge
          (rows.ports 0) (old i) v).program)) :
    tape.Image x (((A.epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => (A.epoch.installedPrivatePrograms rows c old i v).program) := by
  let run := (A.returned c).run
  let dir := (run.flat i).val.names
  let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows
    (c i).val.dummy S.radius_pos
  have names : HEq dir raw := by
    dsimp only [dir,run]
    rw [(A.returned c).leaves]
    exact (A.input c).names i
  exact tape_at_names (portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) (run.flat i).val.placed
    (run.initialSites i) (c i).val.pack (routes deep ht c i) (S.start_level (offset S start t))
    (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy dir hv
    (A.input c).edgeWidth names (old i) (rows.ports 0) tape x rawImage

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end
