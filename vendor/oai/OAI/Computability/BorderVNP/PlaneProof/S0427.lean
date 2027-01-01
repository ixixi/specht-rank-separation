module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0234
public import OAI.Computability.BorderVNP.PlaneProof.S0421
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0413B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenVirtualSource

/-! # Immutable seed and hook source with literal singleton-cell metadata

Two shared Boolean literal pins name each virtual cell by its stable site
ordinal and give every auxiliary region width zero. The physical endpoint
columns and actual expanded tile records alone supply the entire virtual
owner/width input required by the seed and hook section compilers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (zero_value)
open scoped Classical

variable {D s ne np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s ne np C d k w σ) (literal : Bool → σ)

/-- The virtual fields use only the successor's actual endpoint pins and two shared literal pins. -/
noncomputable def literalFields : Fields s ne np s d d w σ where
  sites := F.sites
  cells := F.sites
  owner r j := literal ((numberWords d).symm (F.sites r) j)
  ptr := F.ptr
  edgeWidth := F.edgeWidth
  auxWidth _ _ := literal false
  portWidth := F.portWidth

variable {P : Type*} {bits : P → ℕ} (N : Network D P bits) (siteID : N.Site ↪ Fin s)
  (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

omit [Fintype σ] in
/-- A real represented endpoint directory supplies all the virtual-cell fields in the
same Boolean assignment, even for unoccupied sparse site, wire, and exterior slots. -/
theorem literal_represents (x : σ → Bool) (hl : ∀ b,x (literal b) = b)
    (h : EndpointData N F siteID edgeID portID x) :
    Represents N siteID (fun _ => 0) siteID edgeID portID (literalFields F literal) x := by
  constructor
  · intro v
    simpa only [literalFields,Function.comp_def,hl] using value_encode (F.sites (siteID v))
  · exact h.src
  · exact h.dst
  · exact h.attach
  · exact h.edge
  · intro _; simpa only [literalFields,Function.comp_def,hl] using zero_value w
  · exact h.port
  · exact h.edgeHole
  · intro _ _; simpa only [literalFields,Function.comp_def,hl] using zero_value w
  · exact h.portHole

end Packing.Inherited.Views

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit InheritedBank
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0170 (localRecords_mono)
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {ns : ℕ} (siteID : N.Site ↪ Fin ns)

/-- Increasing the per-site program metadata only increases the total expanded
records on any tested physical region. -/
private theorem fields_mono (prior payload prior' payload' : N.Site → ℕ)
    (hp : ∀ v, prior v ≤ prior' v) (hw : ∀ v, payload v ≤ payload' v) (test : N.Site → Prop) :
    localRecords N true prior payload test ≤ localRecords N true prior' payload' test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · simp only [h,ite_true,boxCost,recordCost]
    exact Nat.add_le_add (hp _) (Nat.add_le_add_left (hw _) 1)
  · simp [h]

/-- Every singleton virtual cell is contained in its actual owner's tile; a reserved
hole has no records. This applies even when many other sites share the true tile. -/
theorem virtual_capacity {T : Type*} (tile : N.Site → T) (M : ℕ) (prior payload : N.Site → ℕ)
    (cap : ∀ t,localRecords N true prior payload (fun v => tile v = t) ≤ M) (r : Fin ns) :
    localRecords N true prior payload (fun v => siteID v = r) ≤ M := by
  by_cases hr : r ∈ Set.range siteID
  · obtain ⟨v,rfl⟩ := hr
    exact (localRecords_mono N true prior payload (fun u hu => congrArg tile (siteID.injective hu))).trans (cap (tile v))
  · have empty (v : N.Site) : siteID v ≠ r := fun h => hr ⟨v,h⟩
    simp [localRecords,testedWidth,empty]

variable {m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits)) (perm : Fin D → Equiv.Perm S)
variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ) (literal : Bool → σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old) (bin : p.layout.Edge → Option S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
private noncomputable abbrev dense := densePack p slot
private noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev priorID := CutCircuit.denseRows p.layout slot
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense p slot) (which p slot bin) perm)
private noncomputable abbrev G := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => G perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- The per-site fields used by the seed packet compiler are covered by the
genuine inherited and newly paid record fields of the geometric successor. -/
theorem successor_capacity {T : Type*} (tile : (G₀).Site → T) (prior payload : (p₀).layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords G₀ true (nextPrior e p₀ b₀ perm or₀ first q prior)
      (nextPayload e p₀ b₀ perm or₀ first q payload) (fun v => tile v = t) ≤ M) :
    ∀ r,localRecords G₀ true (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks (p₀).layout b₀ perm m z.1) (q z.1).val z.2))
      (fun v => sID v = r) ≤ M := by
  apply virtual_capacity G₀ sID tile M
  intro t
  apply (fields_mono G₀ _ _ _ _ ?_ ?_ _).trans (cap t)
  · rintro (oldV | ⟨a,v⟩)
    · exact Nat.le_add_right _ _
    · exact Nat.zero_le _
  · rintro (oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩)
    · exact Nat.le_add_right _ _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.le_mul_of_pos_right _ (by omega)

/-- The actual endpoint directory and true expanded physical tile cap give
the complete seed/hook receipt using only shared literal pins for virtual
ownership and auxiliary widths. -/
theorem virtualSourceData {T : Type*} (tile : (G₀).Site → T) (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (widths : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (bins : ∀ a,count p.layout bin a ≤ B) (ends : Views.EndpointData G₀ F sID eID portID x)
    (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (blocks (p₀).layout b₀ perm m a) (q a).val)
    (cap : ∀ t,localRecords G₀ true (nextPrior e p₀ b₀ perm or₀ first q prior)
      (nextPayload e p₀ b₀ perm or₀ first q payload) (fun v => tile v = t) ≤ M)
    (room : sourceRoom e first M B < 2^w) :
    SourceData pop binCode perm e seed (Views.literalFields F literal) counts occupied p slot bin positive first q
      oldSite portID sID (fun _ => 0) x prior payload M B :=
  ⟨hpop,widths,bins,Views.literal_represents F literal G₀ sID eID portID x lit ends,enabled,hist,
    successor_capacity perm e seed p slot bin positive first q oldSite tile prior payload M cap,room⟩

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkGeometryCosts

/-! # Geometric cost receipts on the actual selected processor rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {P : Type} [Fintype P] {bits : P → ℕ} {r n start T : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (R : Compiled bits deep budget cap (60*logWidth r n))

/-- The actual geometric gate lists, child guards and count pins of one chosen processor
obey a single uniform bound per reserved site, cable and tile. -/
structure Compiled.GeometryRows (A p : ℕ) : Prop where
  pre : ∀ t ht, (R.atLevel t ht).pre.size ≤ rowWork A (CoverScale.sites (Cube D) start)
    (logWidth r n) p (boundaryShape S start t)
  post : ∀ t ht, (R.atLevel t ht).post.size ≤ rowWork A (CoverScale.sites (Cube D) start)
    (logWidth r n) p (boundaryShape S start (t+1))
  nodes : ∀ t ht (i : Fin S.rounds),
    (R.nodes t ht i).size+(2*S.fanIn+4)+Fintype.card (Count S start t (fun _ => 60*logWidth r n) i.val) ≤
      rowWork A (CoverScale.sites (Cube D) start) (logWidth r n) p ((before S start t i).parallel S.fanIn)

/-- Increase the common cost coefficient or degree, preserving a per-row upper bound. -/
theorem rowWork_mono {A B p q V L : ℕ} (s : Shape) (hl : 1 ≤ L) (coef : A ≤ B) (exp : p ≤ q) :
    rowWork A V L p s ≤ rowWork B V L q s :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ coef) (Nat.pow_le_pow_right hl exp)

/-- The processor word range absorbs both geometric boundary polynomials. The
same constants apply to every previously selected compilation with these local receipts. -/
theorem eventually_geometryRows_of_localSizes (S : SiteSchedule e) {a x : ℕ} (scales : EpochScales S a x)
    (A a₀ B b J j : ℕ) :
    ∃ F u : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap (60*logWidth r n)),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine → R.GeometryRows (r:=r) (n:=n) F u := by
  obtain ⟨H,h,bound⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (interiors S) A a₀ B b (fan S)
  refine ⟨H+2*J,max h j,?_⟩
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr T start deep P _ bits budget cap R raw
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  constructor
  · intro t ht
    have hd : S.high (offset S start t) ≤ start+1 := by
      rw [(levels S deep ht).2.2]
      dsimp [EnrichedOuter.depth]
      omega
    have geom := (bound (z:=start+1) (boundaryShape S start t) hr hn ((rows r hr).1 t ht.le) hd le_rfl).1
    exact (raw.subdivision t ht).trans (geom.trans (rowWork_mono _ hL (by omega) (le_max_left ..)))
  · intro t ht
    have hd : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    have geom := (bound (z:=start+1) (boundaryShape S start (t+1)) hr hn ((rows r hr).1 (t+1) ht) hd le_rfl).2
    exact (raw.terminal t ht).trans (geom.trans (rowWork_mono _ hL (by omega) (le_max_left ..)))
  · intro t ht i
    have gates := raw.round t ht i.val i.isLt
    rw [R.node_size t ht i] at gates
    let sub := (before S start t i).parallel S.fanIn
    let W := rowWork J (CoverScale.sites (Cube D) start) (logWidth r n) j sub
    have add := Nat.add_le_add gates (raw.counts t ht i.val i.isLt)
    have twice : W+W = rowWork (2*J) (CoverScale.sites (Cube D) start) (logWidth r n) j sub := by
      unfold W rowWork; ring
    exact add.trans (twice.le.trans (rowWork_mono sub hL (by omega) (le_max_right ..)))

/-- All calibrated processors have a single selected compilation realizing the geometric
semantics and uniform rectangular costs. Its gate bounds can be reused when emitting
additional width columns from these same named nodes. -/
theorem eventually_compiled_geometryRows (S : SiteSchedule e) (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{1,0} d) :
    ∃ A p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
          R.GeometryRows (n:=n) (r:=r) A p := by
  obtain ⟨A,a₀,B,b,J,j,make⟩ := eventually_compiled S hm scales physical
  obtain ⟨F,u,measure⟩ := eventually_geometryRows_of_localSizes S scales A a₀ B b J j
  refine ⟨F,u,?_⟩
  filter_upwards [make,measure] with n comp cost
  intro r hr base hbase P _ bits T start
  obtain ⟨deep,R,raw⟩ := comp r hr base hbase P bits
  refine ⟨deep,R,cost r hr deep R ?_⟩
  refine ⟨fun t ht => (raw t ht).1,fun t ht => (raw t ht).2.1,?_,?_⟩
  · intro t ht i hi
    exact (Nat.le_add_right _ _).trans ((raw t ht).2.2 ⟨i,hi⟩)
  · intro t ht i hi
    have pins := (Fintype.card_congr (Physical.pinEquiv (I := Cube D) (e := e)
      (B := fun i => (S.source.pattern i).bins.Bin) (depth := S.level (offset S start t))
      (fun _ => 60*logWidth r n) ⟨i,hi⟩)).symm
    exact pins.le.trans ((Nat.le_add_left _ _).trans ((raw t ht).2.2 ⟨i,hi⟩))

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkNodeCost

/-! # Gate charge of one work-augmented crossing node in its actual sparse rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows CellAddressCircuit VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0367 (physical)
open scoped Classical

variable {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m)
variable {A B σ : Type} [Fintype A] [Fintype σ] (seed : A ↪ Fin n)
variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)
local notation "N" => siteCapacity e (k*V) n

/-- A sparse incidence scan plus one fixed arithmetic template per physical seed. -/
theorem node_cubic {R W : ℕ} (rows : 1+count N E np N ≤ R) (seeds : Fintype.card A ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (node e seed a).size ≤ (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  let term := 2*e.count+1+birthNodes e
  let unit := R*(W+1)^3
  have hr : 0<R := by omega
  have pos : 0<unit := Nat.mul_pos hr (by positivity)
  have sq : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have birth : Fintype.card A*term*(100*(w+1)^2) ≤ 100*term*unit :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right term seeds) (Nat.mul_le_mul_left 100 sq)).trans_eq
      (by dsimp only [unit]; ring)
  have shape := Views.frame_size (physical e a)
  have hs := node_size e seed a
  have cost := Prep.charge_cubic rows width depth
  unfold Prep.charge at cost
  change _ ≤ 4000*R*(W+1)^3 at cost
  change (node e seed a).size ≤ 7+Fintype.card A*term*(100*(w+1)^2)+_+_ at hs
  change (node e seed a).size ≤ (4100+100*term)*R*(W+1)^3
  rw [show (4100+100*term)*R*(W+1)^3 = 4100*unit+100*term*unit by dsimp only [unit]; ring]
  rw [show 4000*R*(W+1)^3 = 4000*unit by dsimp only [unit]; ring] at cost
  omega

variable {Old : Type} [Fintype Old] [Fintype B] (p : Ports np) (rect : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))

/-- Cost of the common geometry and width frame on the scheduled successor rectangle. -/
theorem jointAt_cubic {R W : ℕ} (rows : 1+count V' E (k*np) V' ≤ R) (seeds : Fintype.card A ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (jointAt (k := k) (V := V) (E := E) (w := w) (Old := Old) (B := B) e seed p rect fit geom).size ≤ geom.size + (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  subst V'
  rw [jointAt,jointNode_size]
  exact Nat.add_le_add_left (node_cubic e seed _ rows seeds width depth) _

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankHookWordRoom

/-! # Hook address room at every selected inner node

At each node the measured population constant depends on its prepared bins.
The sum of the finitely many node coefficients is fixed before the input and
processor counts. The expanded bank bound at the selected horizon controls
both the scaled hook addresses and the doubled successor extent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Packing.Inherited Packing.InheritedBank Packing.CoverScale
open Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The explicit physical hook address bound at every selected shortening node. -/
def Compiled.HookRoom (S : SiteSchedule e) (T w B : ℕ) : Prop :=
  ∀ t < T, ∀ i : Fin S.rounds,
    let b := widthBudget S (S.publicProgramFactor^t*B) i.val
    HookTape.sourceRoom e (0,false) (loadMultiplier e*(S.source.pattern i).record*S.fanIn*b)
      ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
        ((S.source.pattern i).record*S.fanIn*b)) < 2^w

private theorem sourceRoom_scaled_le (a b T : ℕ) :
    HookTape.sourceRoom e (0,false) (a*T) (b*T) ≤ HookTape.sourceRoom e (0,false) a b*(T+1) := by
  let extra := BankJoint.addressCoefficient e (0,false)*(BankCharges.bound e*a+a+T)+b
  exact (Nat.le_add_right (HookTape.sourceRoom e (0,false) (a*T) (b*T)) extra).trans_eq
    (by dsimp only [extra, HookTape.sourceRoom]; ring)

private theorem fixed_factor_word_fit {n r A M : ℕ} (hr : 1 ≤ r) (ha : A ≤ n) (hm : M ≤ n) :
    A*(M+1) < 2^(60*logWidth r n) := by
  have fits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  calc
    A*(M+1) < 2^logWidth r n*(M+1) := Nat.mul_lt_mul_of_pos_right (ha.trans_lt fits) (Nat.succ_pos _)
    _ ≤ 2^logWidth r n*2^logWidth r n := Nat.mul_le_mul_left _ (hm.trans_lt fits)
    _ = 2^(logWidth r n+logWidth r n) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The native hook source and twice the successor budget fit the selected word at
every stage of every active epoch, using the original seed multiplicity and epoch count. -/
theorem eventually_calibrated_hook_word_room {a x : ℕ} (s : EpochScales S a x) (dim : 1 ≤ a)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      ∀ t < epochs (s.τ : ℝ) n, ∀ i : Fin S.rounds,
      let B := initialMass (D := D) n r d (width n (s.α : ℝ)) headerFactor
      let bound := widthBudget S (S.publicProgramFactor^t*B)
      let step := (S.source.pattern i).record*S.fanIn
      HookTape.sourceRoom e (0,false) (loadMultiplier e*(S.source.pattern i).record*S.fanIn*bound i.val)
          ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
            (step*bound i.val)) < 2^(60*logWidth r n) ∧
        2*bound (i.val+1) < 2^(60*logWidth r n) := by
  let V (i : Fin S.rounds) := (measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin)
    e S.saving).choose
  let step (i : Fin S.rounds) := (S.source.pattern i).record*S.fanIn
  let bank (i : Fin S.rounds) := loadMultiplier e*(S.source.pattern i).record*S.fanIn
  let coefficient (i : Fin S.rounds) := HookTape.sourceRoom e (0,false) (bank i) (V i*step i)
  obtain ⟨ω, hω, caps⟩ := eventually_calibrated_bank_word_room S s dim headerFactor
  refine ⟨ω, hω, ?_⟩
  filter_upwards [caps, eventually_ge_atTop (∑ i, coefficient i), eventually_ge_atTop 1] with n room hcoeff hn
  intro r hr maxR d hd t ht i B bound
  let T := epochs (s.τ : ℝ) n
  let M := S.publicProgramFactor^T*B
  have cap : 7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := (room r hr maxR d hd).2
  have child : bound i.val ≤ M := widthBudget_horizon S B ht i.isLt.le
  have next : bound (i.val+1) ≤ M := widthBudget_horizon S B ht i.isLt
  have rounded : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (1/5:ℝ) ≤ 1))
  have total : M ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans (cap.1.trans rounded)
  have coeff := (Finset.single_le_sum (f := coefficient) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hcoeff
  constructor
  · change HookTape.sourceRoom e (0,false) (bank i*bound i.val) (V i*(step i*bound i.val)) < _
    rw [← Nat.mul_assoc (V i)]
    exact (sourceRoom_scaled_le (e := e) (bank i) (V i*step i) (bound i.val)).trans_lt
      (fixed_factor_word_fit hr coeff (child.trans total))
  · exact (Nat.mul_le_mul (by decide : 2 ≤ 7) next).trans_lt cap.2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
