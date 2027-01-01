module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part04
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part01
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part05
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part06
public import OAI.Computability.BorderVNP.PlaneProof.S0399
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0392
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0332

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedOriginalRowOuter

/-! # Terminal row of an original port in the actual compiled outer machine

The source compiler provides the site-row displacement at every combining
stage. Its inner and outer row-major copy numbers give a fixed public sum of
these displacements, while each true histogram selects its own physical
terminal pack. This applies to the machine's public transcript and to the
equivalent packing history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0349 (flat_repeat)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
variable {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w : ℕ} (C : SelectedSchedule.Compiled bits deep budget cap w)

local notation "Admit" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
  (shape := SelectedSchedule.boundaryShape S start) (w := w) budget)

/-- Displacement of one of the outer node's input bundles, obtained from its
successive digits in the actual allocated inner rectangles. -/
noncomputable def compiledOffset (S : Normalized.SiteSchedule e) (start t : ℕ) (i : Fin (fan S)) :=
  flatOffset (fun j (a : Fin S.fanIn) => a.val*(SelectedSchedule.before S start t j).sites) S.rounds i

set_option maxHeartbeats 1400000 in
/-- The genuine compiled machine reads the row of an original port at the
sum of its public copy displacements and the row in the selected leaf. -/
theorem compiledFlat_row (n : ℕ) (hn : n ≤ T) (flat : Fin ((fan S)^n) → Admit 0)
    (q : (C.machine.system.histories n hn (leavesEquiv (fan S) _ n flat)).Index)
    (z : Fin ((fan S)^n) × P) :
    let root := state C.machine.system n hn (leavesEquiv (fan S) _ n flat) q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 +
        ((flat z.1).val.rows.site ((flat z.1).val.pack.layout.attach z.2)).val := by
  let read (n : ℕ) (s : Admit n) (p : Port (fan S) P n) := (s.val.rows.site (s.val.pack.layout.attach p)).val
  exact assignedRows_flat C.machine.system (compiledOffset S start) read
    (fun t ht c q i p => compiledEpoch_row (C.atLevel t ht) c q i p) n hn flat q z

/-- The physical row at a repeated bottom input, stated directly on the
actual finite system histogram used by the transcript checker. -/
theorem compiledRepeated_row (bottom : Admit 0) (n : ℕ) (hn : n ≤ T) :
    ∀ q : (C.machine.system.histories n hn (repeatLeaf (fan S) bottom n)).Index, ∀ z : Fin ((fan S)^n) × P,
    let root := state C.machine.system n hn (repeatLeaf (fan S) bottom n) q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + (bottom.val.rows.site (bottom.val.pack.layout.attach z.2)).val := by
  rw [← flat_repeat bottom n]
  exact compiledFlat_row C n hn (fun _ => bottom)

/-- The same numeric row in the packHistory index used for the physical
tensor and the terminal receiving-site injection. -/
theorem compiledPack_row (bottom : Admit 0) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom C.machine.epoch n).Index)
    (z : Fin ((fan S)^n) × P) :
    let root := (packHistory bottom C.machine.epoch n).term q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + (bottom.val.rows.site (bottom.val.pack.layout.attach z.2)).val := by
  let eqv := outerEquiv (T := T) bottom C.machine.epoch n hn
  have hx := compiledRepeated_row C bottom n hn
  rw [C.machine.system_eq] at hx
  have h := outerEquiv_state bottom C.machine.epoch n hn (eqv.symm q)
  change (packHistory bottom C.machine.epoch n).term (eqv (eqv.symm q)) = _ at h
  rw [eqv.apply_symm_apply] at h
  let read (s : Admit n) := (s.val.rows.site (s.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val
  exact (congrArg read h).trans (hx (eqv.symm q) z)

section Grid

variable {tiles : ℕ} {portWidth : Fin tiles → ℕ}
variable (compiled : SelectedSchedule.Compiled portWidth deep budget cap w)
variable (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := portWidth)
  (shape := SelectedSchedule.boundaryShape S start) (w := w) budget) 0)
variable (order : ∀ p : Fin tiles, (bottom.val.rows.site (bottom.val.pack.layout.attach p)).val = p.val)
include order

/-- For the initial tile-indexed port bank, the within-bundle row is the
actual original tile ordinal. -/
theorem compiledRepeated_gridRow (n : ℕ) (hn : n ≤ T)
    (q : (compiled.machine.system.histories n hn (repeatLeaf (fan S) bottom n)).Index)
    (z : Fin ((fan S)^n) × Fin tiles) :
    let root := state compiled.machine.system n hn (repeatLeaf (fan S) bottom n) q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) (Fin tiles) n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + z.2.val := by
  exact (compiledRepeated_row compiled bottom n hn q z).trans (congrArg (_ + ·) (order z.2))

/-- Tile-indexed receiving row on the genuine selected pack history. -/
theorem compiledPack_gridRow (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom compiled.machine.epoch n).Index)
    (z : Fin ((fan S)^n) × Fin tiles) :
    let root := (packHistory bottom compiled.machine.epoch n).term q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) (Fin tiles) n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + z.2.val := by
  exact (compiledPack_row compiled bottom n hn q z).trans (congrArg (_ + ·) (order z.2))

end Grid
end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankOuterInnerCaps

/-! # A single tile budget for all attained inner nodes of the outer history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter.Machine

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)
    (t : ℕ) (ht : t<T) (ord : Fin (fan S) → (packHistory bottom M.epoch t).Index)

local notation3 "children" => fun j => (packHistory bottom M.epoch t).term (ord j)
local notation3 "old" => fun j => M.historyPrivatePrograms rows number bottom base t ht.le (ord j)

/-- The complete outer horizon bounds every genuine stored node on any of its
intermediate histograms, including the original subdivisions at inner depth zero. -/
theorem partialPrivatePrograms_bankWithin_outer (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields ex B)
    (n : ℕ) (hn : n≤S.rounds) (pick : Fin (S.fanIn^n) → Fin (fan S))
    (q : (M t ht).F.FlatHist n hn (((M t ht).run children).flat ∘ pick)) :
    let E := M t ht
    let pr := E.partialPrivatePrograms (rows t ht) number children old n hn pick q
    RecordsWithin (E.F.flatPack n hn ((E.run children).flat ∘ pick) q) pr.bankFields ex (S.publicProgramFactor^T*B) := by
  intro E pr tile
  let childB := S.publicProgramFactor^t*B
  have caps (i : Fin (fan S)) : SiteCap (children i).val.route (old i).bankFields ex childB :=
    M.historyPrivatePrograms_bankCap rows number bottom base ex B hbase t ht.le (ord i)
  have actual := E.partialPrivatePrograms_bankWithin (rows t ht) number children old ex childB caps n hn pick q tile
  have pos : 0 < S.publicProgramFactor := by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; positivity
  apply (actual.trans (S.partialProgramFactor_le n hn childB)).trans
  change S.publicProgramFactor*(S.publicProgramFactor^t*B) ≤ S.publicProgramFactor^T*B
  rw [←Nat.mul_assoc,←pow_succ']
  exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right pos (Nat.succ_le_of_lt ht))

end EnrichedOuter.Machine
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenHookTape

/-! # Frozen-tape schema of the immutable terminal hooks

The fixed rectangle carries the true enable, stable owner, and all nine scalar
fields of the native equality row. Its two bit addresses are tagged for later
cell-local relocation. Grouping by a terminal recovers its saved hook rows in
public old-cable order, with no records for old sites, origins, or paid boxes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile InheritedHook BankSite BankJoint BankPacket CellSparse
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical FrozenTape
open scoped Classical

variable {D old w d : ℕ}

/-- The two base addresses, at ordinals three and six, move with their owning site. -/
def tags : List Kind := [.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

/-- Frozen payload pin indexed by the reserved row, one of nine scalar fields, and its bit. -/
abbrev Data (old D w : ℕ) := Row old D × Fin 9 × Fin w

/-- The static hook rectangle as a persistent nine-scalar tape. -/
noncomputable def schema (old D w : ℕ) : FrozenTape.Schema (Row old D) (Data old D w) :=
  ⟨rows old D,fun _ => tags,fun _ => w,fun r i j => (r,i,j)⟩

variable {σ : Type*} [Fintype σ] (f : Frame σ (Row old D × Column d w))

/-- Reordering the already emitted pins into the owner's frozen-tape interface costs no gates. -/
noncomputable def asTape : Frame σ (FrozenTape.Pins (Row old D) (Data old D w) d) :=
  f.select fun
    | .inl (r,.inl u) => (r,.inl u)
    | .inl (r,.inr j) => (r,.inr (.inl j))
    | .inr (r,i,j) => (r,.inr (.inr (i,j)))

theorem asTape_size : (asTape f).size = f.size := rfl

/-- The freeze operation retains the actual native enable and every bit of its owner key. -/
theorem asTape_owner (x : σ → Bool) (r : Row old D) :
    (asTape f).eval x (.inl (r,.inl ())) = f.eval x (r,.inl ()) ∧
      owner ((asTape f).eval x) r = value (fun j => f.eval x (r,.inr (.inl j))) := by
  simp only [asTape,FrozenTape.owner,Frame.select_eval,and_self]

/-- The physical nine words of a live native equality decode into exactly the marked record. -/
theorem read_equal (x : σ → Bool) (r : Row old D) (n span : ℕ) (p q : Port)
    (hr : ∀ j : Fin 9,value (fun k => f.eval x (r,.inr (.inr (j,k)))) =
      (Packet.record (.equal n span p q))[j.val]?.getD 0) :
    (schema old D w).read ((asTape f).eval x) r = marked (.equal n span p q) := by
  have he : (schema old D w).read ((asTape f).eval x) r =
      List.ofFn (fun j : Fin 9 => (tags[j.val],value (fun k => f.eval x (r,.inr (.inr (j,k)))))) := by
    simp only [FrozenTape.Schema.read,schema,asTape,Frame.select_eval]
    rfl
  apply he.trans
  exact (congrArg (fun g : Fin 9 → ℕ => List.ofFn fun j : Fin 9 => (tags[j.val],g j)) (funext hr)).trans rfl

private theorem collect {T U : Type*} (l : List T) (p : T → Prop) [DecidablePred p] (g : T → U) :
    (l.filterMap fun r => if p r then some (g r) else none) = (l.filter fun r => decide (p r)).map g := by
  induction l with
  | nil => rfl
  | cons r l ih => by_cases h : p r <;> simp [h,ih]

variable [NeZero D] {m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n sites np C h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G e p bin perm positive first q).Site → Fin C) (aux : (G e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
local notation3 "prog" => native e seed F counts cut occupied
local notation3 "tape" => asTape prog
variable {x : σ → Bool} (rep : Represents (G e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
    (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (mask : ∀ k, x (occupied k) = true ↔ k ∈ Set.range (outputRows e p bin perm positive first q oldEdge seed))

include rep mask in
omit [Fintype P] in
/-- Every enabled frozen hook belongs to an attained terminal site and therefore
has a true stable owner for all later rekeying steps. -/
theorem attained (r : Row old D) (active : (tape).eval x (.inl (r,.inl ())) = true) :
    ∃ (a : S) (t : Fin D × Bool), owner ((tape).eval x) r = (terminalIndex e seed F (a,t)).val := by
  rw [(asTape_owner prog x r).1] at active
  rw [native_enabled,mask] at active
  obtain ⟨z,hz,hsel⟩ := (bandCandidate_mem_iff e p bin perm oldEdge seed (if r.2.2 then 0 else 1)
    r.1 (some (r.2.1,true))).mp active
  have hk : (if r.2.2 then (0 : Fin 3) else 1).val < 2 := by cases r.2.2 <;> decide
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (((selected_iff (m := m) p bin perm z
    (some (r.2.1,true))).mp (hsel.mpr hk)).1)
  let a := (perm r.2.1).symm s
  have hbin : bin z = some (perm r.2.1 a) := by rw [Equiv.apply_symm_apply]; exact hs
  let z' : {z : p.layout.Edge // bin z = some (perm r.2.1 a)} := ⟨z,hbin⟩
  let t := (r.2.1,if r.2.2 then positive z else !(positive z))
  have h := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a r.2.1 z' r.2.2).1
  have hrow : (oldEdge z'.val,r.2.1,r.2.2) = r := Prod.ext hz rfl
  rw [hrow] at h
  have ho := (exists_frame e seed F counts cut occupied).choose_spec.2 x r
  exact ⟨a,t,(asTape_owner prog x r).2.trans ((congrArg value (funext ho.2.1)).trans h)⟩

include rep mask in
omit [Fintype P] in
/-- A stable owner outside the actual terminal rectangle collects no hook records. -/
theorem outside (key : ℕ) (hk : ∀ a t,(terminalIndex e seed F (a,t)).val ≠ key) :
    (schema old D w).atSite ((tape).eval x) key = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro r _
  by_cases active : (tape).eval x (.inl (r,.inl ())) = true
  · obtain ⟨a,t,he⟩ := attained e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
      rep mask r active
    simp [active,he,hk]
  · simp [active]

include rep mask in
omit [Fintype P] in
/-- Each enabled owner word names a genuine site of the physical successor. -/
theorem owners (r : Row old D) (active : (tape).eval x (.inl (r,.inl ())) = true) :
    ∃ v : (G₀).Site, owner ((tape).eval x) r = (F.sites (sID v)).val := by
  obtain ⟨a,t,he⟩ := attained e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
    rep mask r active
  exact ⟨seedSite e p bin perm positive first q a (.inr (.inl t)),he⟩

include rep mask in
omit [Fintype P] in
/-- An old site, an inserted origin, or a paid site has an empty hook tape. -/
theorem at_other (v : (G₀).Site) (hv : ∀ a t,v ≠ seedSite e p bin perm positive first q a (.inr (.inl t))) :
    (schema old D w).atSite ((tape).eval x) (F.sites (sID v)).val = [] := by
  apply outside e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux rep mask
  intro a t h
  apply hv a t
  exact (sID).injective (F.sites.injective (Fin.ext h.symm))

include rep mask in
/-- Extracting an attained terminal by its true stable owner recovers its complete
marked hook block. The sparse-order premise holds on every saved dense layout by
`InheritedHook.eligible_sparse_order`. -/
theorem at_terminal (room : ∀ v,incoming G₀ v < 2^w) (names : S → ℕ) (a : S) (t : Fin D × Bool)
    (order : (eligible p bin perm a t.1).Pairwise (fun u v => oldEdge u.val < oldEdge v.val))
    (hone : 1 < 2^w) (hcount : value (fun k => counts.eval x (a,none,k)) = blocks p.layout bin perm m a)
    (hcut : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)}, ∀ col,
      value (fun k => cut.eval x ((oldEdge z.val,some (t.1,true)),col,k)) =
        CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (t.1,true))) col)
    (fit : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks p.layout bin perm m a +
        incoming G₀ ((G₀).dst (seedHook e p bin perm a t.1 z (decide (positive z.val = t.2)))) +
        count p.layout bin (perm t.1 a) < 2^w) :
    (schema old D w).atSite ((tape).eval x) (terminalIndex e seed F (a,t)).val =
      (InheritedProfile.hookRows e p bin perm positive first q a sID eID portID names t).map marked := by
  let Z := {z : p.layout.Edge // bin z = some (perm t.1 a)}
  let atSlot : Z ↪ Fin old := (Function.Embedding.subtype _).trans oldEdge
  let src (z : Z) := decide (positive z.val = t.2)
  let test (r : Row old D) := (tape).eval x (.inl (r,.inl ())) = true ∧
    owner ((tape).eval x) r = (terminalIndex e seed F (a,t)).val
  let read := (schema old D w).read ((tape).eval x)
  have hp (r : Row old D) : decide (test r) = true ↔ ∃ z ∈ eligible p bin perm a t.1, r = (atSlot z,t.1,src z) := by
    rw [decide_eq_true_eq]
    have hh := terminal_rows e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
      rep mask a t r
    unfold test
    rw [(asTape_owner prog x r).1,(asTape_owner prog x r).2]
    apply hh.trans
    exact ⟨fun ⟨z,hz⟩ => ⟨z,by simp [eligible],hz⟩,fun ⟨z,_,hz⟩ => ⟨z,hz⟩⟩
  have hf := filtered (eligible p bin perm a t.1) atSlot t.1 src (fun r => decide (test r)) hp order
  change ((rows old D).filterMap (fun r => if test r then some (read r) else none)) = _
  refine (collect (rows old D) test read).trans ((congrArg (List.map read) hf).trans ?_)
  unfold InheritedProfile.hookRows
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro z _
  have hr := (native_live e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux rep room
    names a t.1 z (src z) hcount (hcut z) hone (fit z)).2
  exact read_equal prog x (atSlot z,t.1,src z) _ _ _ _ hr

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTapeSave

/-! # Public row sections on the exact sparse name table of a named save -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Shortening Shortening.Adaptive Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Epoch Epoch.Round Diagonal.ExternalSew Diagonal.CellEntries
open VPVNP.VerifierNetwork (Frame)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0399 (live_old)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {last high : ℕ}
variable {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type*}
variable {keep : ∀ t, path.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, path.Node last high V E w k i}
variable (run : path.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
variable (hist : (run.program.stage i c).Index e)
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B)
variable {d d' : ℕ} (oldRoom : V i.val ≤ 2^d) (newRoom : k*V i.val ≤ 2^d')
variable (f : Frame (Fin k × Pins R B d) (Fin k × Pins R B d'))
variable (carry : Carries (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f) (x : Fin k × Pins R B d → Bool)
variable (states : ∀ j : Fin k, (c j).val.placed.pack.layout.Site → Site)
variable (image : ∀ j, S.Image (fun z => x (j,z)) ((c j).val.names.sites.trans Fin.valEmbedding) (states j))

local notation3 "dir" => run.directory i c hist

include carry image in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The carried child tape is a complete old-row section in the very same
physical directory used to save the chosen histogram. -/
theorem carried_section :
    (S.parallel k).Section ((f.eval x) ∘ parallelPin) ((dir).sites.trans Fin.valEmbedding)
      (fun v => v.elim (fun z => (states z.1 z.2).rows) (fun _ => [])) := by
  have old := live_old i c S oldRoom x states image
  constructor
  · rintro ⟨j,a⟩ hrow alive
    have ha : a ∈ S.rows := by
      change (j,a) ∈ (List.finRange k).flatMap (fun t => S.rows.map (t,·)) at hrow
      obtain ⟨t,_,hm⟩ := List.mem_flatMap.mp hrow
      obtain ⟨u,ha,hz⟩ := List.mem_map.mp hm
      have hu : u = a := congrArg Prod.snd hz
      exact hu ▸ ha
    have present : x (j,.inl (a,.inl ())) = true := (carry.active x j a) ▸ alive
    obtain ⟨v,hv⟩ := (image j).owners a ha present
    have he := carry.owner x j a ((c j).val.names.sites v) hv
    exact ⟨.inl ⟨j,v⟩,he.trans (SourcePath.NamedRun.retained_sites path last high V E w cap keep hk run i c hist ⟨j,v⟩).symm⟩
  · rintro (⟨j,v⟩|⟨a,v⟩)
    · rw [S.parallel_at]
      change _ = ((states j v).rows.map marked)
      have key := SourcePath.NamedRun.retained_sites path last high V E w cap keep hk run i c hist ⟨j,v⟩
      change ((dir).sites (.inl ⟨j,v⟩)).val = ((Fin.castLEEmb newRoom) (flat j ((c j).val.names.sites v))).val at key
      rw [show ((dir).sites.trans Fin.valEmbedding) (.inl ⟨j,v⟩) = _ from key,
        parallel_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x old]
      exact (image j).records v
    · rw [S.parallel_at]
      change _ = []
      apply fresh_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x old
      obtain ⟨_,seed,names⟩ := run.site_numbers i c
      intro j u
      change (flat j u).val ≠ ((dir).sites (.inr ⟨a,v⟩)).val
      rw [names]
      have bound : k*V i.val ≤
          ((siteRows e (run.program.stage i c).input (parallelName fun j => (c j).val.names.sites)
            seed.toEmbedding) (.inr ⟨a,v⟩)).val := Nat.le_add_right _ _
      exact Nat.ne_of_lt ((flat j u).isLt.trans_le bound)

section Dense

variable {Q : Type} {widths : Q → ℕ} {D' lev nSite nEdge : ℕ} {K' : Type}
    {fin fin' : Fintype Q} {d₀ : ℕ} (before after : PlacedPack D' Q widths K' (Cube D') lev)
    (source : Directory before nSite nEdge) (saved : Directory after nSite nEdge)
    (st : after = before.dense source.cables) (names : HEq saved source.dense)
    (programs : @Site.Programs D' Q fin widths before.pack.layout) (bits₀ : Pins R B d₀ → Bool)

omit [Fintype R] [Fintype B] in
include names in
/-- After the stable cable sort, the saved host has the same public row fields and
the exact program transported by the concrete private history recursion. -/
theorem dense_image (h : S.Image bits₀ (source.sites.trans Fin.valEmbedding) (fun v => (programs v).program)) :
    S.Image bits₀ (saved.sites.trans Fin.valEmbedding)
      (fun v => (carryPrivatePrograms before after source.cables st (fin' := fin') programs v).program) := by
  subst after
  cases eq_of_heq names
  exact h

end Dense

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end
