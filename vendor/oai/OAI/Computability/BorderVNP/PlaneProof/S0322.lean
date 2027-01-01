module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0312
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0207

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionOriginal

/-! # Observation fibers of a retained subdivided site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide route
variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

variable (wire : ∀ e : Incident (N.subdivide route) (.inl v), Fin ((N.subdivide route).width e.val) → Bool)
    (port : ∀ p : Attached (N.subdivide route) (.inl v), Fin (bits p.val) → Bool)

/-- Restrict arbitrary successor cable words to the endpoints selected by the original site. -/
noncomputable def oldWires (e : Incident N v) (j : Fin (N.width e.val)) : Bool :=
  if h : N.src e.val = v then wire ⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩ j
  else wire ⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩ j

/-- Restrict attached exterior ports to the same original words. -/
def oldPorts (p : Attached N v) := port (attached N route v p)

omit [Fintype P] in
private theorem wire_congr {a b : Incident G (.inl v)} {width : ℕ} (eqn : a=b)
    (ha : width=(G).width a.val) (hb : width=(G).width b.val) (j : Fin width) :
    wire a (Fin.cast ha j) = wire b (Fin.cast hb j) := by subst b; rfl

omit [Fintype P] in
private theorem endpoint_read (e : Incident N v) (j : Fin (N.width e.val)) :
    wire (endpoint N route v e) (Fin.cast (endpoint_width N route v e).symm j) = oldWires N route v wire e j := by
  by_cases h : N.src e.val = v
  · rw [oldWires,dite_eq_left h]
    let a : Incident G (.inl v) := ⟨⟨e.val,0⟩,.inl (congrArg Sum.inl h)⟩
    have eqn : endpoint N route v e = a := dite_eq_left h
    exact wire_congr N route v wire eqn (endpoint_width N route v e).symm rfl j
  · rw [oldWires,dite_eq_right h]
    let a : Incident G (.inl v) := ⟨⟨e.val,Fin.last _⟩,.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩
    have eqn : endpoint N route v e = a := dite_eq_right h
    exact wire_congr N route v wire eqn (endpoint_width N route v e).symm rfl j

/-- The incidence-vector projection reads exactly the chosen first/last hop
and the original exterior ports at their canonical physical addresses. -/
theorem read_inputs :
    inputWords G newID portID (.inl v) wire port ∘ read N route v oldID newID portID =
      inputWords N oldID portID v (oldWires N route v wire) (oldPorts N route v port) := by
  funext k
  obtain ⟨a,rfl⟩ := (sourceOrder N oldID portID v).surjective k
  rcases a with ⟨e,j⟩ | ⟨p,j⟩ <;> simp only [Function.comp_apply,read,Equiv.symm_apply_apply,nextLane]
  · exact (inputWords_wire G newID portID (.inl v) wire port (endpoint N route v e) _).trans
      ((endpoint_read N route v wire e j).trans (inputWords_wire N oldID portID v _ _ e j).symm)
  · exact (inputWords_port G newID portID (.inl v) wire port (attached N route v p) j).trans
      (inputWords_port N oldID portID v (oldWires N route v wire) (oldPorts N route v port) p j).symm

omit [Fintype P] in
/-- Direct evaluation of the subdivision definition, including a loop returning
to a different final hop. Only the source copy of that loop feeds the original table. -/
theorem original_table {R : Type*} [Zero R] [One R] (t : N.Tables R) :
    N.subdivideTables route t (.inl v) wire port =
      t v (oldWires N route v wire) (oldPorts N route v port) := by
  apply congrArg₂ (t v) _ rfl
  funext e j
  by_cases h : N.src e.val = v <;> simp [oldWires,h]

/-- The actual sparse original-site program after endpoint subdivision. -/
noncomputable def originalProgram (s : Site) : Site :=
  s.retain (incoming G (.inl v)) (cuts N route v oldID newID portID)

/-- Extending a real previously installed history through the new endpoint layer. -/
noncomputable def originalRetention {birth s : Site} (past : birth.Retention s)
    (size : s.incoming = incoming N v) :
    birth.Retention (originalProgram N route v oldID newID portID s) :=
  .layer past _ (read N route v oldID newID portID ∘ Fin.cast size)
    ((covers N route v oldID newID portID).castOld size)

/-- Any fixed complete sequence of signed observations has precisely the same
private multiplicity when its chosen endpoint words are staged by the new rows. -/
noncomputable def originalFiber (s : Site) (size : s.incoming = incoming N v) (loc : s.Local)
    (obs : List (Bool × Option ℕ)) :
    s.Fiber (inputWords N oldID portID v (oldWires N route v wire) (oldPorts N route v port) ∘ Fin.cast size) obs ≃
      (originalProgram N route v oldID newID portID s).Fiber (inputWords G newID portID (.inl v) wire port) obs := by
  rw [←read_inputs N route v oldID newID portID wire port]
  exact retainFiberEquiv s loc _ (read N route v oldID newID portID ∘ Fin.cast size)
    ((covers N route v oldID newID portID).castOld size) _ obs

/-- The sparse private program realizes the paper's actual subdivided local table for
arbitrary entries in the original program and all supplied physical input assignments. -/
theorem original_models {R : Type*} [AddCommMonoid R] [One R] (t : N.Tables R)
    (s : Site) (size : s.incoming = incoming N v) (loc : s.Local) (weight : List (Bool × Option ℕ) → R)
    (model : s.Models N oldID portID v size weight t) :
    (originalProgram N route v oldID newID portID s).Models G newID portID (.inl v) rfl weight
      (N.subdivideTables route t) := by
  intro wire port
  change (s.retain _ _).value weight (inputWords G newID portID (.inl v) wire port) = _
  refine (value_retain s loc _ (read N route v oldID newID portID ∘ Fin.cast size)
    ((covers N route v oldID newID portID).castOld size) weight (inputWords G newID portID (.inl v) wire port)).trans ?_
  rw [original_table N route v wire port t,←model (oldWires N route v wire) (oldPorts N route v port)]
  apply congrArg (s.value weight)
  funext j
  exact congrFun (read_inputs N route v oldID newID portID wire port) (Fin.cast size j)

/-- The old private choices and every prior record occur once, followed by
at most one sparse endpoint tie per old cable or exterior port. -/
theorem original_resources (s : Site) :
    let t := originalProgram N route v oldID newID portID s
    t.work = s.size ∧ t.incoming = incoming G (.inl v) ∧ t.boxes = s.boxes ∧
      t.rows.length ≤ s.rows.length + (Fintype.card (Incident N v) + Fintype.card (Attached N v)) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  exact (s.retain_count ..).le.trans (Nat.add_le_add_left (cuts_count N route v oldID newID portID) _)

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankMergedLoad

/-! # Final merged directory sizes from actual cumulative site loads

The final cell holds each site's persistent private tables and shifted records
once. Equalities bind current incident words to canonical cell cables and
external ports. These guards cost one fixed template per actual incident row.
The stored table and expanded traversal counts use the true merged ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening CellSparse CellAddresses InheritedBank Finset
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0267 (equalityCosts)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (state : N.Site → Site)

/-- Cumulative static syntax and expanded work each fit their owning site's
appropriate singleton physical record count. -/
private theorem site_load_le (v : N.Site) :
    (state v).staticNodes ≤ localRecords N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
        (fun u => u = v) ∧
      (state v).expandedLoad ≤ localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
        (fun u => u = v) := by
  simp [localRecords,testedWidth,boxCost,recordCost]
  omega

private theorem ordered_sum_le (ex : Bool) (test : N.Site → Prop) (sites : List N.Site)
    (nodup : sites.Nodup) (owned : ∀ v ∈ sites, test v) (f : N.Site → ℕ) (C : ℕ)
    (each : ∀ v ∈ sites, f v ≤ C*localRecords N ex (fun v => (state v).staticNodes)
      (fun v => (state v).expandedLoad) (fun u => u = v)) :
    (sites.map f).sum ≤ C*localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) test := by
  let near := univ.filter test
  have eq : test = fun u => id u ∈ near := by funext u; apply propext; simp [near]
  rw [eq,localRecords_near N ex _ _ id near,mul_sum,← List.sum_toFinset _ nodup]
  apply (sum_le_sum (s := sites.toFinset) (fun v hv => each v (List.mem_toFinset.mp hv))).trans
  exact sum_le_sum_of_subset (fun v hv => by simpa [near] using owned v (List.mem_toFinset.mp hv))

/-- With the real site sizes as auxiliary widths, the complete guessed and
supplied cell bank fits in three times the physical expanded load. -/
theorem merged_bank_capacity {C : Type} (cell : N.Site → C) (c : C)
    (hin : ∀ v, (state v).incoming = incoming N v) :
    let aux := fun v => (state v).size
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c ≤
      3*localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun v => cell v = c) := by
  apply stagedCapacity_le N cell c _ _ _ 2
  intro v
  have he := (site_load_le N state v).2
  have hi := wireCapacity_le N id v (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
  change incoming N v ≤ _ at hi
  change (state v).work+(state v).incoming ≤ _
  rw [hin]
  have hw : (state v).work ≤ (state v).expandedLoad := Nat.le_add_right _ _
  have hs := Nat.add_le_add (hw.trans he) hi
  simpa only [two_mul,id_eq] using hs

variable (sites : List N.Site) (offset base : N.Site → ℕ) (bindRows : N.Site → List Record)

/-- Final assembled directory on the cell's actual stable site order. -/
def mergedSiteDirectory (reports : List (List ℕ)) : Directory :=
  Directory.mergeSites sites (fun v => (state v).boxes)
    (fun v => (state v).placedRows (offset v) (base v) ++ bindRows v) reports

/-- Exact resource inequalities for the installed cell directory. Each
final tie is charged to an actual distinct incident cable or external port;
zero-width rows still consume their public descriptor. -/
theorem merged_directory_load (reports : List (List ℕ)) (test : N.Site → Prop)
    (nodup : sites.Nodup) (owned : ∀ v ∈ sites, test v) (schema : ∀ v ∈ sites, (state v).Schema)
    (slot : ∀ v ∈ sites, ∀ i < (state v).boxes.length,
      (sites.flatMap fun u => (state u).boxes).getD (base v+i) [] = (state v).boxes.getD i [])
    (shape : ∀ v ∈ sites, ∀ r ∈ bindRows v, ∃ n w a b, r = .equal n w a b)
    (count : ∀ v ∈ sites, (bindRows v).length ≤ tieRows N (fun _ => True) v) :
    let dir := mergedSiteDirectory N state sites offset base bindRows reports
    let cost := fun ex => localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) test
    dir.recordMass ≤ 1026*cost false + 1 ∧ dir.boxMass ≤ cost false + 1 ∧
      Packet.storedMass dir ≤ cost false ∧ dir.visitCount ≤ cost true := by
  intro dir cost
  let pub := fun v => (state v).staticNodes
  let pay := fun v => (state v).expandedLoad
  let one (ex : Bool) (v : N.Site) := localRecords N ex pub pay (fun u => u = v)
  let tables := fun v => (state v).boxes
  let merged := sites.flatMap tables
  let rs := fun v => (state v).placedRows (offset v) (base v) ++ bindRows v
  let bs := fun v => Directory.resolvedRows merged (rs v)
  have single (v : N.Site) (hm : v ∈ sites) :
      Directory.recordNodes (rs v) ≤ 1026*one false v ∧ Directory.blockNodes (bs v) ≤ one false v ∧
      Directory.tableNodes (tables v) ≤ one false v ∧
      ((bs v).map fun b => b.copies*b.factors.length).sum ≤ one true v := by
    let s := state v
    have h := s.placed_metrics (offset v) (base v) merged (fun r hr => (schema v hm r hr).1) (slot v hm)
    dsimp only at h
    have noBox : Directory.resolvedRows merged (bindRows v) = [] := by
      apply Directory.resolvedRows_wires
      intro r hr id b c st
      obtain ⟨n,w,a,d,rfl⟩ := shape v hm r hr
      simp
    have bseq : bs v = Directory.resolvedRows merged (s.placedRows (offset v) (base v)) := by
      dsimp only [bs,rs]
      rw [Directory.resolvedRows_append,noBox,List.append_nil]
    have rowEq : Directory.recordNodes (rs v) = Directory.recordNodes s.rows + 1025*(bindRows v).length := by
      dsimp only [rs]
      rw [Directory.recordNodes_append,h.2.1,(equalityCosts _ (shape v hm)).2]
    have load : s.staticNodes ≤ one false v ∧ s.expandedLoad ≤ one true v := site_load_le N state v
    have hties : (bindRows v).length ≤ one false v := (count v hm).trans (tieRows_le N false pub pay _ v)
    have ht := Nat.mul_le_mul_left 1025 hties
    have subs : Directory.recordNodes s.rows ≤ s.staticNodes ∧ Directory.blockNodes s.directory.blocks ≤ s.staticNodes ∧
        Directory.tableNodes s.boxes ≤ s.staticNodes := by unfold Site.staticNodes; omega
    rw [bseq,rowEq,h.2.2.1,h.2.2.2]
    refine ⟨?_,subs.2.1.trans load.1,subs.2.2.trans load.1,(Nat.le_add_left _ _).trans load.2⟩
    have hr := subs.1.trans load.1
    omega
  have hpub (f : N.Site → ℕ) (h : ∀ v ∈ sites, f v ≤ one false v) : (sites.map f).sum ≤ cost false := by
    simpa using ordered_sum_le N state false test sites nodup owned f 1 (fun v hv => by simpa using h v hv)
  have hrows := ordered_sum_le N state false test sites nodup owned (fun v => Directory.recordNodes (rs v)) 1026
    (fun v hv => (single v hv).1)
  have hblocks := hpub _ (fun v hv => (single v hv).2.1)
  have htables := hpub _ (fun v hv => (single v hv).2.2.1)
  have hvis : (sites.map (fun v => ((bs v).map fun b => b.copies*b.factors.length).sum)).sum ≤ cost true := by
    simpa using ordered_sum_le N state true test sites nodup owned _ 1 (fun v hv => by
      simpa only [one_mul] using (single v hv).2.2.2)
  exact ⟨(Directory.mergeSites_recordMass sites tables rs reports).le.trans (Nat.add_le_add_right hrows _),
    (Directory.mergeSites_boxMass sites tables rs reports).le.trans (Nat.add_le_add_right hblocks _),
    (Directory.mergeSites_storedMass sites tables rs reports).le.trans htables,
    (Directory.mergeSites_visitCount sites tables rs reports).le.trans hvis⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTapeAssembly

/-! # Parallel child rectangles and chronological appends on the actual pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

variable {R B R' B' σ : Type*} {d k : ℕ} (S : Schema R B) (T : Schema R' B')

/-- Parallel physical array. Old records and field-bit references keep their original
within-child order, and each child receives its own disjoint rectangle. -/
def Schema.parallel (k : ℕ) : Schema (Fin k × R) (Fin k × B) where
  rows := (List.finRange k).flatMap fun i => S.rows.map (i,·)
  tags z := S.tags z.2
  width z := S.width z.2
  pin z j u := (z.1,S.pin z.2 j u)

/-- Renaming between the parallel public rectangle's pins and the individual child arrays. -/
def parallelPin : Pins (Fin k × R) (Fin k × B) d → Fin k × Pins R B d
  | .inl (⟨i,r⟩,z) => (i,.inl (r,z))
  | .inr ⟨i,b⟩ => (i,.inr b)

/-- Restricting the parallel array to one owner is the concatenation of the
corresponding restrictions of its child rectangles, in chronological order. -/
theorem Schema.parallel_at (x : Fin k × Pins R B d → Bool) (key : ℕ) :
    (S.parallel k).atSite (x ∘ parallelPin) key =
      (List.finRange k).flatMap fun i => S.atSite (fun z => x (i,z)) key := by
  simp only [Schema.parallel,Schema.atSite,List.filterMap_flatMap,List.filterMap_map,Schema.read,owner,
    parallelPin,Function.comp_def]
  rfl

/-- Concatenate two physical row blocks. The first block's observation order
precedes the second, even when both contribute to a single site. -/
def Schema.append : Schema (R ⊕ R') (B ⊕ B') where
  rows := S.rows.map Sum.inl ++ T.rows.map Sum.inr
  tags := Sum.elim S.tags T.tags
  width := Sum.elim S.width T.width
  pin
    | .inl r,j,u => .inl (S.pin r j u)
    | .inr r,j,u => .inr (T.pin r j u)

/-- The chronological splice is a fixed relabeling of pins. -/
def appendPin : Pins (R ⊕ R') (B ⊕ B') d → Pins R B d ⊕ Pins R' B' d
  | .inl (.inl r,z) => .inl (.inl (r,z))
  | .inl (.inr r,z) => .inr (.inl (r,z))
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr b) => .inr (.inr b)

/-- Source order at one site after the splice, including the row boundaries. -/
theorem Schema.append_at (x : Pins R B d → Bool) (y : Pins R' B' d → Bool) (key : ℕ) :
    (S.append T).atSite (Sum.elim x y ∘ appendPin) key = S.atSite x key ++ T.atSite y key := by
  simp only [Schema.append,Schema.atSite,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Schema.read,owner,appendPin,Sum.elim_inl,Sum.elim_inr]
  rfl

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- Put a carried child pin array into the concrete parallel tape without a gate. -/
noncomputable def parallelFramePins (f : Frame σ (Fin k × Pins R B d)) : Frame σ (Pins (Fin k × R) (Fin k × B) d) :=
  f.select parallelPin

/-- Combine the physical emitters for two successive immutable blocks. -/
noncomputable def appendFrame (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) :
    Frame σ (Pins (R ⊕ R') (B ⊕ B') d) := (parallelFrame f g).select appendPin

/-- No gate rewrites an existing row while assembling the two output blocks. -/
theorem appendFrame_size (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) :
    (appendFrame f g).size = f.size+g.size := by simp [appendFrame]

/-- The executable chronological append gives exactly the two semantic row lists. -/
theorem appendFrame_at (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) (x : σ → Bool) (key : ℕ) :
    (S.append T).atSite ((appendFrame f g).eval x) key = S.atSite (f.eval x) key ++ T.atSite (g.eval x) key := by
  have eval : (appendFrame f g).eval x = Sum.elim (f.eval x) (g.eval x) ∘ appendPin := by
    funext z
    rcases z with ⟨(r|r),j⟩ | (b|b) <;> simp [appendFrame,appendPin]
  rw [eval,S.append_at]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTapeRekey

/-! # Translation of the frozen rows to a successor site directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B V T : Type*} {d d' n : ℕ} (S : Schema R B)

/-- An immutable block contributes an ordered sequence of marked records at each real site.
Its row order and relocation fields remain visible before the block is appended. -/
structure Schema.Block (x : Pins R B d → Bool) (key : V → ℕ) (records : V → List (List (Kind × ℕ))) : Prop where
  /-- Every enabled physical row is owned by a real site. -/
  owners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = key v
  /-- A stable scan gives every individual record, in the order of its marked fields. -/
  atSite : ∀ v, S.atSite x (key v) = records v

variable {x : Pins R B d → Bool} {key : V → ℕ} {records : V → List (List (Kind × ℕ))}

/-- Keys outside the true site's image have no record, including keys in unused rectangle slots. -/
theorem Schema.Block.fresh (h : S.Block x key records) (a : ℕ) (outside : ∀ v, key v ≠ a) :
    S.atSite x a = [] := by
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r hr
  by_cases enabled : x (.inl (r,.inl ())) = true
  · obtain ⟨v,hv⟩ := h.owners r hr enabled
    simp [enabled,hv,outside]
  · simp [enabled]

variable [Fintype R] [Fintype B] (old : Fin n ↪ Fin (2^d)) (new : Fin n ↪ Fin (2^d'))

private noncomputable def keys : Frame (Pins R B d) (R × Fin d') :=
  PackedLookup.lookup (layout (Fin n) R) old (fun v => fixed (new v)) (fun r j => .input (.inl (r,.inr j)))

private def rekeyPin : Pins R B d' → Pins R B d ⊕ (R × Fin d')
  | .inl (r,.inl ()) => .inl (.inl (r,.inl ()))
  | .inl (r,.inr j) => .inr (r,j)
  | .inr b => .inl (.inr b)

/-- Translate all physical owner words in one batch. Presence bits and the immutable payload
are forwarded directly, including fields whose stored width differs from the new key width. -/
noncomputable def rekey : Frame (Pins R B d) (Pins R B d') :=
  (keys (R := R) (B := B) old new).withInput.select rekeyPin

/-- Size of the stable site-key translation for a single inherited rectangle. -/
theorem rekey_size : (rekey (R := R) (B := B) old new).size ≤ lookupCost n (Fintype.card R) d d' := by
  have h := queries_size (layout (Fin n) R) (fun u => fixed (σ := Pins R B d) (old u))
    (fun u => fixed (new u)) (fun r j => .input (.inl (r,.inr j)))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [rekey,Frame.select_size,Frame.withInput_size,keys,PackedLookup.lookup,lookupCost,Fintype.card_fin,
    Nat.mul_one] using h

private theorem owner_rekey (z : Pins R B d → Bool) (r : R) (v : Fin n) (hv : owner z r = (old v).val) :
    owner ((rekey old new).eval z) r = (new v).val := by
  simp only [owner,rekey,Frame.select_eval,rekeyPin,Frame.withInput_eval_inr,keys]
  let request := fun (a : R) (j : Fin d) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (Sum.inl (a,Sum.inr j)) : VPVNP.VerifierNetwork.Expr (Pins R B d))
  have h := PackedLookup.lookup_value (layout (Fin n) R) old (fun u => fixed (new u)) request z r v hv
  exact h.trans (fixed_value z _)

/-- Translating the owner keys preserves every per-site list and all its record boundaries.
Only true owners are required to have valid old keys. -/
theorem Schema.Block.rekey {sites : V ↪ Fin n} (h : S.Block x (fun v => (old (sites v)).val) records) :
    S.Block ((FrozenTape.rekey old new).eval x) (fun v => (new (sites v)).val) records := by
  constructor
  · intro r hr active
    obtain ⟨v,hv⟩ := h.owners r hr (by simpa [FrozenTape.rekey,rekeyPin] using active)
    exact ⟨v,owner_rekey old new _ r _ hv⟩
  · intro v
    rw [← h.atSite v,Schema.atSite,Schema.atSite]
    apply List.filterMap_congr
    intro r hr
    have active : (FrozenTape.rekey old new).eval x (.inl (r,.inl ())) = x (.inl (r,.inl ())) := by
      simp [FrozenTape.rekey,rekeyPin]
    have read : S.read ((FrozenTape.rekey old new).eval x) r = S.read x r := by
      simp [Schema.read,FrozenTape.rekey,rekeyPin]
    by_cases en : x (.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := h.owners r hr en
      simp only [active,en,true_and,owner_rekey old new _ r _ hu,hu,Fin.val_inj,new.injective.eq_iff,
        old.injective.eq_iff,read]
    · simp [active,en]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedLayerFreeze

/-! # Fixed circuit freezing every retained interval on a physical branch

Old interval spans and offsets come from the public cut circuit. The complete
emitted nine-word row reads the real old and successor singleton-cell starts.
A bound on the actual expanded load discharges every numerical field guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Public output of one fixed-slot inherited row. -/
abbrev Output (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Fin 9 × Fin w))

variable {D m s old np seeds C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 "src₀" => inputs e oldF newF cut work extent occupied portUsed successor

/-- The structural source assumptions name only upstream physical fields and local
size bounds. Site tables and branch profiles remain universally quantified. -/
structure RealInputs {P : Type*} {A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
    (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool) : Prop where
  /-- The old endpoint and width pins correspond to this sparse physical presentation. -/
  previous : Views.EndpointData p.layout oldF siteID oldID portID x
  /-- The successor endpoint and width pins name the actual chosen sewn branch. -/
  current : Views.EndpointData (output e p bin perm positive first q).layout newF (siteRows e p siteID seed)
    (outputRows e p bin perm positive first q oldID seed) portID x
  /-- No virtual old-site incidence array overflows the word field. -/
  oldFits : ∀ v, incoming p.layout v < 2^w
  /-- No virtual successor incidence array overflows the field. -/
  newFits : ∀ v, incoming (output e p bin perm positive first q).layout v < 2^w
  /-- The site-work directory stores the full persistent old work. -/
  workRead : ∀ v, value (x ∘ work (siteID v)) = (states v).work
  /-- The extent column stores the old site's work and current incidence. -/
  extentRead : ∀ v, value (x ∘ extent (siteID v)) = (states v).size
  /-- Values furnished by the actual clipped interval pass. -/
  cuts : ∀ z b a, value (fun j => cut.eval x ((oldID z,b),a,j)) =
    a.read (priorDescriptor (m := m) p bin perm binName z b)
  /-- Occupancy of the complete successor edge directory. -/
  success : ∀ i, x (successor i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q oldID seed)
  /-- The old intrinsic program has the canonical incoming extent. -/
  incomingSize : ∀ v, (states v).incoming = incoming p.layout v
  /-- Cumulative payload accounts for the old work. -/
  oldWork : ∀ v, (states v).work ≤ payload v
  /-- Every retained site belongs to a true expanded tile within the word field. -/
  room : ∀ v : p.layout.Site, ∃ test : (output e p bin perm positive first q).layout.Site → Prop,
    test (.inl v) ∧ localRecords (output e p bin perm positive first q).layout true
      (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test < 2^w

/-- One gate list freezes all old interval commands for every accepted geometric
branch. The evaluator receives only current physical registers and the two
site-prefix lookups. Each active slot emits exactly nine tagged packet fields. -/
theorem exists_frozen :
    ∃ f : Frame σ (Row old D np × Output d w),
      f.size ≤ (table e oldF newF cut work extent).size +
        Fintype.card (Row old D np)*(1+d+6*w)*(30*d+16) + 1 +
        Fintype.card (Row old D np)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (src₀).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (src₀).eval x (r,.inr (.inl j))) ∧
      ∀ {P : Type*} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A] (p : Pack D P bits K)
        (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
        (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
        (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
        (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool),
        RealInputs e oldF newF cut work extent successor p bin perm binName positive first q
          siteID oldID portID seed states prior payload x →
        ∀ (v : p.layout.Site) (r : LayerRow p v),
          let row := name p oldID portID v r
          let newID := outputRows e p bin perm positive first q oldID seed
          let slice := layerSlice e p bin perm binName positive first q v oldID newID portID r
          List.ofFn (fun i => (kind i,value (fun j => f.eval x (row,.inr (.inr (i,j)))))) =
            marked (slice.record (states v)) := by
  obtain ⟨f,hf,hactive,howner,fields⟩ := emit d w (src₀)
  refine ⟨f,?_,hactive,howner,?_⟩
  · have hs := inputs_size e oldF newF cut work extent occupied portUsed successor
    omega
  · intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h v r row newID slice
    have hr := input_command e oldF newF cut work extent occupied portUsed successor p bin perm binName positive first q
      siteID oldID portID seed h.previous h.current h.oldFits h.newFits states h.workRead h.extentRead h.cuts h.success v r
    obtain ⟨test,hv,cap⟩ := h.room v
    have fits := command_room e p bin perm binName positive first q v oldID newID portID r (states v)
      prior payload (h.incomingSize v) (h.oldWork v) test hv cap _ hr
    exact (fields x row fits.1 fits.2.1 fits.2.2).trans (congrArg marked hr)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankTerminalScalarBound

/-! # Magnitudes of all frozen and cable-dependent terminal operands

The ordinal in an empty interval can reach the end of the old bin. Charging
the original bin population also covers these rows, without requiring any
positive overlap at the terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    {S : Type} (bin : N.Edge → Option S) (perm : Fin D → Equiv.Perm S) (m : ℕ) (names : S → ℕ)

/-- Both the clipped width and the untrimmed ordinal are bounded by the
old bin's population, up to a factor two for the latter. -/
theorem descriptor_numeric {a : S} (z : {z : N.Edge // bin z = some a}) (b : Band D) :
    let d := descriptor N bin perm m names z b
    d.span ≤ count N bin a ∧ d.ordinal ≤ 2*count N bin a := by
  intro d
  have hc : (∑ i : {i : N.Edge // bin i = some a}, N.width i.val) = count N bin a := by
    simp [count,BinBits,Fintype.card_sigma]
  have hw : d.width ≤ count N bin a := (Finset.single_le_sum (f := fun i : {i : N.Edge // bin i = some a} =>
    N.width i.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)).trans_eq hc
  have hs : d.start ≤ count N bin a := by
    apply le_trans _ hc.le
    apply Finset.sum_le_sum
    intro i _
    change (if cableName N i.val < cableName N z.val then N.width i.val else 0) ≤ N.width i.val
    split <;> omega
  unfold CutDescriptor.span CutDescriptor.ordinal CutDescriptor.localStart overlapWidth cutOffset
  omega

omit [NeZero D] in
/-- Total old cable width bounds each actual bin, without an assumption
about the size of the names assigned to those bins. -/
theorem population_le_total (a : S) : count N bin a ≤ ∑ z, N.width z := by
  rw [count_eq_sum]
  apply Finset.sum_le_sum
  intro z _
  split <;> omega

end Shortening.SeedIntervals

namespace Packing.Inherited

open Crossing Crossing.Profile.Cell CellSparse Shortening Shortening.SeedIntervals Shortening.StaticRows
  Shortening.CombiningStep InheritedProfile BankSite BankJoint BankCharges BankPacket BankCircuit CellAddresses
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0164 (slice_le)
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (B : ℕ) (pool : ∀ s, count p.layout bin s ≤ B)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "raw₀" => InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID

include cap pool in
private theorem hook_fields_le (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) (src : Bool) :
    Packet.RecordFields (terminalHook e p bin perm positive first q a id work₀ siteID edgeID portID binName d z src)
      (birthScalarLimit e M B) := by
  let u := seedHook e p bin perm a d z src
  let v := incidentSite G u false
  let v' : {x : (G).Site // id x = v} := ⟨v,rfl⟩
  let wire := incidentWire G u false
  let sb := siteBase G id v siteID work₀ v'
  let wb := wireBase G id v edgeID portID work₀ v' wire
  let desc := descriptor p.layout bin perm m binName z (some (d,true))
  let L := terminalLayout (blocks p.layout bin perm m a) m (q a).val
  let row : Unit ⊕ Unit ⊕ Fin e.count := .inr (.inl ())
  let base := (L.port row).base
  let S₀ := birthCapacity e M
  have hbank := birthBank_le e p bin perm positive first q tile prior payload M cap v
  have hsb : sb ≤ S₀ := ((Nat.le_add_right _ _).trans (siteBase_fits G id v siteID work₀ v')).trans
    ((Nat.le_add_right _ _).trans hbank)
  have hwb : wb ≤ S₀ := (wireBase_le G id v edgeID portID work₀ v' wire).trans hbank
  have hbase : base ≤ S₀ := by
    have hs := site_le e p bin perm positive first q tile prior payload M cap a (.inr (.inl first))
    have hb := slice_le L row .base
    change base ≤ Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*L.stride at hb
    change _ + Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*L.stride ≤ _ at hs
    have h : BankCharges.bound e*M ≤ S₀ := by dsimp [S₀,birthCapacity]; rw [Nat.add_mul]; omega
    exact hb.trans ((Nat.le_add_left _ _).trans (hs.trans h))
  obtain ⟨hspan,hord⟩ := descriptor_numeric p.layout bin perm m binName z (some (d,true))
  change desc.span ≤ _ at hspan
  change desc.ordinal ≤ _ at hord
  have hp := pool (perm d a)
  change (1 ≤ _ ∧ desc.span ≤ _ ∧
    (sb+base+desc.ordinal*1 ≤ _ ∧ 0 ≤ _ ∧ 1 ≤ _) ∧ (wb ≤ _ ∧ 0 ≤ _ ∧ 1 ≤ _)) ∧ True
  dsimp only [S₀] at hsb hwb hbase
  simp only [birthScalarLimit,Nat.mul_one,and_true]
  repeat' constructor <;> omega

include cap pool in
/-- All actual scalar words of a fresh terminal, including every cable-dependent
hook row in the physical order. Empty intervals retain their computed ordinal. -/
theorem terminal_scalarBound (hm : 0 < m) (t : Fin D × Bool) :
    (terminalSite e p bin perm positive first q a siteID edgeID portID binName t).ScalarBound
      (birthScalarLimit e M B) := by
  apply birthScalar_of_records
  intro r hr
  simp only [terminalSite,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append] at hr
  rcases hr with ht | hh
  · change r ∈ (format e first (.inr (.inl t))).2.map (RecordCode.read (terminalWords e raw₀ t)) at ht
    exact (emitted_recordFields e first (.inr (.inl t)) (terminalWords e raw₀ t) (birthCapacity e M)
      (fun i => birthPrepared_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
        hm (pin e (.inr (.inl t)) i)) r ht).mono (birthFrozen_le e first (.inr (.inl t)) M B)
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    exact hook_fields_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
      binName B pool t.1 z _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPaidScalarBound

/-! # Actual operands of a repeated paid site at birth

Its full repeated bundle occupies two consecutive work areas. An incoming
bundle's intrinsic start may coincide with the end of its bank at width zero.
Both cases obey the same scalar cap as the origin and terminal profiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  InheritedProfile InheritedBank BankCharges BankPacket
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) (i : Fin e.count) (v : (e.net i).Site) {ne np : ℕ}
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (position : e.Entry → ℕ)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "ws" => PaidBox.widths (e.net i) v
local notation3 "c₀" => (q a).val i
local notation3 "start₀" => PaidSite.starts e p bin perm positive first q a i v edgeID portID
local notation3 "site₀" => PaidPhysical.site e p bin perm positive first q a i v
local notation3 "V₀" => (Sum.inr (Sum.inr ⟨i,v⟩) : TemplateSite e)

include cap hm in
/-- The physical source, affine copy headers and zero local box number of
every stored paid row fit the common numerical cap. This includes a paid
site of multiplicity zero, whose private table is still stored once. -/
theorem paid_scalarBound (B : ℕ) :
    (PaidSite.physical e p bin perm positive first q a i v edgeID portID position).ScalarBound
      (birthScalarLimit e M B) := by
  let S₀ := birthCapacity e M
  let C := BankCharges.bound e*M
  let data := PaidSite.source ws c₀ start₀
  let x := PaidBinding.fields ws c₀ 0 0 data
  have hb : C ≤ S₀ := by dsimp [C,S₀,birthCapacity]; rw [Nat.add_mul]; omega
  have hinc : incoming G site₀ ≤ M :=
    (Nat.le_add_left _ _).trans ((payload_incoming_le G (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) site₀
      (fun z => tile z = tile site₀) rfl).trans (cap (tile site₀)))
  have hwork : PaidSite.work ws c₀ ≤ C := by
    have hs := site_le e p bin perm positive first q tile prior payload M cap a V₀
    change _ + c₀*(1+2*PaidBox.arity e i v) ≤ C at hs
    change c₀*PaidBox.arity e i v + c₀*PaidBox.arity e i v ≤ C
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2] at hs
    omega
  have room := PaidSite.physical_room e p bin perm positive first q a i v edgeID portID
  obtain ⟨_,hh⟩ := header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap a
  have hx : ∀ b, x b ≤ S₀ := by
    rintro (_ | _ | h | r)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (hh i v h).trans hb
    · have start : start₀ r ≤ M := ((Nat.le_add_right _ _).trans (room r)).trans hinc
      change PaidSite.work ws c₀ + start₀ r ≤ S₀
      exact (Nat.add_le_add hwork start).trans_eq (by dsimp [C,S₀,birthCapacity]; rw [Nat.add_mul,Nat.one_mul])
  apply birthScalar_of_records
  intro r hr
  change r ∈ (PaidSite.born ws c₀ (incoming G site₀) start₀ (PaidBox.tableFactor e position i v)).directory.records at hr
  rw [PaidSite.directory] at hr
  change r ∈ (format e first V₀).2.map (RecordCode.read x) at hr
  exact (emitted_recordFields e first V₀ x S₀ hx r hr).mono (birthFrozen_le e first V₀ M B)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankRoundRowSize

/-! # Scalar field count of every stored row throughout a crossing round

Retained cuts add equalities. The new profile sites draw their rows from the
fixed alphabet of the paid crossing identity, and the paid boxes add only
equalities and a box reference. A single row bound thus propagates through
all selected rounds without a factor depending on the number of rounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Rebasing the stored ordinal of a paid box preserves its number of fields. -/
@[simp] theorem Record.packet_length_rebaseBox (r : Record) (base : ℕ) :
    (Packet.record (r.rebaseBox base)).length = (Packet.record r).length := by cases r <;> rfl

end CellSparse

namespace Packing.Inherited

open CellSparse Crossing Shortening Shortening.CombiningStep Shortening.StaticRows
  BankPacket BankJoint InheritedProfile
open scoped Classical

/-- Bound on the number of fields passed to the individual public row printer. -/
def Site.RowBound (s : Site) (R : ℕ) : Prop := ∀ r ∈ s.rows, (Packet.record r).length ≤ R

/-- A retained site adds one nine-field equality per translated interval. -/
theorem Site.rowBound_retain (s : Site) {R : ℕ} (h : s.RowBound R) (hR : 9 ≤ R)
    (n : ℕ) (cuts : List Slice) : (s.retain n cuts).RowBound R := by
  intro r hr
  rw [s.retain_rows,List.mem_append] at hr
  rcases hr with hr | hr
  · exact h r hr
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact hR

/-- The absolute placement preserves the same per-row bound in the merged packet. -/
theorem Site.rowBound_placed (s : Site) {R : ℕ} (h : s.RowBound R) (off base : ℕ) :
    ∀ r ∈ s.placedRows off base, (Packet.record r).length ≤ R := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  simpa only [Record.packet_length_rebaseBox,Record.packet_length_shift] using h t ht

namespace PaidSite

/-- Every field list in a newly installed paid box is an equality or a single box reference. -/
theorem born_rowBound {n : ℕ} (w : Fin n → ℕ) (c input : ℕ) (starts : Fin n → ℕ) (f : Factor) :
    (born w c input starts f).RowBound 9 := by
  intro r hr
  change r ∈ (born w c input starts f).directory.records at hr
  rw [directory] at hr
  change r ∈ (Paid.rows w).map (RecordCode.read (PaidBinding.fields w c 0 0 (source w c starts))) at hr
  rw [Paid.read_rows,PaidBox.decode,List.map_append,List.mem_append] at hr
  rcases hr with hr | hr
  · rw [List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact Nat.le_refl 9
    · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hr
      subst r
      exact (by decide : 5 ≤ 9)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact Nat.le_refl 9

end PaidSite

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- A fixed coefficient chosen from the paid alphabet and initial grid rows
also bounds every actual row at every successor site. -/
theorem roundSites_rowBound {R : ℕ} (hR : 16*(e.count+1) ≤ R) (ho : ∀ v, (old v).RowBound R)
    (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).RowBound R := by
  have h9 : 9 ≤ R := by omega
  change SiteShape e p S at v
  rcases v with oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (old oldV).rowBound_retain (ho _) h9 _ _
  · let s := originSite e p bin perm positive first q a siteID edgeID portID
    let x := originWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID)
    have hr : s.rows = (origin m first).map (RecordCode.read x) := by
      simp [s,originSite,Site.rows,emitted,BankJoint.rows,x]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr] at h
    exact (origin_read_row_size m x first r h).trans hR
  · let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let x := terminalWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID) t
    let tail := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    have hr : s.rows = (terminal m).map (RecordCode.read x) ++ tail := by
      simp [s,terminalSite,Site.rows,emitted,BankJoint.rows,x,tail]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr,List.mem_append] at h
    rcases h with h | h
    · exact (terminal_read_row_size m x r h).trans hR
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      exact h9
  · intro r hr
    exact (PaidSite.born_rowBound _ _ _ _ _ r hr).trans h9

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenBottomRows

/-! # Immutable public row frames at the leaves of the pack history

At a bottom site the repeat record and its grouped incidence ties depend only
on the public grid, its numbering and the copy count. Two shared constant
gates emit their exact tagged words. Extra reserved row slots are disabled
and contribute no scalar payload. The stored order agrees with the original
site program at every genuine owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Bottom

open CellSparse ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0313 (flat_single)
open scoped Classical

variable {V : Type} [Fintype V] (rows : V → List Record) (holes width : ℕ)

/-- Genuine record slots, indexed in their site's original order, plus unused reservations. -/
abbrev Row := (Σ v, Fin (rows v).length) ⊕ Fin holes

/-- The exact scalar tags and values of a live row; no fields are stored for a hole. -/
def fields : Row rows holes → List (Kind × ℕ)
  | .inl ⟨v,i⟩ => marked (rows v)[i.val]
  | .inr _ => []

/-- A scalar bit of an actual frozen row. -/
abbrev Payload := Σ r : Row rows holes, Fin (fields rows holes r).length × Fin width

private noncomputable def siteList := List.ofFn ((Fintype.equivFin V).symm)

private def siteRows (v : V) : List (Row rows holes) :=
  (List.finRange (rows v).length).map (fun i => .inl ⟨v,i⟩)

/-- Static relocation roles and bit locations of the original public record block. -/
noncomputable def schema : Schema (Row rows holes) (Payload rows holes width) where
  rows := (siteList (V := V)).flatMap (siteRows rows holes) ++ (List.finRange holes).map Sum.inr
  tags r := (fields rows holes r).map Prod.fst
  width _ := width
  pin r i j := ⟨r,⟨i.val,by simpa only [List.length_map] using i.isLt⟩,j⟩

variable {d : ℕ} (id : V ↪ Fin (2^d))

/-- Output assignment for the public schema. Unused row keys are encoded as zero. -/
noncomputable def assignment : Pins (Row rows holes) (Payload rows holes width) d → Bool
  | .inl (.inl _,.inl _) => true
  | .inl (.inr _,.inl _) => false
  | .inl (.inl ⟨v,_⟩,.inr j) => (numberWords d).symm (id v) j
  | .inl (.inr _,.inr _) => false
  | .inr ⟨r,i,j⟩ => (numberWords width).symm (Fin.ofNat (2^width) (fields rows holes r)[i.val].2) j

/-- The real two-gate nonuniform leaf frame with public output wiring. -/
noncomputable def frame {σ : Type*} [Fintype σ] :
    Frame σ (Pins (Row rows holes) (Payload rows holes width) d) :=
  ((Frame.initial (_root_.id : σ → σ)).step (fun b : Bool => .const b)).select (assignment rows holes width id)

/-- Gate count stays two; all published addresses are charged separately as pins. -/
theorem frame_size {σ : Type*} [Fintype σ] : (frame (σ := σ) rows holes width id).size ≤ 2 := by
  have h := Frame.step_size_le (Frame.initial (_root_.id : σ → σ)) (fun b : Bool => .const b) 1
    (fun _ => le_rfl)
  simpa only [frame,Frame.select_size,Frame.initial_size,Fintype.card_bool,Nat.zero_add,Nat.mul_one] using h

/-- Every physical pin has exactly its frozen value on every input to this leaf frame. -/
theorem frame_eval {σ : Type*} [Fintype σ] (x : σ → Bool) :
    (frame rows holes width id).eval x = assignment rows holes width id := by
  funext z
  simp only [frame,Frame.select_eval,Frame.step_eval]
  rfl

/-- Fit of the actual published words in the producer's chosen width. -/
def Fits := ∀ v (r : Record), r ∈ rows v → ∀ z ∈ marked r, z.2 < 2^width

private theorem read_fields (fit : Fits rows width) (r : Row rows holes) :
    (schema rows holes width).read (assignment rows holes width id) r = fields rows holes r := by
  have room (z) (hz : z ∈ fields rows holes r) : z.2 < 2^width := by
    rcases r with ⟨v,i⟩ | h
    · exact fit v _ (List.getElem_mem _) z hz
    · simp [fields] at hz
  apply List.ext_getElem
  · simp [Schema.read,schema]
  · intro j hj hk
    simp only [Schema.read,schema,List.getElem_ofFn,assignment]
    change (((fields rows holes r).map Prod.fst)[j]'(by simpa using hk),value ((numberWords width).symm
      (Fin.ofNat (2^width) (fields rows holes r)[j].2))) = _
    rw [List.getElem_map,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt (room _ (List.getElem_mem hk))]

omit [Fintype V] in
private theorem live_owner (v : V) (i : Fin (rows v).length) :
    owner (assignment rows holes width id) (.inl ⟨v,i⟩) = (id v).val :=
  value_encode (id v)

private theorem at_siteRows (fit : Fits rows width) (u v : V) :
    (siteRows rows holes u).filterMap (fun r => if assignment rows holes width id (.inl (r,.inl ())) ∧
      owner (assignment rows holes width id) r = (id v).val then some ((schema rows holes width).read
      (assignment rows holes width id) r) else none) =
    if u=v then (rows v).map marked else [] := by
  by_cases he : u=v
  · subst u
    simp only [siteRows,List.filterMap_map,Function.comp_def,assignment,live_owner,read_fields rows holes width id fit,
      fields,and_self,ite_true]
    rw [List.filterMap_eq_map_iff_forall_eq_some.mpr (fun _ _ => rfl)]
    simp only [← List.ofFn_eq_map,List.ofFn_getElem_eq_map]
  · have hn : (id u).val ≠ (id v).val := fun e => he (id.injective (Fin.ext e))
    simp [siteRows,List.filterMap_map,assignment,live_owner,hn,he]

/-- Reading the live rows by owner recovers the original public site-local list,
including exact numeric words, tag positions, empty sites and unused reservations. -/
theorem atSite (fit : Fits rows width) (v : V) :
    (schema rows holes width).atSite (assignment rows holes width id) (id v).val = (rows v).map marked := by
  let pick := fun r => if assignment rows holes width id (.inl (r,.inl ())) ∧
      owner (assignment rows holes width id) r = (id v).val then some ((schema rows holes width).read
      (assignment rows holes width id) r) else none
  have skip : ((List.finRange holes).map Sum.inr).filterMap pick = [] := by
    simp [pick,List.filterMap_map,assignment]
  have hflat (vs : List V) :
      (vs.flatMap (siteRows rows holes)).filterMap pick =
        vs.flatMap (fun u => if u=v then (rows v).map marked else []) := by
    induction vs with
    | nil => rfl
    | cons u vs ih => simp only [List.flatMap_cons,List.filterMap_append,at_siteRows rows holes width id fit u v,ih,pick]
  change (((siteList (V := V)).flatMap (siteRows rows holes) ++ (List.finRange holes).map Sum.inr).filterMap pick) = _
  rw [List.filterMap_append,skip,List.append_nil,hflat]
  have nd : (siteList (V := V)).Nodup := List.nodup_ofFn.mpr (Fintype.equivFin V).symm.injective
  have mem : v ∈ siteList (V := V) := List.mem_ofFn.mpr ⟨(Fintype.equivFin V) v,Equiv.symm_apply_apply ..⟩
  exact (flat_single _ v (fun _ => (rows v).map marked) nd).trans (ite_eq_left mem)

/-- The actual frame satisfies the frozen-tape interface at birth, before any
adaptive parallel placement or shortening step. -/
theorem image {σ : Type*} [Fintype σ] (fit : Fits rows width) (x : σ → Bool)
    (states : V → Site) (same : ∀ v, (states v).rows = rows v) :
    (schema rows holes width).Image ((frame rows holes width id).eval x) (id.trans Fin.valEmbedding) states := by
  rw [frame_eval]
  constructor
  · intro r _ active
    rcases r with ⟨v,i⟩ | h
    · exact ⟨v,live_owner rows holes width id v i⟩
    · cases active
  · intro v
    rw [same]
    exact atSite rows holes width id fit v

/-- Number of frozen slots in the padded static representation. -/
theorem card_rows : Fintype.card (Row rows holes) = (∑ v, (rows v).length)+holes := by
  simp [Row]

/-- Each real scalar has the chosen bit width. Disabled reservations have no payload. -/
theorem card_payload :
    Fintype.card (Payload rows holes width) = (∑ r : Row rows holes, (fields rows holes r).length)*width := by
  simp only [Payload,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Finset.sum_mul]

end Packing.Inherited.FrozenTape.Bottom

end BorderVNP
end Computability
end OAI

end
