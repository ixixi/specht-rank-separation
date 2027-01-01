module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0481
public import OAI.Computability.BorderVNP.PlaneProof.S0440B
public import OAI.Computability.BorderVNP.PlaneProof.S0480B
public import OAI.Computability.BorderVNP.PlaneProof.S0483B
public import OAI.Computability.BorderVNP.PlaneProof.S0482B
public import OAI.Computability.BorderVNP.PlaneProof.S0233
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0479
public import OAI.Computability.BorderVNP.PlaneProof.S0441B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeRouteCommonOwners

/-! # A common team assignment from the actual public data, labels and declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission Packing.Directory

variable (a : CubeArena.Layout) (frame : ℕ) (axis : Fin (a.n+1)) (R : ℕ)
local notation "weights" => weightLayout a frame axis.val

private theorem array_word (m : ℕ → ℕ) (saved : ℕ) {x : ℕ} (lo : a.publicBase ≤ x) (hi : x < a.powerBase) :
    powerHeaderImage a saved m x = m x := by
  change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) m) x = _
  rw [headerImage_outside _ _ _ _ _ _ (.inr ((arena_label_arrays a).1.trans lo))]
  simp [CubePowers.image,show ¬a.powerBase ≤ x by omega]

/-- The power and header passes retain precisely the label and incoming demand of every cell. -/
theorem cell_words_after_header (m : ℕ → ℕ) (saved c : ℕ) (hc : c < a.cells) :
    powerHeaderImage a saved m (a.publicBase+c) = m (a.publicBase+c) ∧
      powerHeaderImage a saved m (a.demands+c) = m (a.demands+c) := by
  obtain ⟨_,endLabels,startData,endData,widths⟩ := arena_label_arrays a
  exact ⟨array_word a m saved (by omega) (by omega),array_word a m saved (by omega) (by omega)⟩

/-- The shared dense declaration seen by the physical group schedule is exactly the table
in the pinned nine-stage return. This holds through both intervening directory writers. -/
theorem NativeEntry.stored_rows {w controls : ℕ} {input orig final : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}
    (entry : NativeEntry a frame controls axis R input orig final)
    (sources : DirectorySources a frame controls axis P w final)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1)
    (table : ∀ m, P m → CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows) :
    CubeLengths.StoredRows input (a.header.header+13+a.header.entries) rows := by
  obtain ⟨assigned,res,im⟩ := entry.image
  obtain ⟨ms,mc,prop,cells,pairs⟩ := sources
  have stored := table (readings ms) prop
  intro u v j
  let x := a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).val
  have rowLt := (CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).isLt
  have below : x < a.header.packetBase := by
    change _ < a.header.d*a.header.d*(a.n+1) at rowLt
    simp only [x,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,axes]
    omega
  obtain ⟨hh,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  have hp := (arena_label_arrays a).1
  have actual := scheduled_before a res im.pairRows ⟨rfl,rfl,rfl,rfl,rfl⟩ (x:=x) (by omega)
  have after := pairs.outside x (Or.inl (by change x < a.pairDirectory; omega))
  have c := (a.cellWriter frame controls axis).written_outside (readings ms) (a.cellWriter frame controls axis).cells x
    (Or.inl (by change x < a.hostDirectory; omega))
  change input x = _
  rw [← actual,after,congrFun cells x,c]
  exact stored u v j

private theorem row_word {m : ℕ → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (stored : CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows)
    (s t : ℕ) (hs : s < a.header.d) (ht : t < a.header.d) :
    m ((weights).rowAddr s t) = rows (Sym2.mk ⟨min s t,(min_le_left s t).trans_lt hs⟩ ⟨max s t,max_lt hs ht⟩) axis := by
  let x : Fin a.header.d := ⟨min s t,(min_le_left s t).trans_lt hs⟩
  let y : Fin a.header.d := ⟨max s t,max_lt hs ht⟩
  have le : x ≤ y := (min_le_left s t).trans (le_max_left s t)
  have read := stored x y axis
  rw [CubeLengths.entryOrder_val,ite_eq_left le] at read
  simpa only [x,y,weightLayout,GroupWeights.Layout.rowAddr,Nat.add_assoc] using read

private theorem loads_prefix (left right : ℕ → ℕ) (k : ℕ) (eq : ∀ j < k, left j=right j) :
    TeamNative.loads R left k=TeamNative.loads R right k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [TeamNative.loads,TeamNative.loads,ih (fun j hj => eq j (by omega)),eq k (by omega)]

/-- The same physical declaration and actual native per-cell words force the same integer
histogram, greedy owner of each symbol and receiving team of each placed cell. -/
theorem common_owners {u v : ℕ → ℕ} (positive : 0 < a.header.d)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (first : CubeLengths.StoredRows u (a.header.header+13+a.header.entries) rows)
    (second : CubeLengths.StoredRows v (a.header.header+13+a.header.entries) rows)
    (cells : ∀ c < a.cells, u (a.publicBase+c)=v (a.publicBase+c) ∧ u (a.demands+c)=v (a.demands+c)) :
    (∀ s < a.header.d, (weights).weight u s=(weights).weight v s) ∧
      (∀ s : Fin a.header.d, TeamNative.owner R ((weights).weight u) s.val =
        TeamNative.owner R ((weights).weight v) s.val) ∧
      ∀ c < a.cells, a.receivingOwner frame axis R u c = a.receivingOwner frame axis R v c := by
  have symbol (c : ℕ) (hc : c < a.cells) : (weights).symbol u c = (weights).symbol v c := by
    change u (a.publicBase+c)/_ % _ = v (a.publicBase+c)/_ % _
    rw [(cells c hc).1]
  have same (s : ℕ) (hs : s < a.header.d) : (weights).weight u s=(weights).weight v s := by
    unfold GroupWeights.Layout.weight
    congr 1
    · apply Finset.sum_congr rfl
      intro q _
      have modLt := Nat.mod_lt q positive
      unfold GroupWeights.Layout.rowCharge
      rw [show (weights).groups = a.header.d from rfl]
      rw [row_word a frame axis first s (q%a.header.d) hs modLt,row_word a frame axis second s (q%a.header.d) hs modLt]
    · apply Finset.sum_congr rfl
      intro c hc
      have inside : c < a.cells := Finset.mem_range.mp hc
      unfold GroupWeights.Layout.dataCharge
      rw [symbol c inside]
      change (if _ then u (a.demands+c) else 0) = if _ then v (a.demands+c) else 0
      rw [(cells c inside).2]
  have owners (s : Fin a.header.d) : TeamNative.owner R ((weights).weight u) s.val =
      TeamNative.owner R ((weights).weight v) s.val :=
    congrArg firstMinimum (loads_prefix R _ _ s.val (fun j hj => same j (hj.trans s.isLt)))
  refine ⟨same,owners,fun c hc => ?_⟩
  unfold CubeArena.Layout.receivingOwner
  rw [symbol c hc]
  exact owners ⟨(weights).symbol v c,Nat.mod_lt _ positive⟩

/-- Reindex the data compiler's placement by the common receiver assignment, using
only cell numbers that actually occur in its positive-width directory. -/
theorem DemandInput.congr_owner {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {w : ℕ}
    {pub : Arg → Word w} {m : Memory w} {u v : ℕ → Fin (R+1)} (h : DemandInput a D pp lp u pub m)
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (place : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (same : ∀ c < a.cells, u c=v c) : DemandInput a D pp lp v pub m := by
  refine ⟨h.ready,h.records,h.count,h.raw,fun i => ?_⟩
  have eq := same _ (BankPlacement.populated_cell_lt place bounds i)
  exact ⟨(h.cells i).1.trans (congrArg Fin.val eq),(h.cells i).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenReady

/-! # Complete signed precondition of the four-program cube suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing BottomReports BorderVNP.Cube FiniteEvaluator

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BundleHeader)

local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- The true header fields, the marked sort from the physical geometry, and the
numerical allocation suffice to execute the complete suffix. Each intermediate
load is discharged on the actual memory image of its preceding instructions. -/
theorem Layout.ready_of_signed {m : ℕ → ℕ} (fields : t.OpenFields team frame offsets control live ports bundles m)
    (controlWords : ∀ i : Fin 37, m (control+i.val)=t.controls i.val)
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec room.markers owner header m t.p.bundlePayload)
    (padding : Padding.HeaderFits w frame m) (padFit : (Padding.Layout.fromFrame frame m).Fits w m)
    (hostFit : (HostScatter.Layout.fromFrame frame m).Fits w m)
    (hostDest : let h := HostScatter.Layout.fromFrame frame m
      ∀ i < h.count, ∀ side, h.Owned m i side → t.cube.cellBank ≤ h.dest m i side) :
    OpenSuffix.Ready (H) frame m w := by
  obtain ⟨hdr,banks,_⟩ := t.open_table_order
  have low : frame+112 ≤ t.cube.cellBank := by have := room.primary; omega
  obtain ⟨load,sections,total,rows⟩ := t.open_inputs_read owner header fields controlWords room.markers bank sort
    low (room.controlEnd.trans hdr) (room.rankEnd.trans hdr) hostDest
  exact ⟨padding,padFit,hostFit,padding.frameEnd,padding.declarationEnd,load,room.bundle_fit,sections,total,
    rfl,rows,room.controls_fit team⟩

/-- The profile bank certificate and signed controls can be read at their
original execution. Their entire lower geometry region and the ten indicated
frame fields suffice at entry to the post-ownership suffix. -/
theorem Layout.ready_of_resident {m profile : ℕ → ℕ}
    (fields : t.OpenFields team frame offsets control live ports bundles profile)
    (controlWords : ∀ i : Fin 37, profile (control+i.val)=t.controls i.val)
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec room.markers owner header profile t.p.bundlePayload)
    (frameWords : ∀ i ∈ [0,1,7,15,65,66,67,72,87,92], m (frame+i)=profile (frame+i))
    (geometry : ∀ a, control ≤ a → a<t.cube.header.header → m a=profile a)
    (payload : control ≤ t.p.bundlePayload)
    (padding : Padding.HeaderFits w frame m) (padFit : (Padding.Layout.fromFrame frame m).Fits w m)
    (hostFit : (HostScatter.Layout.fromFrame frame m).Fits w m)
    (hostDest : let h := HostScatter.Layout.fromFrame frame m
      ∀ i < h.count, ∀ side, h.Owned m i side → t.cube.cellBank ≤ h.dest m i side) :
    OpenSuffix.Ready (H) frame m w := by
  have retained := sort.transfer (m':=m) (fun a lo hi => geometry a (payload.trans lo)
    (by have h := room.rankEnd; omega))
  exact t.ready_of_signed owner header (fields.transfer t frameWords) (fun i =>
    (geometry _ (Nat.le_add_right ..) (by have h := i.isLt; have hc := room.controlEnd; omega)).trans (controlWords i))
    room bank retained padding padFit hostFit hostDest

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSelectorRoster

/-! # The selector-dependent physical owner of each joined signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM BorderVNP.Cube Physical Evaluator.PositiveTeam

variable {dim blocks b h K s w : ℕ} {A : Type*} [Fintype A]
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {banks : CellBanks.Layout}
    {orig scheduled : ℕ → ℕ} {decl : LengthDeclaration dim g.groups}
    (select : Packet dim g.groups blocks → Selector dim K h) (pass : passesLengths b s select decl)
    (label : Fin g.cells → Label (dim+1) g.groups) (recv : A → Fin g.cells) (dataWidth : A → ℕ)
    (layout : CellBanks.ScheduleLayout banks g teams) (res : GroupWeights.ScheduleResult g teams orig scheduled)
    (image : GroupWeights.PhysicalImage g orig blocks b K h decl label recv dataWidth)

include pass layout res image

/-- The installed owner column of the cell bank selects the group named by the
passing selector declaration, then reads that group's true greedy team. -/
theorem selected_cell_owner (c : Fin g.cells) :
    banks.written scheduled banks.cells (banks.dest+2*c.val) =
      (greedyOwner teams.r b s label recv dataWidth select (label c (chosen b s select))).val := by
  have axis := congrArg Prod.fst ((passesLengths_iff b s select decl).mp pass)
  change decl.1=chosen b s select at axis
  have stored := (banks.written_at scheduled (show c.val < banks.cells from layout.cells.symm ▸ c.isLt)).1
  have actual := layout.cell_owner res image c
  have group := res.owners _ (label c decl.1).isLt
  have greedy := greedyOwner_stored res select pass label recv dataWidth image (label c decl.1)
  rw [←axis]
  exact stored.trans (actual.trans (group.symm.trans greedy))

/-- A genuine native task roster reading the installed bank has the actual selected
owner at every global ordinal. This uses only the ownership words in the two-word
bank array before the task builder, so arbitrary bottom report bits are permitted. -/
theorem OwnerTable.from_selected_bank {pub : Arg → Word w} {m : Memory w} (l : TypedTaskBuilder.Layout)
    (src : ℕ → ℕ) (team base : ℕ) (id : l.team=team) (baseEq : l.calls=base) (count : l.cells=g.cells)
    (bankBase : l.banks=banks.dest)
    (kept : ∀ c : Fin g.cells, src (banks.dest+2*c.val)=banks.written scheduled banks.cells (banks.dest+2*c.val))
    (old : OwnerTable pub m ⟨l.team,l.calls,l.cells⟩ (l.owner src)) :
    OwnerTable pub m ⟨team,base,g.cells⟩
      (ownerWord (fun c => greedyOwner teams.r b s label recv dataWidth select (label c (chosen b s select)))) := by
  refine ⟨old.frame.trans (by rw [id,baseEq,count]),?_⟩
  intro i hi
  let c : Fin g.cells := ⟨i,hi⟩
  have word := old.atRow i (show i < l.cells by rw [count]; exact hi)
  change readings m (i*3+l.calls)=src (l.banks+2*i) at word
  change readings m (i*3+base)=_
  rw [←baseEq,word,bankBase,kept c,ownerWord,dite_eq_left hi]
  exact selected_cell_owner select pass label recv dataWidth layout res image c

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedHistory

/-! # Transporting complete native reads onto the scheduled histogram pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
local notation3 (prettyPrint := false) "guesses" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin)
  (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "native" i => node r i (fmt (Fin.val i)) header leaf rect edgeRect fits hm

private theorem read_cast (bound : ℕ → ℕ) (j : ℕ) (a : NamedState.Admissible (src.NamedGood last high V E w cap keep) j)
    (p : Site.Programs a.val.placed.pack.layout) {F G : Format} (same : F = G)
    (y : G.Output (geo j) (V j) w w → Bool) (read : Read header leaf bound j G a p y) :
    Read header leaf bound j F a p (y ∘ cast (congrArg (fun S : Format => S.Output (geo j) (V j) w w) same)) := by
  cases same
  exact read

/-- After transporting the physical output pins to the equal cumulative
format, the same complete read is available on its new numbering. -/
theorem Read.of_reindex (bound : ℕ → ℕ) (j : ℕ) (a : NamedState.Admissible (src.NamedGood last high V E w cap keep) j)
    (p : Site.Programs a.val.placed.pack.layout) {F G : Format} (same : F = G)
    (y : G.Output (geo j) (V j) w w → Bool)
    (read : Read header leaf bound j F a p (y ∘ cast (congrArg (fun S : Format => S.Output (geo j) (V j) w w) same))) :
    Read header leaf bound j G a p y := by cases same; exact read

variable (seeds : ∀ i : Fin b, ProgramSchemas.Seeds src last high i → ℕ) (number : e.Entry → ℕ)
variable (bound : ℕ → ℕ) (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)
variable (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
variable (y : Fin k → (ProgramSchemas.inner src last high k E np w base i.val).Output
    (src.StatePins last high V E w i.val) (V i.val) w w → Bool)
local notation3 (prettyPrint := false) "saved" => r.program.savePrivatePrograms r.saveNames
  (r.privateSiteRows leaf seeds) number i c q old
local notation3 (prettyPrint := false) "g" => (r.program.codec r.fits).word i.val i.isLt c q
local notation3 (prettyPrint := false) "localWord" => NamedReceipt.word (r.program.stage i c) (r.fits i c) q
local notation3 (prettyPrint := false) "assign" => Sum.elim (fun z : Fin k × pins i.val => y z.1 z.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
/-- A genuine local histogram is read on the scheduled pins at exactly its
canonical count word. This transports the full physical read through the
successor-format equality. -/
theorem steps_read_of_node
    (checked : Read header leaf bound (i.val+1) (ProgramSchemas.innerRound src last high k E np w i (fmt i.val))
      (r.program.advance i c q) saved (((native i).eval (assign localWord)) ∘ Sum.inl)) :
    Read header leaf bound (i.val+1) (fmt (i.val+1)) (r.program.advance i c q) saved
      (((steps r base header leaf rect edgeRect fits hm i.val i.isLt).eval (assign g)) ∘ Sum.inl) := by
  let guess := pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i
  let same := ProgramSchemas.inner_next src last high k E np w base i
  let back := cast (congrArg (fun F : Format => F.Output (geo (i.val+1)) (V (i.val+1)) w w) same)
  have hw : g ∘ guess = localWord := word_at_pin (B := fun t => (src.pattern t).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i (r.program.stage i c) (r.fits i c) q
  have eval := scheduled_eval (native i) guess back (fun z : Fin k × pins i.val => y z.1 z.2) g
  rw [hw] at eval
  have eqn : ((steps r base header leaf rect edgeRect fits hm i.val i.isLt).eval (assign g)) ∘ Sum.inl =
      ((native i).eval (assign localWord) ∘ Sum.inl) ∘ back := funext fun z => congrFun eval (.inl z)
  rw [eqn]
  exact read_cast header leaf bound (i.val+1) (r.program.advance i c q) saved same _ checked

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end
