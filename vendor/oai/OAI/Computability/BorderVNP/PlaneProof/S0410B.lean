module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part09
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part10
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part05
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0344
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0403B
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0284
public import OAI.Computability.BorderVNP.PlaneProof.S0398
public import OAI.Computability.BorderVNP.PlaneProof.S0395
public import OAI.Computability.BorderVNP.PlaneProof.S0392

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedNamedResultPresence

/-! # Occupied cable selectors of the actual named successor

A real zero-width cable still appears in the successor directory. Its
public presence bit is independent of every field-width selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {D m b k np last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "child" => fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim child (NamedReceipt.word st (r.fits i c) q)) ∘ Sum.inl

local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))

private theorem original_range {D s a lev : ℕ} {P K : Type} {bits : P → ℕ}
    (p saved : PlacedPack D P bits K (Cube D) lev) (rows : Directory p s a) (names : Directory saved s a)
    (stored : saved = p.dense rows.cables) (hn : HEq names rows.dense) :
    Set.range names.cables = Set.range rows.cables := by
  subst saved
  cases eq_of_heq hn
  exact densePublicRows_range p.pack.layout rows.cables

/-- The real presence output of the physical serializer distinguishes every
occupied arithmetic row, including live cables of width zero. -/
theorem resultOccupied (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) (a : Fin (edgeCapacity e (k*E i.val) seedN)) :
    (geom) (Sum.inl (Fin.cast se.symm a) : path.StatePins last high V E w (i.val+1)) = true ↔ a ∈ Set.range (r.resultCableRows i c q) := by
  let row := Fin.cast se.symm a
  let saved := r.program.advance i c q
  let pin : path.StatePins last high V E w (i.val+1) := Sum.inl row
  have hw : (geom) pin = saved.val.words pin := congrFun (r.geometry_words i c q) pin
  have oldRange := original_range ((st).result e q) saved.val.placed dir saved.val.names
    (r.stored i c q) (r.saved_names i c q)
  change (geom) pin = true ↔ _
  rw [hw,saved.property.reads.present row,oldRange]
  have ids := (r.directorySeed_spec i c q).2
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,Fin.ext ((ids z).symm.trans (congrArg Fin.val hz))⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,Fin.ext (ids z)⟩

/-- The public occupancy selector in the same common frame names the exact
image of the unsorted successor cables. -/
theorem sharedResultOccupied (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) {τ : Type}
    (select : (path.StatePins last high V E w (i.val+1) ⊕ Bool) → τ) (y : τ → Bool) (wires : y ∘ select = (constants _).eval geom)
    (a : Fin (edgeCapacity e (k*E i.val) seedN)) :
    y (select (.inl (Sum.inl (Fin.cast se.symm a) : path.StatePins last high V E w (i.val+1)))) = true ↔ a ∈ Set.range (r.resultCableRows i c q) := by
  let pin : path.StatePins last high V E w (i.val+1) := Sum.inl (Fin.cast se.symm a)
  have val := congrFun wires (Sum.inl pin)
  change y (select (Sum.inl pin)) = true ↔ _
  simp only [Function.comp_apply,constants_eval,Sum.elim_inl] at val
  exact (congrArg (· = true) val).to_iff.trans (r.resultOccupied i c q se a)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnWireRoute

/-! # Retained cable fragments on a real routed terminal assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Shortening Shortening.PublicCapacity Cover PackedHistoryCircuit Inherited Inherited.WorkWords
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open scoped Classical

variable {D q d w C b n : ℕ} {A P K : Type} [Fintype A] {I : Type} [Fintype I] {bits : A → ℕ}
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (L : Pack D A bits K) {dist : ℝ} (r : SiteRoutes L I d dist) {s : Shape} (rows : Rows s L.layout)
    (dummy : Fin s.edges → L.layout.Site) (ports : A ↪ Fin n) (vf : s.sites ≤ 2^w)
    (hosts widths : Fin n → ℕ) {σ : Type} [Fintype σ]
    (route : Frame σ (RouteRows.Pins (allowedMoves I dist) q (d+1) s.sites s.edges w))
    (aux : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (p : Params) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
    {physical : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts (FineView.layout L.layout lane) physical p.g) (name : ℕ → ℕ → ℕ)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=allowedMoves I dist) (q:=q) (d:=d) (E:=s.edges) vf cf hosts widths
local notation3 (prettyPrint := false) "source" => TerminalCells.boundFrame enum number cf route aux
local notation3 (prettyPrint := false) "after" => withSewnFields source
local notation3 (prettyPrint := false) "wire" => sewnFrame F p name FinalTies.routePresent
local notation3 (prettyPrint := false) "cell" => fun v => number (reduceMove d (r.origin v))
local notation3 (prettyPrint := false) "part" => wireInterval L.layout lane h.bundle (fun _ : FreeBlock p.R p.sites => p.g)
  h.groupOwner rows.edge ports (mergedEdges p hp rows.edge) finProdFinEquiv.toEmbedding

/-- A true physical route directory supplies both endpoint scans, the cable
presence flags and the numerical site names needed by every retained-wire fragment. -/
theorem routed_siteRuns (ready : RouteRows.Ready enum L r rows dummy (route.eval x))
    (portAddr : ∀ z, hosts (ports z) = (rows.site (L.layout.attach z)).val)
    (portWidth : ∀ z, widths (ports z) = bits z) (portRoom : ∀ i, widths i < 2^w)
    (portHole : ∀ i ∉ Set.range ports, widths i=0) (amount : L.layout.Site → ℕ)
    (covered : WorkWords.Covers rows.site amount aux x)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (rows.site (h.host (u,i))).val)
    (groupRoom : p.g < 2^w) (oldFit : ∀ v, incoming L.layout v < 2^w)
    (newFit : ∀ v, incoming (finalLayout p h) v < 2^w) (v : L.layout.Site) :
    (Fragment.siteRuns (rows.site v).val (Fragment.list ((wire).eval ((after).eval x)))).Perm
      (((Finset.univ.toList : List (Incident L.layout v)).map (part v)).filter (fun a => decide (0<a.width))) := by
  have checked := TerminalCells.route_represents enum number L r rows dummy ports vf cf hosts widths
    portAddr portWidth portRoom portHole route aux x ready amount covered.live covered.hole
  have post := frame_represents p hp L.layout lane h cell amount rows.site rows.edge ports F source x checked name host groupRoom
  have previous : (after).eval x ∘ Sum.inl = (source).eval x := by
    funext z; simp only [withSewnFields,Frame.subst_eval,constants_eval,Function.comp_apply,Sum.elim_inl]
  have data : Views.EndpointData L.layout F rows.site rows.edge ports ((after).eval x ∘ Sum.inl) := by
    rw [previous]
    exact Views.EndpointData.of_rep L.layout F rows.site rows.edge ports checked
  have used (i : Fin s.edges) : (after).eval x (.inl (FinalTies.routePresent i)) = true ↔ i ∈ Set.range rows.edge := by
    have read := congrFun previous (FinalTies.routePresent i)
    change (after).eval x (.inl (FinalTies.routePresent i)) = (source).eval x (FinalTies.routePresent i) at read
    rw [read]
    exact FinalTies.route_present enum number cf L r rows dummy route aux x ready i
  rw [List.filter_map]
  exact sewn_siteRuns L.layout rows.site rows.edge ports F p name FinalTies.routePresent hp lane h ((after).eval x)
    data (Views.EndpointData.of_rep _ _ _ _ _ post) oldFit newFit used v Finset.univ.toList
    Finset.univ.nodup_toList (fun z => by simp)

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSewnCapacity

/-! # Address cost when final sewing carries the whole preceding extent -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening InheritedBank CellAddresses Finset
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (prior payload amount : N.Site → ℕ)

/-- Sum a site's private charge over an arbitrary region using the exact singleton
decomposition of the physical records. -/
theorem region_amount_le (each : ∀ v, amount v ≤ localRecords N true prior payload (fun u => u=v))
    (test : N.Site → Prop) : testedWidth amount test ≤ localRecords N true prior payload test := by
  let sites := univ.filter test
  have eq : (fun v : N.Site => id v ∈ sites) = test := by
    funext v; apply propext; simp [sites]
  have raw := localRecords_near N true prior payload id sites
  rw [eq] at raw
  simp only [id_eq] at raw
  rw [raw,testedWidth,← sum_filter]
  exact sum_le_sum fun v _ => each v

variable (programs : Site.Programs N)

/-- The complete previous site extents at a cell fit its expanded budget. The private
payload and incident bits are disjoint charges in each singleton count. -/
theorem program_sizes_le (test : N.Site → Prop) :
    testedWidth (fun v => (programs v).program.size) test ≤
      localRecords N true programs.bankFields.prior programs.bankFields.payload test := by
  apply region_amount_le N _ _ _ _ test
  intro v
  have h := payload_incoming_le N programs.bankFields.prior programs.bankFields.payload v (fun u => u=v) rfl
  exact (Nat.add_le_add (Nat.le_add_right _ _) (programs v).size.le).trans h

variable {C : Type} (cell : N.Site → C) (c : C)

/-- The previous extent is staged before the newly sewn incidence area. Canonical
cables and external ports consume at most a second copy of the new region's wire budget. -/
theorem staged_sewn_le (old : N.Site → ℕ) :
    guessedSize N cell c + siteSize N cell c (fun v => old v+incoming N v) + suppliedSize N cell c ≤
      testedWidth old (fun v => cell v=c) + 2*localRecords N true prior payload (fun v => cell v=c) := by
  let test := fun v => cell v=c
  have h := region_amount_le N prior payload (incoming N) (fun v => wireCapacity_le N id v prior payload) test
  have canon := wireCapacity_le N cell c prior payload
  have add : siteSize N cell c (fun v => old v+incoming N v) =
      testedWidth old test + testedWidth (incoming N) test := by
    rw [siteSize_eq]
    unfold testedWidth
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases eq : cell v=c <;> simp [test,eq]
  rw [add]
  change guessedSize N cell c + (testedWidth old test + testedWidth (incoming N) test) + suppliedSize N cell c ≤
    testedWidth old test + 2*localRecords N true prior payload test
  change guessedSize N cell c + suppliedSize N cell c ≤ localRecords N true prior payload test at canon
  omega

/-- A live site's staging extent is contained in its owning cell's complete allocation. -/
theorem size_le_owner (amount : N.Site → ℕ) (v : N.Site) :
    amount v ≤ guessedSize N cell (cell v)+siteSize N cell (cell v) amount+suppliedSize N cell (cell v) := by
  have h : amount v ≤ siteSize N cell (cell v) amount :=
    Finset.single_le_sum (f := fun z : {u : N.Site // cell u = cell v} => amount z.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨v,rfl⟩)
  omega

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedNativeRows

/-! # True native subtotal columns of each fully assigned enriched history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance nativeRowBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))


open BorderVNP.Cube.Physical ParseTable
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

variable {U : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (scalar : Gadget ≃ Fin U) (i : Pin)
    (v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)

/-- Subtotals emitted by the current owner of each packed site and packet
vertex, with the grammar and dense scalar IDs used by the actual reader. -/
noncomputable def nativeRow :=
  Assigned.nativeRow (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v

/-- Original batch-indexed term, with its scalar columns numbered by the
same dense table directory the packet lookup uses. -/
noncomputable abbrev nativeTally :=
  (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).numberScalars scalar

/-- Exact identity on the original use bits and true lookup multiplicities. -/
theorem nativePathTally_eq :
    Assigned.nativePathTally (network p fit position free count M bottom installed) packet
      (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
      (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v =
    nativeTally p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v :=
  Assigned.nativeTally_eq (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v

/-- Summing all current physical owners recovers the numbered columns of
the true fully assigned term (11.2). -/
theorem sum_nativeRow (j : Fin (Branch.pairedTableParameters (k+1) s + U)) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t j) =
    ∑ t, DiagonalTallyRAM.tallyRow
      (nativeTally p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v) t j :=
  Assigned.nativeRow_sum (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v j

/-- The present physical owners' contributions to an original grammar
parameter sum to that parameter's true formal exponent. -/
theorem sum_native_parameter (j : Fin (Branch.pairedTableParameters (k+1) s)) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t
      (Fin.castAdd U j)) =
    (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).exponents j :=
  (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v
    (Fin.castAdd U j)).trans (DiagonalTallyRAM.tallyRow_parameter _ j)

/-- The scalar's total count includes every genuine use in a cell or a cube
packet, in the dense native position of the original scalar. -/
theorem sum_native_scalar (g : Gadget) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t
      (Fin.natAdd (Branch.pairedTableParameters (k+1) s) (scalar g))) =
    ∑ t, (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).counts t g := by
  refine (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v _).trans
    ((DiagonalTallyRAM.tallyRow_gadget _ (scalar g)).trans ?_)
  simp only [nativeTally,Tally.numberScalars,Equiv.symm_apply_apply]

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankFullHistory

/-! # The full stored compiler load on actual enriched terminal sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Packing
open scoped Classical

private theorem tested_le {A : Type*} [Fintype A] {f g : A → ℕ} (h : ∀ v, f v ≤ g v) (test : A → Prop) :
    testedWidth f test ≤ testedWidth g test := by
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : test v
  · simpa only [hv,ite_true] using h v
  · simp [hv]

/-- The expanded local compiler load bounds either mode on the identical stored fields. -/
theorem localRecords_le_true {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (ex : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords N ex prior payload test ≤ localRecords N true prior payload test := by
  have c (n : ℕ) : recordCost ex n ≤ recordCost true n := by cases ex <;> simp [recordCost]
  unfold localRecords
  apply Nat.add_le_add _ (tested_le (fun v => c (bits v)) _)
  apply Nat.add_le_add _ (tested_le (fun v => c (N.width v)) _)
  exact Nat.add_le_add (tested_le (fun v => Nat.add_le_add_left (c (payload v)) (prior v)) _)
    (tested_le (fun v => c (N.width v)) _)

end Shortening

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0319 (cap_reindex)
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- The genuine terminal programs charge every one-copy factor table and resolved sweep
to the larger bottom budget, through subdivision, both cable sorts and the final route. -/
theorem privatePrograms_fullCap (ex : Bool) (B : ℕ) (hchild : ∀ j, SiteCap (c j).val.route (old j).fullFields ex B)
    (q : E.F.Hist (E.run c).flat) :
    SiteCap (E.term c q).val.route (E.privatePrograms rows c old number q).fullFields ex (S.publicProgramFactor*B) := by
  let run := E.run c
  let leaf := E.installedPrivatePrograms rows c old
  let data := fun i => (leaf i).fullFields
  let init := 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B
  have hfan : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0 < 1) _).trans_le (hchild ⟨0,hfan⟩ 1)
  have start := E.installedPrivatePrograms_full_within rows c old ex B hchild
  have raw := E.F.flatPrivatePrograms_fullRecords E.saveNames rows number (fun i => (S.source.pattern i).record)
    E.records ex init (by dsimp [init]; positivity) run.flat data leaf (fun _ _ => ⟨le_rfl,le_rfl⟩) start q (run.output.out q)
  let pr := E.privatePrograms rows c old number q
  let fields : RecordData (E.term c q).val.pack.layout := pr.fullFields
  let tested (f : Fintype (Port (fan S) P (t+1))) := @SiteCap D K _ _ f _ _ _ _ (E.term c q).val.pack
    (E.term c q).val.route fields ex (S.publicProgramFactor*B)
  apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := fan S) (b := t+1))
    (instFintypeProd (Fin (fan S)) (Port (fan S) P t)))).mpr
  apply (cap_reindex (run.output.out q).routes.flatten (levels S deep ht).2.1 _ ex _).mpr
  intro tile
  exact (raw tile).trans_eq (by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; dsimp only [init]; ring)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

private theorem stepCap (ex : Bool) : M.StepCapacity rows number Site.staticNodes S.publicProgramFactor ex :=
  fun n hn c old B cap => (M n hn).privatePrograms_fullCap (rows n hn) number c old ex B cap

/-- Each attained history fits the full stored bottom budget with the fixed complete
epoch multiplier, including every retained one-copy factor table. -/
theorem historyPrivatePrograms_fullCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.fullFields ex B)
    (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index) :
    SiteCap ((packHistory bottom M.epoch n).term q).val.route
      (M.historyPrivatePrograms rows number bottom base n hn q).fullFields ex (S.publicProgramFactor^n*B) :=
  M.historyPrivatePrograms_weightedCap rows number Site.staticNodes S.publicProgramFactor ex bottom base
    (M.stepCap rows number ex) B hbase n hn q

/-- Full stored and expanded data remain on the same physical site after flattening. -/
theorem terminalPrivatePrograms_fullCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.fullFields ex B)
    (q : (packHistory bottom M.epoch T).Index) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let pr := M.terminalPrivatePrograms rows number bottom base q
    SiteCap state.route.flatten pr.fullFields ex (S.publicProgramFactor^T*B) :=
  M.terminalPrivatePrograms_weightedCap rows number Site.staticNodes S.publicProgramFactor ex bottom base
    (M.stepCap rows number ex) B hbase q

/-- The actual static and expanded compiler loads at any final coded tile, including
vacant tiles. The single starting budget is for the complete expanded bottom data. -/
theorem terminalPrivatePrograms_fullLoad (B : ℕ) (hbase : SiteCap bottom.val.route base.fullFields true B)
    (q : (packHistory bottom M.epoch T).Index) (code : (Cube D → Deck (depth S start T+1)) ↪ ℕ) (c : ℕ) (ex : Bool) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let N := (flattenPack T state.pack).layout
    let pr := M.terminalPrivatePrograms rows number bottom base q
    let tile := fun v => reduceMove (depth S start T) (state.route.origin v)
    1+localRecords N ex (fun v => (pr v).program.staticNodes) (fun v => (pr v).program.expandedLoad)
      (fun v => code (tile v) = c) ≤ S.publicProgramFactor^T*B := by
  intro state N pr tile
  have bound := M.terminalPrivatePrograms_fullCap rows number bottom base true B hbase q
  have hx := localRecords_le_true N ex pr.fullFields.prior pr.fullFields.payload (fun v => code (tile v) = c)
  apply (Nat.add_le_add_left hx 1).trans
  by_cases h : ∃ t, code t = c
  · obtain ⟨t,rfl⟩ := h
    simp only [Function.Embedding.apply_eq_iff_eq]
    exact bound t
  · have empty (v : N.Site) : code (tile v) ≠ c := fun eq => h ⟨_,eq⟩
    simp only [localRecords,testedWidth,empty,ite_false,Finset.sum_const_zero,Nat.add_zero]
    exact (Nat.le_add_right 1 _).trans (bound 1)

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end
