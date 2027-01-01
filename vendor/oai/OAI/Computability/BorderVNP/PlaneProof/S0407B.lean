module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part08
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part09
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part10
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part11
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0384
public import OAI.Computability.BorderVNP.PlaneProof.S0392
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0398

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSubdivisionImage

/-! # Full private row history through physical subdivision

Original sites retain all earlier immutable records and append the chosen endpoint
copies. An inserted relay receives its one equality row. The shared Boolean tape
translates only the earlier owner keys and concatenates both source rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0282 (limits)

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 "st" => (table oldF newF work extent).eval x
local notation3 "F" => tableFields oldF newF present
variable (prior : Site.Programs N)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).program.work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).program.size)

open FrozenTape
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (previous : Frame σ (FrozenTape.Pins R B d))

/-- Actual successor codebook on the reserved prefix of original site rows. -/
noncomputable def retainedCodes : Fin s.sites ↪ Fin (2^d') := (Fin.castAddEmb (extra*s.edges)).trans newF.sites

/-- Translate old frozen owner keys to the true retained addresses and append new sparse words. -/
noncomputable def completeTape :=
  appendFrame ((FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous)
    (tapeFrame oldF newF work extent present)

omit [Fintype P] in
/-- The previous complete image, transported to the successor codes, occupies exactly
the old sites. No inserted relay receives an inherited record from this transport. -/
theorem carrySection (prior : N.Site → Site)
    (before : S.Image (previous.eval x) ((old.site.trans oldF.sites).trans Fin.valEmbedding) prior) :
    S.Section (((FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous).eval x)
      (((rows).site.trans newF.sites).trans Fin.valEmbedding)
      (Sum.elim (fun v => (prior v).rows) (fun _ => [])) := by
  let f := FrozenTape.rekey (R:=R) (B:=B) oldF.sites (retainedCodes newF)
  have original : S.Block (previous.eval x) (fun v => (oldF.sites (old.site v)).val)
      (fun v => (prior v).rows.map marked) := before.toSection _
  have translated := original.rekey S oldF.sites (retainedCodes newF)
  have codeEq (v : N.Site) : (retainedCodes newF (old.site v)).val = (newF.sites ((rows).site (.inl v))).val := rfl
  have ev : (f.subst previous).eval x = f.eval (previous.eval x) := funext fun i => Frame.subst_eval _ _ _ _
  change S.Section ((f.subst previous).eval x) _ _
  rw [ev]
  constructor
  · intro r hr en
    obtain ⟨v,kv⟩ := translated.owners r hr en
    exact ⟨.inl v,kv.trans (codeEq v)⟩
  · rintro (v | j)
    · exact translated.atSite v
    · apply translated.fresh S
      intro v eqn
      have h := ((rows).site.injective (newF.sites.injective (Fin.ext ((codeEq v).symm.trans eqn))))
      cases h

include oldData newData oldFit newFit live shape hw he in
/-- One fixed tape circuit exports the entire chronological, canonically marked
private row list for every site of the true subdivided network. -/
theorem completeTape_image
    (before : S.Image (previous.eval x) ((old.site.trans oldF.sites).trans Fin.valEmbedding)
      (fun v => (prior v).program))
    (room : ∀ v, (prior v).program.size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (S.append (tapeSchema s.edges np extra w)).Image
      ((completeTape oldF newF work extent present previous).eval x)
      (((rows).site.trans newF.sites).trans Fin.valEmbedding)
      (fun v => (subdividePrivatePrograms N route old.edge (rows).edge portID prior v).program) := by
  let previousRows := Sum.elim (fun v => (prior v).program.rows) (fun _ : (e : N.Edge) × Fin (route.interior e) => [])
  let id := (((rows).site.trans newF.sites).trans Fin.valEmbedding)
  let stages := fun v => (prior v).program
  let fresh := addedRecords old route fit portID stages
  let rekeyed := (FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous
  have oldSection : S.Section (rekeyed.eval x) id previousRows :=
    carrySection old route fit oldF newF S previous stages before
  have newSection : (tapeSchema s.edges np extra w).Section ((tapeFrame oldF newF work extent present).eval x) id fresh :=
    tapeBlock old route fit portID oldF newF work extent present stages oldData newData oldFit newFit live shape hw he
      (fun v => (prior v).size) room one
  have h := appendFrame_section S (tapeSchema s.edges np extra w) rekeyed (tapeFrame oldF newF work extent present)
    x id previousRows fresh oldSection newSection
  apply h.image _ _
  rintro (v | j)
  · exact (Site.retain_rows (stages v) _ _).symm
  · rfl

/-- The complete tape charges the previous block, the one sparse owner-key translation,
and the subdivision's own nine-field frame, without expanding private factor entries. -/
theorem completeTape_size :
    (completeTape oldF newF work extent present previous).size =
      previous.size + (FrozenTape.rekey (R:=R) (B:=B) oldF.sites (retainedCodes newF)).size +
        (frozen oldF newF work extent present).size := by
  simp [completeTape,appendFrame_size,Frame.subst_size,tapeFrame_size]

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNamedResultFields

/-! # The unsorted physical endpoint table in the shared selected-node frame

The actual geometric node emits the sparse source and destination words.
The exterior words are the static grouped header, and each inactive
width is zero. These fields supply the native saved bank emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open CellAddressCircuit Shortening.PublicEndpoints PackedHistoryCircuit.TerminalCells

/-- Static fields in the common source frame, using the geometric output
selectors, literal bit selectors, and fixed successor rectangle sizes. -/
def Ports.sharedResultFields {np v e v' e' w : ℕ} {B σ τ : Type*}
    (header : Ports np) (fit : v ≤ 2^w) (pin : Inputs B v e w w → σ)
    (sv : v = v') (se : e = e') (select : σ ⊕ Bool → τ) :
    Fields v' e' np 1 w 0 w τ :=
  ((endpointFields fit pin header.host header.width).castRect sv se).mapPins select

/-- Each successor site key is its actual row ordinal in the frozen
rectangle, also after pin selection and capacity transport. -/
theorem Ports.sharedResultSite {np v e v' e' w : ℕ} {B σ τ : Type*}
    (header : Ports np) (fit : v ≤ 2^w) (pin : Inputs B v e w w → σ)
    (sv : v = v') (se : e = e') (select : σ ⊕ Bool → τ) (i : Fin v') :
    ((header.sharedResultFields fit pin sv se select).sites i).val = i.val :=
  (endpointFields fit pin header.host header.width).castRect_site sv se i

end Packing.Inherited.WorkWords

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
variable (header : WorkWords.Ports np) (port : Port k P i.val ↪ Fin np)
    (oldReads : ∀ j, header.Reads (c j).val.placed.pack.layout (c j).val.names.sites port)
    (small : (WorkWords.PortTable.mk _ port header).Widths (Shortening.Adaptive.width bits k i.val) w)
local notation3 (prettyPrint := false) "next" => header.parallel k (V i.val)
local notation3 (prettyPrint := false) "portRows" => Parallel.portRows k port
local notation3 (prettyPrint := false) "child" => fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim child (NamedReceipt.word st (r.fits i c) q)) ∘ Sum.inl

include oldReads small in
/-- The literal output of the selected geometry node supplies all seven
endpoint columns on its original combining result. -/
theorem rawResultPortEndpoints (fit : V (i.val+1) ≤ 2^w) :
    let pin := fun z : Inputs (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
      (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
      (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : path.StatePins last high V E w (i.val+1))
    Views.EndpointData ((st).result e q).pack.layout
      (TerminalCells.endpointFields fit pin (next).host (next).width) (dir).sites (dir).cables portRows
      ((constants _).eval geom) := by
  intro pin
  let result := (st).result e q
  let saved := result.dense (dir).cables
  let n := (dir).dense
  have hw := small.parallel k (V i.val)
  have portRead : (next).Reads saved.pack.layout n.sites portRows := by
    refine ⟨?_,hw.live,hw.holes⟩
    rintro ⟨j,z⟩
    have pair := finProdFinEquiv.symm_apply_apply (j,port z)
    have prior := NamedRun.retained_sites path last high V E w cap keep hk r i c q ⟨j,(c j).val.placed.pack.layout.attach z⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (j,port z))).1.val * V i.val +
      header.host (finProdFinEquiv.symm (finProdFinEquiv (j,port z))).2 =
      ((dir).sites (.inl ⟨j,(c j).val.placed.pack.layout.attach z⟩)).val
    rw [pair,(oldReads j).attach,prior]
    change j.val * V i.val + _ = _ + V i.val * j.val
    ac_rfl
  let fields := TerminalCells.endpointFields fit pin (next).host (next).width
  have endpoints := TerminalCells.named_endpoints fit pin (next).host (next).width saved.pack.layout n.sites n.cables
    (dir).dummy portRows geom (r.geometry_endpoints i c q) portRead.attach portRead.size hw.fit portRead.hole
  exact Views.EndpointData.of_named_save result saved dir n fields portRows rfl HEq.rfl endpoints

local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))
local notation3 (prettyPrint := false) "site" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding

include oldReads small in
/-- The selected successor fields in the combined source represent every
original output endpoint at its actual static arithmetic name. -/
theorem sharedResultEndpoints (fit : V (i.val+1) ≤ 2^w)
    (sv : V (i.val+1) = siteCapacity e (k*V i.val) seedN)
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) {τ : Type}
    (select : (path.StatePins last high V E w (i.val+1) ⊕ Bool) → τ) (y : τ → Bool) (wires : y ∘ select = (constants _).eval geom) :
    let pin := fun z : Inputs (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
      (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
      (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : path.StatePins last high V E w (i.val+1))
    Views.EndpointData ((st).result e q).pack.layout ((next).sharedResultFields (w := w) (v := V (i.val+1)) (e := E (i.val+1)) fit pin sv se select)
      site (r.resultCableRows i c q) portRows y := by
  intro pin
  have nativeEnds := r.rawResultPortEndpoints i c q header port oldReads small fit
  let F := TerminalCells.endpointFields fit pin (next).host (next).width
  have sized := r.resultFieldRows i c q F portRows sv se nativeEnds
  exact Views.EndpointData.mapPins (F.castRect sv se) portRows select y wires sized

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkTransport

/-! # Transporting the computed widths with a densely saved named state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Cover PackedHistoryCircuit.Normalized VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {V w : ℕ} {σ : Type*} [Fintype σ] {N : Type*}

/-- A second circuit reads the same named word when each corresponding bit
agrees on the actual assignment. Both live and unused row facts transfer. -/
theorem Covers.of_bits {τ : Type*} [Fintype τ] {name : N ↪ Fin V} {width : N → ℕ}
    {f : Frame σ (Fin V × Fin w)} {g : Frame τ (Fin V × Fin w)} {x : σ → Bool} {y : τ → Bool}
    (hf : Covers name width f x) (hg : ∀ i j, g.eval y (i,j) = f.eval x (i,j)) : Covers name width g y := by
  constructor
  · intro v; simpa only [hg] using hf.live v
  · intro i hi; simpa only [hg] using hf.hole i hi

/-- Equality of numerical widths survives a change of names between equal
site capacities. The returned field uses the actual integer row. -/
theorem Covers.resize {U : ℕ} (eq : U=V) (id : N ↪ Fin U) {amt : N → ℕ}
    {f : Frame σ (Fin V × Fin w)} {x : σ → Bool} (hf : Covers (id.trans (finCongr eq).toEmbedding) amt f x) :
    Covers id amt (f.select fun z => (Fin.cast eq z.1,z.2)) x := by
  subst V
  exact hf.of_bits (fun _ _ => by simp only [Frame.select_eval,Fin.cast_refl,id_eq])

variable {D lev E : ℕ} {K P : Type} {bits : P → ℕ} {p saved : PlacedPack D P bits K (Cube D) lev}
variable {fin fin' : Fintype P} (dir : Directory p V E) (names : Directory saved V E)
variable (eq : saved = p.dense dir.cables) (named : HEq names dir.dense)
variable (installed : @Site.Programs D P fin bits p.pack.layout) (f : Frame σ (Fin V × Fin w)) (x : σ → Bool)

include named in
/-- Keep the complete numerical width word, including zero holes, while
transporting the installed program through the actual second dense save. -/
theorem Covers.stored (measure : Site → ℕ)
    (h : Covers dir.sites (fun v => measure (installed v).program) f x) :
    Covers names.sites (fun v => measure ((carryPrivatePrograms p saved dir.cables eq (fin' := fin') installed v).program))
      f x := by
  subst saved
  cases eq_of_heq named
  exact h

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenCarryCost

/-! # Cost of moving complete immutable tapes through the true history

The batched translation looks up one public owner per reserved prior row.
The slots include every old endpoint, subdivision relay, seed program and
terminal hook in the copy tree. Source widths and payload values never affect
the number of owner translations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork
open CellPacketGeometry.LiveWords
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0030 (epoch_le_logWidth)
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Fresh frozen endpoint/relay rows allocated at an epoch's input. -/
noncomputable def subdividedSlots (start t : ℕ) :=
  let s := epochRows e S.fanIn S.rounds (interiors S) (seedCount S start) (bottom (D := D) start) t
  Fintype.card (Subdivision.Gates.Row s.edges (portSlots S start t 0) (interiors S))

/-- The fixed combining block includes all retained interval candidates,
paid seed templates and terminal hooks before the geometry guard is applied. -/
noncomputable def freshSlots (start t j : ℕ) :=
  let old := (before S start t j).parallel S.fanIn
  Fintype.card (RoundRows e (0,false) (Fin (seedCount S start t j)) old.edges (portSlots S start t (j+1)))

/-- Actual number of reserved earlier record rows in one child of a public combining node. -/
noncomputable def priorSlots (start base t j : ℕ) :=
  let subdiv := subdividedSlots S start
  let fresh := freshSlots S start
  let outer := epochSlots S.fanIn S.rounds subdiv fresh base t
  combineSlots S.fanIn (fresh t) (outer+subdiv t) j

/-- The real cumulative public slots, including all padded candidates, occupy
at most a linear number of physical rows per preceding stage. -/
theorem priorSlots_le (start base C : ℕ) (hb : base ≤ C*physicalRows (bottom (D := D) start))
    (hsub : 2≤C) (hf : roundSlots e (0,false) ≤ C) (t j : ℕ) :
    priorSlots S start base t j ≤ ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  have sub (t : ℕ) := (actual_subdivisionSlots S start t).trans (Nat.mul_le_mul_right _ hsub)
  have fresh (t j : ℕ) :=
    ((actual_roundSlots S start t j 0 (Fin (seedCount S start t j)) (Fintype.card_fin _)).1).trans
      (Nat.mul_le_mul_right _ hf)
  exact (historySlots_le S start base C (subdividedSlots S start) (freshSlots S start) hb sub fresh).2 t j

/-- The Batcher owner-key pass costs a cubic logarithmic factor per physical
input or lookup request, for arbitrary payload bits kept in the same frame. -/
theorem lookupCost_cubic (slots queries d d' W : ℕ) (hb : Nat.clog 2 (slots+queries) ≤ W)
    (hd : d ≤ W) (hd' : d' ≤ W) :
    lookupCost slots queries d d' ≤ 1000*(slots+queries+1)*(W+1)^3 := by
  change histogramBudget slots queries d d' ≤ _
  apply (histogram_cubic hb hd hd').trans
  exact (Nat.mul_le_mul_right _ (pow_clog_le (slots+queries))).trans_eq (by ring)

private theorem logRows (slots L C : ℕ) (hL : 1≤L) (fit : slots ≤ C*L*2^(60*L)) :
    Nat.clog 2 slots ≤ (Nat.clog 2 C+61)*L := by
  apply Nat.clog_le_of_le_pow
  have hC : C ≤ 2^(Nat.clog 2 C*L) := (Nat.le_pow_clog (by decide) C).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hL))
  have hL' : L ≤ 2^L := (Nat.lt_two_pow_self (n := L)).le
  exact fit.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hC hL')).trans_eq (by
    rw [←pow_add,←pow_add]; congr 1; ring))

/-- The public numerical lookup cost at every attained height, including all prior row slots. -/
theorem eventually_carry_cost {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        ∀ requests ≤ priorSlots S start base t j,
          1+S.fanIn*lookupCost shape.sites requests w w ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  let C := max C₀ (max 2 (roundSlots e (0,false)))
  let Z := (2*S.rounds+3)*C
  let F := 2*(Z+1)
  let Y := Nat.clog 2 F+62
  let A := 1+1000*(Z+2)*(Y+1)^3*S.fanIn
  refine ⟨A,?_⟩
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have τ1 : (s.τ:ℝ) ≤ 1 := by linarith [s.tau_small,s.alpha_small]
  filter_upwards [eventually_ranges S s (fun _ => 0) (fun _ => 0),eventually_ge_atTop 1] with n rang hn
  intro r hr start V w base hb t ht j shape requestCount count
  let L := logWidth r n
  let N := physicalRows shape
  let joined := shape.parallel S.fanIn
  have hL : 1 ≤ L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have et : epochs s.τ n ≤ L := by exact_mod_cast epoch_le_logWidth τ τ1 hn hr
  have stage : t*(S.rounds+1)+j.val+2 ≤ (2*S.rounds+3)*L := by
    have hi := Nat.mul_le_mul_right (S.rounds+1) (ht.le.trans et)
    have hj := j.isLt.le.trans (Nat.le_mul_of_pos_right S.rounds hL)
    nlinarith only [hi,hj,hL]
  have hc := priorSlots_le S start base C (hb.trans (Nat.mul_le_mul_right _ (le_max_left ..)))
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)) t j
  have query : requestCount ≤ Z*L*N := count.trans (hc.trans (by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ stage)).trans_eq (by dsimp only [Z]; ring)))
  have small : shape.sites ≤ N := Nat.le_add_right _ _
  have small' : N ≤ 2*2^(60*L) := by
    have q := (rang r hr).2 t ht j
    have hs := (Nat.le_mul_of_pos_left shape.sites S.positiveFanIn).trans q.words.2.2.2.1
    have he := (Nat.le_mul_of_pos_left shape.edges S.positiveFanIn).trans q.words.2.2.2.2.1
    change shape.sites ≤ 2^(60*L) at hs
    change shape.edges ≤ 2^(60*L) at he
    change shape.sites+shape.edges ≤ _
    omega
  have requests : shape.sites+requestCount ≤ (Z+1)*L*N := by
    have nL := Nat.le_mul_of_pos_left N hL
    nlinarith only [small,query,nL]
  have index : Nat.clog 2 (shape.sites+requestCount) ≤ Y*L := by
    apply (logRows _ L F hL (requests.trans ((Nat.mul_le_mul_left _ small').trans_eq (by dsimp only [F]; ring)))).trans
    exact Nat.mul_le_mul_right L (by dsimp only [Y]; omega)
  have code : w ≤ Y*L := by
    change 60*L ≤ _
    exact Nat.mul_le_mul_right L (by dsimp only [Y]; omega)
  have lookup := lookupCost_cubic shape.sites (requestCount) w w (Y*L) index code code
  have joint : N ≤ joined.volume V := by
    have hr : N ≤ physicalRows joined := (Nat.le_mul_of_pos_left N S.positiveFanIn).trans_eq (parallel_physicalRows shape S.fanIn).symm
    exact hr.trans (by unfold physicalRows Shape.volume; omega)
  have one : 1 ≤ joined.volume V := by unfold Shape.volume; omega
  have req : shape.sites+requestCount+1 ≤ (Z+2)*L*joined.volume V := by
    have r₁ := requests.trans (Nat.mul_le_mul_left _ joint)
    have c := Nat.mul_pos hL one
    nlinarith only [r₁,c]
  have cap : Y*L+1 ≤ (Y+1)*L := by nlinarith only [hL]
  have unit : 1 ≤ joined.volume V*L^4 := Nat.mul_pos one (Nat.one_le_pow _ _ hL)
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left S.fanIn lookup) 1).trans
  change _ ≤ A*joined.volume V*L^4
  calc
    _ ≤ joined.volume V*L^4 + S.fanIn*(1000*((Z+2)*L*joined.volume V)*((Y+1)*L)^3) :=
      Nat.add_le_add unit (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ req) (Nat.pow_le_pow_left cap _)))
    _ = _ := by dsimp only [A]; ring

/-- An actual owner-translation circuit for the complete prior tape. -/
theorem eventually_carry_work {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        ∀ (R B : Type*) [Fintype R] [Fintype B],
          Fintype.card R ≤ priorSlots S start base t j →
          ∀ (old : Fin shape.sites ↪ Fin (2^w)) (next : Fin (S.fanIn*shape.sites) ↪ Fin (2^w)),
            ∃ f : Frame (Fin S.fanIn × Pins R B w) (Fin S.fanIn × Pins R B w),
              Carries old next f ∧ f.size ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  obtain ⟨C,cost⟩ := eventually_carry_cost S s C₀
  refine ⟨C,?_⟩
  filter_upwards [cost] with n hcost
  intro r hr start V w base hb t ht j shape R B instR instB count old next
  obtain ⟨f,hf,correct⟩ := exists_carry (Row := R) (Payload := B) old next
  exact ⟨f,correct,hf.trans (hcost r hr base hb t ht j (Fintype.card R) count)⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end
