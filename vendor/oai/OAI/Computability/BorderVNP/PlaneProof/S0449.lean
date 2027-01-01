module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0438B
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part10
public import OAI.Computability.BorderVNP.PlaneProof.S0417B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenPrepImage

/-! # Complete record images in the attained child subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0438B (oldRead newRead)

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
    (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)
    (pre : Frame (Fin k × WithWidths Old s.sites w)
      (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))
    (x : Fin k × T.Output Old s.sites w w → Bool) (i : Fin k)

local notation3 "raw" => fun z : Fin k × WithWidths Old s.sites w => x (z.1,.inl z.2)
local notation3 "y" => pre.eval raw
local notation3 "joined" => (joint T pre).eval x

private theorem joint_eval : joined = (constants _).eval (Sum.elim x y) := by
  have sel : (Frame.initial (fun z : Fin k × WithWidths Old s.sites w => (z.1,Sum.inl z.2))).eval x = raw :=
    funext (Frame.initial_eval _ _)
  funext z
  cases z with
  | inr b => simp [joint,constants_eval]
  | inl a =>
    cases a with
    | inl u => simp [joint,constants_eval]
    | inr v => simp [joint,constants_eval,sel]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (route : N.WireRoutes)
    (rows : Rows s N) (bound : ∀ e, route.interior e ≤ extra)
    (portID : P ↪ Fin np) (oldDummy : Fin s.edges → N.Site) (newDummy : Fin (s.subdivide extra).edges → (N.subdivide route).Site)
    (programs : Site.Programs N)
local notation3 "G" => N.subdivide route
local notation3 "next" => rows.subdivide route extra bound
local notation3 "F0" => oldFields (B := B) T prior ports fit i
local notation3 "F1" => newFields (B := B) (Old := Old) T ports fit i
local notation3 "wordPin" => siteWord (B := B) (Old := Old) (extra := extra) T i
local notation3 "hopPin" => hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i
local notation3 "priorTape" => earlier (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i

/-- The full shared pre-frame on a genuine subdivision. The inputs here are the old and
returned public endpoint directories, both physical width words, and the previously frozen
tape. The original programs and all relay equalities have their actual new sparse owner IDs. -/
theorem batch_image
    (oldReady : Represents N rows.site rows.edge oldDummy (fun z => x (i,.inl (.inl (prior z)))))
    (newReady : Represents G (next).site (next).edge newDummy (fun z => y (i,.inl (.inr (.inr z)))))
    (live : ∀ j, y (i,.inl (.inl j)) = true ↔ j ∈ Set.range (next).edge)
    (portsOK : ports.Reads N rows.site portID) (widthFit : ∀ j, ports.width j < 2^w)
    (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
    (words : ∀ v b, value (fun j => x (i,.inl (.inr (rows.site v,b,j)))) =
      if b then (programs v).program.size else (programs v).program.work)
    (before : T.schema.Image (fun z => x (i,.inr z)) (rows.site.trans Fin.valEmbedding) (fun v => (programs v).program))
    (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming G v < 2^w)
    (room : ∀ v, (programs v).program.size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (T.append (Format.subdivision s.edges np extra w)).schema.Image
      (fun j => (batch T prior ports fit pre).eval x (i,.inr j)) ((next).site.trans Fin.valEmbedding)
      (fun v => (subdividePrivatePrograms N route rows.edge (next).edge portID programs v).program) := by
  let full := Sum.elim x y
  have join := joint_eval T pre x
  have oldData : Views.EndpointData N F0 rows.site rows.edge portID joined := by
    rw [join]
    exact TerminalCells.named_endpoints ((Nat.le_add_right s.sites _).trans fit)
      (oldRead (extra := extra) (B := B) T prior i) ports.host ports.width N rows.site rows.edge oldDummy portID
      full oldReady portsOK.attach portsOK.size widthFit portsOK.hole
  have newData : Views.EndpointData G F1 (next).site (next).edge portID joined := by
    rw [join]
    exact TerminalCells.named_endpoints fit (newRead (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i)
      ports.host ports.width G (next).site (next).edge newDummy portID full newReady
      (fun p => (portsOK.attach p).trans ((rows.subdivide_old route extra bound _).symm)) portsOK.size widthFit portsOK.hole
  have hp (j) : joined (hopPin j) = true ↔ j ∈ Set.range (next).edge := by
    simpa only [join,hopPresent,constants_eval,Sum.elim_inl,Sum.elim_inr] using live j
  have oldBits (b : Bool) (v : N.Site) : value (joined ∘ wordPin b (rows.site v)) =
      if b then (programs v).program.size else (programs v).program.work := by
    simpa only [join,siteWord,constants_eval,Sum.elim_inl,Function.comp_def] using words v b
  have prev : (priorTape).eval joined = fun j => x (i,.inr j) := by
    funext j
    simp only [join,earlier,Frame.initial_eval,constants_eval,Sum.elim_inl]
  have priorImage : T.schema.Image ((priorTape).eval joined)
      ((rows.site.trans (F0).sites).trans Fin.valEmbedding) (fun v => (programs v).program) := by
    rw [prev]; exact before
  have h := Gates.completeTape_image rows route bound portID F0 F1 (wordPin false) (wordPin true) hopPin programs
    oldData newData oldFit newFit hp shape (fun v => oldBits false v) (fun v => oldBits true v)
    T.schema priorTape priorImage room one
  have output : (fun j => (batch T prior ports fit pre).eval x (i,.inr j)) =
      (leaf (B := B) T prior ports fit i).eval joined := funext (batch_tape T prior ports fit pre x i)
  rw [output]; exact h

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkNamed

/-! # The true width and port image of the fixed named node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 (prettyPrint := false) "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 (prettyPrint := false) "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1)=siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

variable (seeds : ∀ i : Fin b, (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1))) → ℕ) (number : e.Entry → ℕ) (bound : ℕ → ℕ)
variable (base : (PortTable.mk np leaf header).Widths bits w) (positive : ∀ i : Fin b, 0 < bound i.val)
variable (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
variable (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)
variable (old : ∀ j, Site.Programs (c j).val.placed.pack.layout) (y : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → Bool)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "g" => (r.program.codec r.fits).word i.val i.isLt c q
local notation3 (prettyPrint := false) "native" => NamedReceipt.word st (r.fits i c) q
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf i.val
local notation3 (prettyPrint := false) "ids" => Parallel.portRows k port
local notation3 (prettyPrint := false) "tape" => (st).privatePrograms e q old (dir).sites (dir).cables ids (seeds i) number
local notation3 (prettyPrint := false) "result" => r.program.advance i c q
local notation3 (prettyPrint := false) "assign" => Sum.elim (fun z : Fin k × Words i.val => y z.1 z.2)
local notation3 (prettyPrint := false) "out" => ((r.widthSteps header rect fits i.val i.isLt).eval (assign g)) ∘ Sum.inl

include base positive growth word in
/-- The raw work node on the true histogram word computes both fields at the
actual second dense save, for the very same private programs as the named geometry. -/
theorem widthNode_read (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (y j)) :
    WidthRead header leaf bound (i.val+1) result
      (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number i c q old)
      ((r.widthNode header rect fits i).eval (assign native) ∘ Sum.inl) := by
  have oldGeo : (fun z : Fin k × src.StatePins last high V E w i.val => y z.1 (.inl z.2)) =
      fun z => (c z.1).val.words z.2 := funext fun z => congrFun (previous z.1).geometry z.2
  have hrows := (r.directorySeed_spec i c q).1
  have hs : (dir).sites.trans (finCongr (rect i)).toEmbedding =
      siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.widthSeed i).toEmbedding :=
    DFunLike.ext _ _ fun v => Fin.ext (hrows v)
  have ep := r.geometry_endpoints i c q
  let T := loadMultiplier e*(src.pattern i).record*k*bound i.val
  have capT : 2*T < 2^w := (Nat.mul_le_mul_left 2 (growth i)).trans_lt (word i)
  let data := fun j => (old j).bankFields
  let fields := header.nested k V i.val
  have fieldOK := header.nested_widths leaf k V base i.val
  have prevOK := fun j => (previous j).ports
  have branch := jointAt_image (Old := src.StatePins last high V E w i.val)
    (B := Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (src.asPath.depth last high (i.val+1)+1) ⊕ ↥(src.catalog (i.val+1)))
    e fields (rect i) (fits i) st q old (fun j => (c j).val.names.sites) dir
    (r.widthSeed i).toEmbedding port (seeds i) number (nodes i) y (r.fits i c) hs
    (fun j => (previous j).widths true) (by rw [oldGeo]; exact ep)
    prevOK fieldOK.fit fieldOK.holes data (positive i) (r.installed i c).records
    (fun j => (previous j).capacity) (fun _ _ => ⟨le_rfl,le_rfl⟩) capT
  constructor
  · have geom := branch.1
    rw [oldGeo] at geom
    exact geom.trans (r.geometry_words i c q)
  · intro b
    let measure (s : Site) := if b then s.size else s.work
    exact Covers.stored dir (result).val.names (r.stored i c q) (r.saved_names i c q) tape
      (assignedColumn b) _ measure (branch.2 b)
  · let p := (st).result e q
    have hp : (fields.parallel k (V i.val)).Reads p.pack.layout (dir).sites ids := by
      constructor
      · rintro ⟨j,a⟩
        have he := finProdFinEquiv.symm_apply_apply (j,port a)
        change (finProdFinEquiv.symm (finProdFinEquiv (j,port a))).1.val*V i.val +
          fields.host (finProdFinEquiv.symm (finProdFinEquiv (j,port a))).2 = _
        rw [he,(prevOK j).attach a,hrows]
        change j.val*V i.val+_ = _+V i.val*j.val
        ac_rfl
      · exact (header.nested_widths leaf k V base (i.val+1)).live
      · exact (header.nested_widths leaf k V base (i.val+1)).holes
    exact Ports.Reads.stored p (result).val.placed dir (result).val.names (r.stored i c q)
      _ _ (r.saved_names i c q) hp
  · have ht := (st).privatePrograms_bankWithin e q old (dir).sites (dir).cables ids (seeds i) number data
      (r.installed i c).records true (positive i) (fun j => (previous j).capacity) (fun _ _ => ⟨le_rfl,le_rfl⟩)
    have stored := bankWithin_stored (fin' := portFintype (P := P) (k := k) (b := i.val+1)) ((st).result e q) (result).val.placed dir (r.stored i c q)
      tape true T ht
    exact fun t => (stored t).trans (growth i)

include base positive growth word in
/-- Reindexing the node's guess wires gives the same readback on the normalized
inner compiler's public history encoding. -/
theorem widthSteps_read (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (y j)) :
    WidthRead header leaf bound (i.val+1) result
      (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number i c q old) out := by
  let localGuess := pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin) (depth := src.asPath.depth last high)
    (e := e) (fun _ => w) i
  have hw : g ∘ localGuess = native := word_at_pin (B := fun i => (src.pattern i).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i st (r.fits i c) q
  have wire := scheduled_eval (r.widthNode header rect fits i) localGuess id (fun z : Fin k × Words i.val => y z.1 z.2) g
  rw [hw] at wire
  have outEq : out = (r.widthNode header rect fits i).eval (assign native) ∘ Sum.inl :=
    funext fun z => congrFun wire (.inl z)
  rw [outEq]
  exact r.widthNode_read header leaf rect fits seeds number bound base positive growth word i c q old y previous

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end
