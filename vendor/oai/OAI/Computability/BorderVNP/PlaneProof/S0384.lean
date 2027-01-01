module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0340
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0280
public import OAI.Computability.BorderVNP.PlaneProof.S0376
public import OAI.Computability.BorderVNP.PlaneProof.S0342

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedNodeEnvelope

/-! # Row and word budget for an actual scheduled node

The canonical payload uses three Boolean wires per quaternion position and one
tag per finite catalog element. This gives a fixed linear depth bound on its
width. The circuit cost includes its validity flag and all histogram inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows Shortening.PublicPopulation BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- Gates, conjunction, and histogram words of a scheduled combining frame
have one row-volume factor times a fixed power of the logarithmic address
budget. The full named-state receipt is retained for the very same frame. -/
theorem scheduledNode_envelope (hm : 0 < m) :
    ∃ P₀ cut A p : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (old lev d k : ℕ) (hold : old=lev+2*src.word)
        (_ : src.floor ≤ lev) (_ : 1 ≤ d) (_ : lev+1=d+2*src.word) (hk : 0<k)
        (_ : cut ≤ old+1) (V E V' E' seeds W w : ℕ) (S' : Finset (HyperbolicHost (Cube D)))
        (_ : S'=src.bins.successorSites src.word e)
        (_ : V'=siteCapacity e (k*V) seeds) (_ : E'=edgeCapacity e (k*E) seeds)
        (_ : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        P₀ < 2^w → k*W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → V' ≤ 2^w → E' ≤ 2^w →
        Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
          (Pins S' (lev+1) V' E' w ⊕ Unit),
          (∀ T, k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
            f.size+(2*k+4)+Fintype.card (Words (Seed src.bins lev) e.count w) ≤
              (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
          NodeRun.{u,v} (P := P) (bits := bits) src hold hk S' W f := by
  obtain ⟨P₀,cut,front,C,p,F,s,hP,make⟩ := scheduledNode_frames.{u,v} src hm
  let q := Fintype.card (Cube D)
  let bins := Fintype.card src.bins.Bin
  let bank := (sitePattern (n := src.word) src.bins).bins
  let G := 90*q+S.card
  obtain ⟨A,z,hcost⟩ := SelectedNodeCost.bound_le front (Fintype.card src.bins.types) bins bank
    e.count q src.word G 1 C p F s
  refine ⟨P₀,cut,A,z,hP,?_⟩
  intro P bits old lev d k hold floor hd level hk hcut V E V' E' seeds W w S' hs hv he seed vol den fits run fitV fitSeed fitV' fitE' hword
  obtain ⟨f,hf,hsem⟩ := make (P := P) (bits := bits) old lev d k hold floor hd level hk hcut
    V E V' E' seeds W w S' hs hv he seed den fits run fitV fitSeed fitV' fitE' hword
  refine ⟨f,?_,hsem⟩
  intro T hV hE hw
  let data := Fintype.card (ProductSlots q (old+1) ⊕ ↥S)
  have payload : data ≤ G*(lev+1+2*src.word+1)^1 := by
    have hr : S.card ≤ S.card*(old+2) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [data,ProductSlots,StackFrame.Slots,AddressCircuit.width,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_bool,Fintype.card_coe,G,pow_one]
    rw [show lev+1+2*src.word+1 = old+2 by omega]
    nlinarith only [hr]
  have hseed : Fintype.card (Seed src.bins lev) = seeds := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((seedLevel level).trans seed)
  have hvol : seeds = vol*bins := by simpa only [Seed,Fintype.card_prod] using hseed.symm
  have hwords : Fintype.card (Words (Seed src.bins lev) e.count w) = seeds*e.count*w := by
    simp only [Words,Fintype.card_prod,Fintype.card_fin,hseed,Nat.mul_assoc]
  obtain ⟨l,hd',hkey,hterms,hh⟩ := hcost k V E w data lev d vol T seeds hV hE hw
    (depth_le_clog_tiles (Cube D) (lev+1)) level payload hvol
  rw [hwords]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (hf T l hE hw hd' hkey hterms) _) _).trans hh

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedSubdivision

/-! # The actual subdivision frame at an outer epoch boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Cover.AddressCircuit Shortening Packing Catalog Adaptive
open Shortening.PublicCapacity Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape}

/-- A named leaf of the physical shortening program installed above the given outer children. -/
noncomputable abbrev Inner (S : SiteSchedule e) (start t : ℕ) (V E cap : ℕ → ℕ) (w : ℕ)
    (P : Type) [Fintype P] (bits : P → ℕ) (j : ℕ) :=
  NamedState.Admissible (S.source.NamedGood (P := Port (fan S) P t) (bits := width bits (fan S) t)
    (k := S.fanIn) (Extra := fun _ => Unit) S.last (S.high (offset S start t)) V E w cap (fun _ _ => True)) j

/-- The native leaves, their actual input routes, and every word written by the shared frame. -/
structure Inputs (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (budget V E cap : ℕ → ℕ) (w : ℕ)
    (pre : Frame (Fin (fan S) × Pins S start shape w t)
      (Fin (fan S) × S.source.StatePins S.last (S.high (offset S start t)) V E w 0))
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t) where
  siteWidth : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites
  edgeWidth : E 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).edges
  /-- The admissible round-zero states produced by subdividing the outer children. -/
  flat : Fin (fan S) → Inner S start t V E cap w P bits 0
  /-- The original packs and routes whose subdivisions give the placed round-zero states. -/
  initialSites : ∀ i, InitialSites (flat i).val.placed S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = (c i).val.pack
  originalRoutes : ∀ i, HEq (initialSites i).routes (routes deep ht c i)
  originalPotential : ∀ i, (initialSites i).routes.potential S.weight = (routes deep ht c i).potential S.weight
  names : ∀ i, HEq (flat i).val.names (RouteRows.initialDirectory (c i).val.pack (routes deep ht c i)
    (c i).val.rows (c i).val.dummy S.radius_pos)
  initialWords : ∀ i, (fun j => pre.eval (childWords c) (i,j)) = (flat i).val.words

private theorem attachRow_heq {D V E V' E' a b : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) a} {p' : PlacedPack D P bits K (Cube D) b}
    {dir : Directory p V E} {dir' : Directory p' V' E'}
    (hl : a=b) (hv : V=V') (he : E=E') (hp : HEq p p') (hd : HEq dir dir') (z : P) :
    (dir.sites (p.pack.layout.attach z)).val = (dir'.sites (p'.pack.layout.attach z)).val := by
  cases hl; cases hv; cases he
  cases eq_of_heq hp
  cases eq_of_heq hd
  rfl

/-- An attached port keeps the exact public site number of its original outer child. -/
theorem Inputs.originalSiteRow {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {w : ℕ} {pre} {c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits)
      (shape := shape) (w := w) budget) t} (input : Inputs deep ht budget V E cap w pre c)
    (i : Fin (fan S)) (p : Port (fan S) P t) :
    ((input.flat i).val.names.sites ((input.flat i).val.placed.pack.layout.attach p)).val =
      ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val := by
  let lev := S.start_level (offset S start t)
  have original := RouteRows.actual_initial S.radius_pos (input.flat i).val.placed (input.initialSites i)
    (c i).val.pack (routes deep ht c i) lev (input.originalPack i) (input.originalRoutes i)
  exact attachRow_heq lev input.siteWidth input.edgeWidth original (input.names i) p

private def routePin {M : Type} {q V E w a b : ℕ} (h : a=b) :
    RouteRows.Pins M q (b+1) V E w → RouteRows.Pins M q (a+1) V E w := by cases h; exact id

private theorem readyAt {D a b q w : ℕ} {P : Type} {K : Type*} {bits : P → ℕ}
    {L : ℝ} {enum : Fin q ≃ Cube D} {p : Pack D P bits K} {r : SiteRoutes p (Cube D) a L}
    {s : Shape} {rows : Rows s p.layout} {dummy : Fin s.edges → p.layout.Site} {x}
    (h : a=b) (ready : RouteRows.Ready enum p r rows dummy (w := w) x) :
    RouteRows.Ready enum p (reindexRoutes h r) rows dummy (x ∘ routePin h) := by
  cases h
  exact ready

private theorem directoryAt_heq {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory p V E) :
    HEq (directoryAt hv he dir) dir := by cases hv; cases he; rfl

private theorem directoryAt_reads_initial {D V E V' E' lev l w : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {S S' : Finset (HyperbolicHost (Cube D))} {p : PlacedPack D P bits K (Cube D) lev}
    (hl : lev+1=l) (hs : S'=S) (hv : V'=V) (he : E'=E) (dir : Directory p V E)
    (y : NamedKernel.Pins S l V E w → Bool) (reads : dir.Reads S (segmentField (factorEnum D) S hl) y) :
    (directoryAt hv he dir).Reads S' (segmentField (factorEnum D) S' rfl) (y ∘ outputPin hl hs hv he) := by
  cases hl; cases hs; cases hv; cases he
  exact reads

set_option maxHeartbeats 2400000 in
/-- One pair of subdivision constants works at all outer levels. The frame transports its
inputs and outputs along the prescribed depth and rectangle equalities. At every admissible
child tuple the computed row assignment is stored verbatim on the geometric subdivision. -/
theorem subdivision_inputs (S : SiteSchedule e) :
    ∃ C exponent : ℕ, ∀ {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T),
      let d := offset S start t
      ∀ (_level : S.FitsLevels d) (_leaves : S.HasLeaves d) (shape : ℕ → Shape)
        (budget V E cap : ℕ → ℕ) (w : ℕ),
      let s := shape t
      let next := s.subdivide ⌈S.budget/S.radius⌉₊
      V 0 = next.sites → E 0 = next.edges → next.sites ≤ 2^w →
      (1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*
        (1+budget t) ≤ cap 0 →
      ∃ pre : Frame (Fin (fan S) × Pins S start shape w t)
        (Fin (fan S) × S.source.StatePins S.last (S.high d) V E w 0),
      pre.size ≤ 1 + fan S*(300*(s.sites+2*s.edges+1)*
        (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots (Fintype.card (Cube D)) (S.high d+1))+1)^3 +
        1 + next.sites*C*(S.high d+2)^exponent + next.edges*(2+3*w)*8) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ}
        (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t),
        Nonempty (Inputs deep ht budget V E cap w pre c) := by
  obtain ⟨C,exponent,batch⟩ := RouteRows.subdivision_batch (L := S.budget) (factorEnum D) S.radius_pos
  refine ⟨C,exponent,?_⟩
  intro start T t deep ht d level leaves shape budget V E cap w s next hv he fit initialCap
  obtain ⟨batchFrame,gateBound,read⟩ := batch (S.high d) (fan S) s w fit
  let ha : depth S start t = S.high d := (levels S deep ht).2.2.symm
  let hl := congrArg (·+1) level.1
  let incoming := Prod.map (id : Fin (fan S) → _) (routePin (M := allowedMoves (Cube D) S.budget)
    (q := Fintype.card (Cube D)) (V := s.sites) (E := s.edges) (w := w) ha)
  let out := outputPin (D := D) (w := w) hl S.initial_catalog hv he
  let pre := (batchFrame.subst (Frame.initial incoming)).select (Prod.map (id : Fin (fan S) → _) out)
  have size : pre.size = batchFrame.size := (Frame.select_size _ _).trans
    ((Frame.subst_size _ _).trans (Nat.zero_add _))
  refine ⟨pre,size.le.trans gateBound,?_⟩
  intro P inst bits c
  let words := childWords (S := S) (start := start) (W := Pins S start shape w) (t := t) c
  let x := words ∘ incoming
  have assigned : (Frame.initial incoming).eval words = x := funext fun j => Frame.initial_eval incoming words j
  let y (i : Fin (fan S)) := fun j => batchFrame.eval x (i,j)
  have reads := fun i => read i (c i).val.pack (routes deep ht c i) (c i).val.rows (c i).val.dummy x
    (readyAt ha (c i).property.ready)
  obtain ⟨named,init,original⟩ := S.named_leaves (factorEnum D) level leaves (fun i => (c i).val.pack)
    (routes deep ht c) (fun i => (c i).val.rows) (fun i => (c i).val.dummy) (fun _ => ()) y reads
  let namedAt (i : Fin (fan S)) : S.source.NamedAt S.last (S.high d) V E w (Port (fan S) P t)
      (width bits (fan S) t) S.fanIn (fun _ => Unit) 0 :=
    ⟨(named i).placed,directoryAt hv he (named i).names,y i ∘ out,()⟩
  obtain ⟨fields,within⟩ := inputFields deep ht c
  have good (i : Fin (fan S)) : S.source.NamedGood S.last (S.high d) V E w cap (fun _ _ => True) 0 (namedAt i) := by
    obtain ⟨hp,_,hr,_,_,placed,_,hreads⟩ := original i
    refine ⟨placed,directoryAt_reads_initial hl S.initial_catalog hv he (named i).names (y i) hreads,?_,trivial⟩
    let data := cast (congrArg (fun z : Pack D (Port (fan S) P t) (width bits (fan S) t) K => RecordData z.layout)
      hp.symm) (fields i)
    have transported := RecordData.transfer_site_cap level.1 hp hr (fields i) true (budget t) (within i)
    have installed := (init i).installedData_within data true (budget t) transported
    refine ⟨(init i).installedData data,fun tile => ?_⟩
    have hi : (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0) : Fintype (Port (fan S) P t)) =
        portFintype (P := P) (k := fan S) (b := t) := Subsingleton.elim _ _
    change 1 + @localRecords D _ (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) _
      (named i).placed.pack.layout true _ _ _ ≤ _
    rw [hi]
    exact (installed tile).trans initialCap
  refine ⟨⟨hv,he,fun i => ⟨namedAt i,good i⟩,init,fun i => (original i).1,fun i => (original i).2.2.1,
    fun i => (original i).2.1,fun i => (directoryAt_heq hv he (named i).names).trans
      (original i).2.2.2.2.2.2.1,?_⟩⟩
  intro i
  funext j
  exact (Frame.select_eval (batchFrame.subst (Frame.initial incoming))
    (Prod.map (id : Fin (fan S) → _) out) words (i,j)).trans
    ((Frame.subst_eval batchFrame (Frame.initial incoming) words (i,out j)).trans
      (congrArg (fun z => batchFrame.eval z (i,out j)) assigned))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedNamedProgram

/-!
# A normalized program of the literal named physical node circuits

The motion and stage of each admissible child tuple are taken from its own
physical node execution. Guessing any valid histogram saves the actual
output pins and sparse rows, and the resulting state is admissible at the
next source level. The guard accepts exactly the normalized history codec.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins Shortening.PublicParallel Shortening.StaticRows NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ)
    (V E : ℕ → ℕ) (w : ℕ) (cap : ℕ → ℕ) {Extra : ℕ → Type v}
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop) (hk : 0<k)

/-- Actual geometric projection of the admissible named state. -/
noncomputable abbrev namedView (j : ℕ) (x : (NamedState.Admissible (p.NamedGood last high V E w cap keep) j)) := x.val.placed

/-- Every input cable uses its actual sparse name within its child rectangle. -/
noncomputable abbrev childSlots (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) : CableSlots (raw fun j => (c j).val.placed) :=
  ⟨k*E i.val,parallelName fun j => (c j).val.names.cables⟩


set_option genInjectivity false in
/-- The complete named program and its selected, measured, circuit-correct
stages. The original sparse input and destination rows remain explicit. -/
structure NamedRun (nodes : ∀ i : Fin b, p.Node last high V E w k i) where
  /-- The normalized physical history on its actual admissible named arrays. -/
  program : Normalized.Program (A := NamedState.Admissible (p.NamedGood last high V E w cap keep))
    (depth := p.asPath.depth last high) (B := fun i => (p.pattern i).bins.Bin) e (p.namedView last high V E w cap keep)
  /-- Every attained count fits the public histogram width. -/
  fits : program.Fits (fun _ => w)
  /-- The real shared node circuit enforces the exact histogram encoder. -/
  correct : LocalCorrect (program.codec fits) (NamedState.represents (good := p.NamedGood last high V E w cap keep)) (p.namedKernels last high V E w nodes)
  /-- The selected labels and motions from the actual child words. -/
  selected : ∀ (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)),
    (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val.placed) hk
  /-- The physical stage is the one installed on these words and input names. -/
  installed : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val), p.InstalledStage last high (p.namedView last high V E w cap keep) hk i c (selected i c) (p.childSlots last high V E w cap keep i c) (program.stage i c)
  /-- Actual sparse destination rows used on each history. -/
  directory : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e),
    Directory ((program.stage i c).result e q) (V (i.val+1)) (E (i.val+1))
  /-- The seed rectangle of the actual public compiler. -/
  seedCount : Fin b → ℕ
  /-- Static seed numbering shared by the population pass, output site names and output cables. -/
  seedCode : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (p.pattern i).bins
    (p.asPath.depth last high (i.val+1)) ≃ Fin (seedCount i)
  /-- The old-only intermediate frame of the very same selected node. -/
  operands : ∀ i : Fin b, Shortening.PublicDenseReceipt.Operands (Fin k × p.StatePins last high V E w i.val)
    (Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1))) D (k*E i.val) w
  /-- The actual bin key is a deck address followed by the fixed relative bin tag. -/
  keyBits : ∀ i, (operands i).keyBits = Shortening.PublicDenseReceipt.operandBits D (p.pattern i).bins.Bin
    (p.asPath.depth last high (i.val+1))
  /-- All gates of the old-only operand table are covered by this actual geometry pass. -/
  operand_size : ∀ i, (operands i).frame.size ≤ (nodes i).size
  /-- The complete table computed from the assigned child words describes this chosen stage. -/
  operand_read : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val),
    (operands i).OnStage e (program.stage i c) (parallelName fun j => (c j).val.names.sites)
      (parallelName fun j => (c j).val.names.cables) (seedCode i) (fun z => (c z.1).val.words z.2)
  /-- Both site and cable numbers use the source table's own fixed seed ordering. -/
  numbered : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist,
    (∀ v, ((directory i c hist).sites v).val = (siteRows e (program.stage i c).input
      (parallelName fun j => (c j).val.names.sites) (seedCode i).toEmbedding v).val) ∧
    ∀ z, ((directory i c hist).cables z).val = (program.stage i c).cableNumber e (seedCode i).toEmbedding hist z
  /-- The stored network is the exact dense reindexing at its assigned rows. -/
  stored : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e), (program.advance i c q).val.placed = ((program.stage i c).result e q).dense (directory i c q).cables

  /-- The actual saved state carries the very same sparse site and cable directory. -/
  saved_names : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e),
    HEq (program.advance i c q).val.names (directory i c q).dense

variable {p last high V E w cap keep hk} in
/-- The actual source order numbers both output rectangles throughout all accepted branches. -/
theorem NamedRun.fixed_directory_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist,
        (∀ v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val) ∧
        ∀ z, ((r.directory i c hist).cables z).val = (r.program.stage i c).cableNumber e seed.toEmbedding hist z :=
  ⟨r.seedCount i,r.seedCode i,r.numbered i⟩

variable {p last high V E w cap keep hk} in
/-- The fixed site ordering of all physical branch successors. -/
theorem NamedRun.fixed_site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist v,
        ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨n,seed,names⟩ := r.fixed_directory_numbers i
  exact ⟨n,seed,fun c hist => (names c hist).1⟩

variable {p last high V E w cap keep hk} in
/-- Specialize the one fixed stage-wide seed ordering to the chosen child words. -/
theorem NamedRun.site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ hist v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
        (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨seeds,seed,hs⟩ := r.fixed_site_numbers i
  exact ⟨seeds,seed,hs c⟩

/-- Each retained old site occupies its original within-copy sparse row. -/
theorem NamedRun.retained_sites {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (v : (raw fun j => (c j).val.placed).layout.Site) :
    ((r.directory i c q).sites (.inl v)).val = ((parallelName fun j => (c j).val.names.sites) v).val := by
  obtain ⟨_,_,names⟩ := r.site_numbers i c
  exact names q (.inl v)

/-- The exact destination names consumed by quantitative geometry and record replay. -/
noncomputable def NamedRun.saveNames {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) : r.program.SaveNames where
  capacity := fun i _ _ => E (i.val+1)
  number := fun i c q => (r.directory i c q).cables
  stored := r.stored

/-- Any extra payload invariant can be extended on the exact serialized bits
of an attained node. The common geometric, record and directory invariants
are discharged by the physical kernel itself. -/
def RetainsNamed : Prop :=
  ∀ (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val))
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val.placed) hk)
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => (c j).val.placed)),
    p.InstalledStage last high (p.namedView last high V E w cap keep) hk i c sel (p.childSlots last high V E w cap keep i c) s →
    ∀ (q : s.Index e) (dir : Directory (s.result e q) (V (i.val+1)) (E (i.val+1)))
      (z : p.StatePins last high V E w (i.val+1) → Bool),
      dir.dense.Reads (p.catalog (i.val+1)) (segmentField (factorEnum D) (p.catalog (i.val+1)) rfl) z →
      ∃ x : Extra (i.val+1), keep (i.val+1) ⟨(s.result e q).dense dir.cables,dir.dense,z,x⟩

/-- No further payload invariant is required for the physical geometric
state and its actual words. -/
theorem retains_unit : p.RetainsNamed (P := P) (bits := bits) (Extra := fun _ => Unit) last high V E w cap
    (fun _ _ => True) hk := fun _ _ _ _ _ _ _ _ _ => ⟨(),trivial⟩

set_option maxHeartbeats 800000 in
/-- Assemble the very node frames selected by the source path into an actual
named adaptive program. Choices can depend on all child bits, and the
stage, guard, saved directory and geometry continue to share one witness. -/
theorem namedRun_of_nodes (nodes : ∀ i : Fin b, p.Node last high V E w k i) (widthCap : Fin b → ℕ)
    (run : ∀ i : Fin b, SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
      (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (widthCap i) (nodes i))
    (widths : ∀ i : Fin b, Fintype.card (Cube D → Deck (p.asPath.depth last high i.val+1))*cap i.val ≤ widthCap i)
    (growth : ∀ i : Fin b, (p.pattern i).record*k*cap i.val ≤ cap (i.val+1))
    (retain : p.RetainsNamed last high V E w cap keep hk) :
    Nonempty (p.NamedRun last high V E w cap keep hk nodes) := by
  let inputs := fun (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) => fun j => (c j).val
  choose seedCounts seedCodes operand keySize operandCost applyNode using run
  have execute (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) := applyNode i (inputs i c)
    (fun j => (c j).property.placed) (fun j => (c j).property.reads) (fun j => by
      obtain ⟨data,within⟩ := (c j).property.expanded
      exact (widths_of_recordsWithin _ data within).trans (widths i))
  choose select stage names receipt siteIDs cableIDs operandRead room guard output using execute
  let kernel := p.namedKernels last high V E w nodes
  let oldWords (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) :=
    fun z : Fin k × p.StatePins last high V E w i.val => (c z.1).val.words z.2
  let savedWords (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :=
    (kernel i.val i.isLt).eval (Sum.elim (oldWords i c) (NamedState.guess (w := fun _ => w) e stage room i c q)) ∘ Sum.inl
  have installed (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) :=
    p.installed_of_receipt last high (p.namedView last high V E w cap keep) hk i c (select i c) (p.childSlots last high V E w cap keep i c) (stage i c) (receipt i c)
  have readback (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :
      (names i c q).dense.Reads (p.catalog (i.val+1)) (segmentField (factorEnum D) (p.catalog (i.val+1)) rfl)
        (savedWords i c q) := by
    let g := NamedState.guess (w := fun _ => w) e stage room i c q
    let pin := pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin)
      (depth := p.asPath.depth last high) (e := e) (fun _ => w) i
    have hword : g ∘ pin = NamedReceipt.word (stage i c) (room i c) q := word_at_pin (B := fun i => (p.pattern i).bins.Bin) (lev := p.asPath.depth last high) (w := fun _ => w) i (stage i c) (room i c) q
    have heval := scheduled_eval (nodes i) pin id (oldWords i c) g
    rw [hword] at heval
    have hbits : savedWords i c q = (nodes i).eval (Sum.elim (oldWords i c) (NamedReceipt.word (stage i c) (room i c) q)) ∘ Sum.inl :=
      funext fun j => congrFun heval (.inl j)
    rw [hbits]
    exact output i c q
  have payloadChoice (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) := retain i c (select i c) (stage i c)
    (installed i c) q (names i c q) (savedWords i c q) (readback i c q)
  choose extra metadata using payloadChoice
  have closed (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :
      p.NamedGood last high V E w cap keep (i.val+1) (NamedState.save e stage room kernel names extra i c q) := by
    obtain ⟨data,hr⟩ := (stage i c).namedSave_records e q (names i c q) (installed i c).records true (cap i.val)
      (fun j => (c j).property.expanded)
    refine ⟨(installed i c).saved q _ (names i c q).cables,readback i c q,⟨data,?_⟩,metadata i c q⟩
    intro t
    have hi : portFintype (k := k) (P := P) (b := i.val+1) = instFintypeProd (Fin k) (Port k P i.val) :=
      Subsingleton.elim _ _
    change 1 + @localRecords D _ portFintype _ _ _ _ _ _ ≤ _
    rw [hi]
    exact (hr t).trans (growth i)
  let F := NamedState.program e stage room kernel names extra closed
  have guards (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val))
      (g : Pin (Cube D) (fun i => (p.pattern i).bins.Bin) (p.asPath.depth last high) e.count (fun _ => w) i.val → Bool) :
      (kernel i.val i.isLt).eval (Sum.elim (oldWords i c) g) (.inr ()) = true ↔
        BankCircuit.Accepted e (stage i c).matched (fields (e := e) (fun _ => w) i g) := by
    let pin := pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin)
      (depth := p.asPath.depth last high) (e := e) (fun _ => w) i
    have hflag := congrFun (scheduled_eval (nodes i) pin id (oldWords i c) g) (.inr ())
    change (scheduled (nodes i) pin id).eval (Sum.elim (oldWords i c) g) (.inr ()) = true ↔ _
    rw [hflag]
    exact guard i c (g ∘ pin)
  exact ⟨⟨F,NamedState.fits e stage room kernel names extra closed,
    NamedState.correct e stage room kernel names extra closed guards,select,installed,names,seedCounts,seedCodes,operand,keySize,operandCost,operandRead,(fun i c q => ⟨siteIDs i c q,cableIDs i c q⟩),fun _ _ _ => rfl,fun _ _ _ => HEq.rfl⟩⟩

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewNumericName

/-! # History-independent numeric site names in the exterior field writer

The team selects a bottom group by division by the copy count. The block number
is the original row in that group's deck enumeration. Each enclosing public
epoch adds the fixed offsets of its child rectangles. Encoding that sum with
the original site column gives the pointer bits of the actual sewn fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open PackedHistoryCircuit Epoch Epoch.Round CellEntries PublicCapacity TeamContraction
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} (program : Factory.Dense.Programs S)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ)
    (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (count : (Factory.ofDenseSchedule program).fan^T*copies = R+1)

/-- The fixed reserved rectangles of the actual grouped deck grid. -/
noncomputable abbrev bottomShape (axes gridDepth : ℕ) :=
  gridShape (GridHosts.tileCount axes gridDepth) (Fintype.card (Direction axes))

/-- The actual grouped bottom grid uses the supplied tile order for its site
names and the tile/direction product for its cable names. -/
noncomputable def groupedGridRows (copies : ℕ) :
    Rows (bottomShape axes gridDepth) ((wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies) where
  site := order.symm.toEmbedding
  edge := ((Equiv.prodCongr order.symm (Fintype.equivFin (Direction axes))).trans finProdFinEquiv).toEmbedding

variable (bottom : (Factory.ofDenseSchedule program).State
    (fun _ : Fin (GridHosts.tileCount axes gridDepth) => copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies)

/-- The initial public row of a supplied tile is exactly its tile ordinal. -/
theorem bottom_row (i : Fin (GridHosts.tileCount axes gridDepth)) :
    (sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)).site (bottom.pack.layout.attach i) = i :=
  (sameRows_attach installed.symm _ i).trans (order.symm_apply_apply i)

/-- The complete final site and cable row embeddings on a selected branch
above the actual installed deck grid. -/
noncomputable def gridDirectory (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :=
  outerDirectory program deep (bottomShape axes gridDepth) bottom
    (sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)) T le_rfl q

/-- The concrete block-host map used by the normalized factory's sewn term. -/
noncomputable def gridHosts (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :=
  let F := Factory.ofDenseSchedule program
  let L := (flattenPack T ((F.histories deep bottom T).term q).pack).layout
  let retained := (Retains.parallel fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm).trans
    (denseOuterHosts program deep bottom q)
  GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained

/-- The numeric row of every true original block host is computed from
the initial block ordinal and the fixed outer child digits, independently
of the selected motions and histograms. -/
theorem grid_host_row (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin (R+1)) (i : Fin (GridHosts.tileCount axes gridDepth)) :
    ((gridDirectory program G axes gridDepth order position deep bottom installed q).site
      ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i.val))).val =
      flatOffset (outerOffset S start (bottomShape axes gridDepth)) T
        (GridHosts.teamBlocks ((Factory.ofDenseSchedule program).fan^T) copies count u).1 + i.val := by
  let F := Factory.ofDenseSchedule program
  let group := (GridHosts.teamBlocks (F.fan^T) copies count u).1
  let base := sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)
  let ret := Retains.ofEq installed.symm
  let final := denseOuterHosts program deep bottom q
  let code := (gridDirectory program G axes gridDepth order position deep bottom installed q).site
  have hb : ret.site (GridHosts.baseHost (S := Fin axes → Deck (gridDepth+2)) order i.val) = bottom.pack.layout.attach i :=
    (congrArg ret.site (GridHosts.baseHost_val order i)).trans (ret.attach i).symm
  refine (congrArg (fun v => (code (final.site ⟨group,v⟩)).val) hb).trans ?_
  exact (retained_name program deep (bottomShape axes gridDepth) bottom base q group i).trans
    (congrArg (_ + ·) (congrArg Fin.val (bottom_row program G axes gridDepth order position bottom installed i)))

/-- The public integer code used by the exterior pointer columns. It has
no history argument. Indices beyond the address rectangles receive zero. -/
noncomputable def originalNumericName (S : Normalized.SiteSchedule e) (start T copies : ℕ)
    (initial : Shape) {d : ℕ} (codes : Fin (outerShape S start initial T).sites ↪ Fin (2^d))
    (team block : ℕ) : ℕ :=
  if hu : team/copies < (S.fanIn^S.rounds)^T then
    let row := flatOffset (outerOffset S start initial) T ⟨team/copies,hu⟩ + block
    if hr : row < (outerShape S start initial T).sites then (codes ⟨row,hr⟩).val else 0
  else 0

/-- Exact host-name agreement required by the Boolean sewn-field representation
on every original team and block. The site code table is fixed in advance. -/
theorem originalNumericName_host {d : ℕ} (codes :
    Fin (outerShape S start (bottomShape axes gridDepth) T).sites ↪ Fin (2^d))
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin (R+1)) (i : ℕ) (hi : i < GridHosts.tileCount axes gridDepth) :
    originalNumericName S start T copies (bottomShape axes gridDepth) codes u.val i =
      (codes ((gridDirectory program G axes gridDepth order position deep bottom installed q).site
        ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i)))).val := by
  let F := Factory.ofDenseSchedule program
  let group := (GridHosts.teamBlocks (F.fan^T) copies count u).1
  let initial := bottomShape axes gridDepth
  let v := (gridDirectory program G axes gridDepth order position deep bottom installed q).site
    ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i))
  have hv : v.val = flatOffset (outerOffset S start initial) T group + i :=
    grid_host_row program G axes gridDepth order position deep count bottom installed q u ⟨i,hi⟩
  have hu : u.val/copies < (S.fanIn^S.rounds)^T := group.isLt
  have hr : flatOffset (outerOffset S start initial) T group+i < (outerShape S start initial T).sites :=
    hv ▸ v.isLt
  unfold originalNumericName
  rw [dite_eq_left hu]
  change (if h : flatOffset (outerOffset S start initial) T group+i < _ then
    (codes ⟨flatOffset (outerOffset S start initial) T group+i,h⟩).val else 0) = (codes v).val
  rw [dite_eq_left hr]
  exact congrArg (fun z => (codes z).val) (Fin.ext hv.symm)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkPortPath

/-! # Fixed argument columns on all stages of an epoch

The public port directory at a stage consists of one copy of the previous
directory for every child. Only the static site rectangle size determines
its host displacements. Flattening retains the same integers and changes
their argument labels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening Shortening.Adaptive
open scoped Classical

/-- A length-only port header with its public argument enumeration. -/
structure PortTable (P : Type) where
  /-- Number of allocated rows in the argument directory, including vacant rows. -/
  count : ℕ
  /-- Assign each argument its distinct public directory row. -/
  row : P ↪ Fin count
  /-- Stored attachment pointer and bit width for every allocated row. -/
  fields : Ports count

/-- Concatenate argument directories in the stage's child order. -/
def PortTable.parallel {P : Type} (p : PortTable P) (fan sites : ℕ) : PortTable (Fin fan × P) :=
  ⟨fan*p.count,Parallel.portRows fan p.row,p.fields.parallel fan sites⟩

/-- Fixed header for each of the recursively nested internal-stage argument types. -/
def PortTable.path {P : Type} (p : PortTable P) (fan : ℕ) (sites : ℕ → ℕ) :
    (j : ℕ) → PortTable (Port fan P j)
  | 0 => p
  | j+1 => (p.path fan sites j).parallel fan (sites j)

/-- Reindex the root's port labels by their row-major leaf, preserving its
physical slot header for the next outer epoch. -/
def PortTable.flatten {P : Type} {k : ℕ} (b : ℕ) (p : PortTable (Port k P b)) : PortTable (Fin (k^b) × P) :=
  ⟨p.count,Flat.portRows b p.row,p.fields⟩

/-- Static width words, including the unique zero width at each unused row. -/
structure PortTable.Widths {P : Type} (p : PortTable P) (bits : P → ℕ) (w : ℕ) : Prop where
  live : ∀ a, p.fields.width (p.row a) = bits a
  holes : ∀ i, i ∉ Set.range p.row → p.fields.width i = 0
  fit : ∀ i, p.fields.width i < 2^w

/-- Repeating argument headers preserves their physical width and all holes. -/
theorem PortTable.Widths.parallel {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k V : ℕ) : (p.parallel k V).Widths (fun a => bits a.2) w := by
  constructor
  · rintro ⟨i,a⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (i,p.row a))).2) = bits a
    simpa only [Equiv.symm_apply_apply] using h.live a
  · intro i hi
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hv : r ∉ Set.range p.row := by rintro ⟨a,rfl⟩; exact hi ⟨(j,a),rfl⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (j,r))).2) = 0
    simpa only [Equiv.symm_apply_apply] using h.holes r hv
  · exact fun i => h.fit (finProdFinEquiv.symm i).2

/-- All nested width words are therefore known before a child or branch is selected. -/
theorem PortTable.Widths.path {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k : ℕ) (V : ℕ → ℕ) (n : ℕ) : (p.path k V n).Widths (width bits k n) w := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.parallel k (V n)

/-- The original widths and all unused slots survive flattening. -/
theorem PortTable.Widths.flatten {P : Type} {k b w : ℕ} {p : PortTable (Port k P b)} {bits : P → ℕ}
    (h : p.Widths (width bits k b) w) : (p.flatten b).Widths (fun a => bits a.2) w := by
  constructor
  · intro a
    change p.fields.width (p.row ((portEquiv k P b).symm a)) = bits a.2
    simpa only [Equiv.apply_symm_apply] using (h.live ((portEquiv k P b).symm a)).trans (width_portEquiv bits k b _)
  · intro i hi
    apply h.holes i
    rintro ⟨v,rfl⟩
    exact hi ⟨portEquiv k P b v,congrArg p.row ((portEquiv k P b).symm_apply_apply _)⟩
  · exact h.fit

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankProgramCapacity

/-! # Descriptor and expanded capacity of the same genuine site program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Public words and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem bankRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.publicNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.bankFields.prior pr.bankFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.bankFields,Subdivision.publicProgramData] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- The same flattened private program satisfies the descriptor and expanded budgets
on its genuine final route, from its public fields and its separate expanded load. -/
theorem flatPrivatePrograms_bankRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v ∧ (pr i v).program.expandedLoad ≤ (data i).payload v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) ex T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N ex current.bankFields.prior current.bankFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.publicNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_public_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).1) q
  have expanded : ∀ v, (current v).program.expandedLoad ≤ fields.payload v :=
    F.replayPrivatePrograms_expanded_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).2) q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := bankRecords_le N current flatFields ex (fun v => ⟨fit v,expanded v⟩) test
  have history := F.replayBankRecords_bound store C cert ex T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))


end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenBirthSection

/-! # Main birth section at the actual coded directory keys

The directory's static injection can assign an arbitrary binary key to each
physical row. The owner circuit emits that key directly, and the same field
pins still give the true main birth section in source order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S : Type} [Fintype S] {n s d w : ℕ} (seed : S ↪ Fin n) (code : Fin (siteCapacity e s n) ↪ Fin (2^d))
    {σ : Type*} [Fintype σ] (packet : Frame σ (S × Output e first × Fin w))

private noncomputable def codedLiteral (r : Row e first S) : Unit ⊕ Fin d → Bool
  | .inl _ => true
  | .inr b => (numberWords d).symm (code (slot e seed s r.1)) b

/-- Constant directory keys and direct wiring of the already compiled seed
packet words. The source packet frame is shared by all the output rows. -/
noncomputable def codedFrame : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d) :=
  let keys := (Frame.initial (id : σ → σ)).step fun r : Row e first S × (Unit ⊕ Fin d) =>
    .const (codedLiteral e first seed code r.1 r.2)
  parallelFrame keys packet

/-- A constant flag and fixed-width key for each native row. -/
theorem codedFrame_size : (codedFrame e first seed code packet).size ≤
    Fintype.card (Row e first S)*(1+d)+packet.size := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ))
    (fun r : Row e first S × (Unit ⊕ Fin d) => StatementCircuit.Expr.const (codedLiteral e first seed code r.1 r.2))
    1 (fun _ => le_rfl)
  simp only [Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,mul_one] at h
  unfold codedFrame
  rw [parallelFrame_size]
  exact Nat.add_le_add_right h _

private theorem coded_active (x : σ → Bool) (r : Row e first S) :
    (codedFrame e first seed code packet).eval x (.inl (r,.inl ())) = true := by
  simp [codedFrame,codedLiteral,StatementCircuit.Expr.eval]

/-- This row's enable and owner name are the actual ones in the physical directory. -/
theorem coded_owner (x : σ → Bool) (r : Row e first S) :
    owner ((codedFrame e first seed code packet).eval x) r = (code (slot e seed s r.1)).val := by
  simp [owner,codedFrame,codedLiteral,StatementCircuit.Expr.eval,value_encode]

private theorem coded_at (x : σ → Bool) (key : Fin (siteCapacity e s n)) :
    (schema e first S w).atSite ((codedFrame e first seed code packet).eval x) (code key).val =
      (schema e first S w).atSite ((frame (d := d) e first seed s packet).eval x) key.val := by
  have fit : siteCapacity e s n ≤ 2^d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code code.injective
  rw [Schema.atSite,Schema.atSite]
  apply List.filterMap_congr
  intro r _
  have h : (schema e first S w).read ((codedFrame e first seed code packet).eval x) r =
      (schema e first S w).read ((frame (d := d) e first seed s packet).eval x) r := by
    simp only [Schema.read,codedFrame,frame,parallelFrame_eval_inr]
  simp only [coded_active,active,coded_owner,owner_value e first seed s packet fit,true_and,Fin.val_inj,
    code.injective.eq_iff,h]

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (q : Counts e p bin perm) (oldSite : p.layout.Site ↪ Fin s) {ne np : ℕ}
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- The immutable seed packets form the exact main section on all real sewn
sites, with no live owner outside the directory's physical image. -/
theorem successor_section (x : σ → Bool)
    (words : ∀ a (z : Output e first), value (fun j => packet.eval x (a,z,j)) =
      (Packet.fieldList Packet.record (emitted e first (relativeRaw e p bin perm positive first q a edgeID portID)
        z.1))[z.2.val]?.getD 0) :
    (schema e first S w).Section ((codedFrame e first seed code packet).eval x)
      ((siteRows e p oldSite seed).trans (code.trans Fin.valEmbedding))
      (birthRows e p bin perm positive first q edgeID portID) := by
  have fit : siteCapacity e s n ≤ 2^d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code code.injective
  constructor
  · intro r _ _
    exact ⟨.inr ⟨r.1.1,r.1.2⟩,coded_owner e first seed code packet x r⟩
  · rintro (v|⟨a,v⟩)
    · exact (coded_at e first seed code packet x _).trans (at_old e first seed s packet fit x p oldSite v)
    · exact (coded_at e first seed code packet x _).trans
        (at_seed e first seed s packet fit x _ words a v)

section Compile

variable {k u C h : ℕ} (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- A single finite circuit, chosen before the geometry and histogram, realizes
the complete main section at the keys stored in the actual public field frame. -/
theorem exists_mainSection (hm : 0 < m) :
    ∃ f : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d),
      f.size ≤ Fintype.card (Row e first S)*(1+d) + (counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2))) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          (schema e first S w).Section (f.eval x) (site.trans (F.sites.trans Fin.valEmbedding))
            (birthRows e p bin perm positive first q edge portID) := by
  obtain ⟨packets,hsize,hword⟩ := exists_seedPackets e first hm seed F counts
  refine ⟨codedFrame e first seed F.sites packets,
    (codedFrame_size e first seed F.sites packets).trans (Nat.add_le_add_left hsize _),?_⟩
  intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hist prior payload M cap room
  exact successor_section e first seed F.sites packets p bin perm positive q oldSite edge portID x
    (hword p bin perm positive q oldSite oldEdge portID cell aux x rep hist prior payload M cap room)

end Compile

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end
