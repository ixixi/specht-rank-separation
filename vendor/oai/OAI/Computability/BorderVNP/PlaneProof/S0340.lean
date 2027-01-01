module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0330
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0291
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDenseReceipt

/-!
# The selected dense receipt and its saved physical successor on one circuit

A fixed Boolean circuit consumes the separate old pack rectangles and the
physical profile count guesses. Its chosen stage is fixed by the old wires
before any guessed count is read. On every accepted count tuple it produces
the full occupied public table of the actual saved dense successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- The common stage is chosen using only the physical child tables. It
works for every word tuple on those same tables. -/
def NodeReads {lev d copies V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ}
    (level : lev+1=d+2*src.word) (hk : 0<copies)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool)
    (f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
      (Result src.bins e d src.word copies V E seeds w)) : Prop :=
  let old := parallelName site
  let slot := parallelName row
  let physSeed := (seedLevel level).trans seed
  let hole := nextDummy e (raw child) slot (parallelDummy dummy) physSeed
  ∃ (L : Labels src.bins (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) src.word)
    (g : src.bins.DensePlacement child L ω slot m),
    let s := src.bins.densePlacedStep child L ω slot g
    src.bins.SampleDeviation child L ω hk src.motion ∧
    Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) ∧
    ∀ z : Words (Seed src.bins lev) e.count w → Bool,
      let y := f.eval (Sum.elim x z)
      (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
        (s.directory e old physSeed.toEmbedding hole hist).dense.Reads (src.bins.successorSites src.word e)
          (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) (y ∘ Sum.inl)

set_option maxHeartbeats 2100000 in
/-- Compile a complete measured combining node. All constants precede its
level, fan-in, name capacities, port type and count width. The same selected
dense receipt covers every accepted profile from this input. -/
theorem selectedReceipt_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0<P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d copies : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1=d+2*src.word) (hk : 0<copies) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ copies W ≤ w →
        copies*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        Nat.clog 2 (widthMultiplier e*(copies*W)+1) ≤ w →
        ∃ f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word copies V E seeds w),
          (∀ T l, copies*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+copies*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound copies V E w (Fintype.card Data) (Fintype.card src.bins.types) q
              (lev+1) src.word vol T +
              ((1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card src.bins.Bin)*(2*Fintype.card src.bins.Bin+1)+1) +
                seeds*((sitePattern (n := src.word) src.bins).bins+90*q*(d+2*src.word+1)) +
                (copies*V+copies*E+seeds+1)*F*l^s)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            NodeReads src level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,cost,C,p,F,s,hP,build⟩ := selectedOperands_frames src hm
  refine ⟨P₀,cut,cost,C,p,F,s,hP,?_⟩
  intro P bits lev d copies hd hr level hk hc Data instData V E seeds W w field seed vol q den fit run fitV hn hs he wfits
  obtain ⟨_,f,_,_,size,sem⟩ := build (P:=P) (bits:=bits) lev d copies hd hr level hk hc
    V E seeds W w field seed den fit run fitV hn hs he wfits
  refine ⟨f,size,?_⟩
  intro child site row dummy x good present ready cap
  obtain ⟨L,ω,g,dev,receipt,_,output⟩ := sem child site row dummy x good present ready cap
  exact ⟨L,ω,g,dev,receipt,output⟩

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySubdivisionCost

/-! # Sparse public cost of a whole physical epoch input boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening.PublicCapacity Cover.AddressCircuit StackFrame

/-- The complete gate bound for all geodesic subdivisions is linear in the number
of reserved site and cable rows, with polynomial dependence on level and public
word length. Both the catalog and subdivision length are fixed before the inputs. -/
theorem subdivision_work_le (q extra A a copies : ℕ) :
    ∃ C e : ℕ, ∀ (d w : ℕ) (s : Shape),
      1+copies*(300*(s.sites+2*s.edges+1)*
        (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
        1+(s.subdivide extra).sites*A*(d+2)^a+(s.subdivide extra).edges*(2+3*w)*8) ≤
      C*(s.sites+s.edges+1)*(d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^e := by
  let coeff := 600*(3+90*q)^3 + 1 + (2*extra+1)*A + (2*extra+1)*5*8
  let e := max 3 a
  refine ⟨1+copies*coeff,e,?_⟩
  intro d w s
  let N := s.sites+s.edges+1
  let W := d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3
  have hW : 1≤W := by dsimp [W]; omega
  have hd : d+2 ≤ W := by dsimp [W]; omega
  have hw : w ≤ W := by dsimp [W]; omega
  have hcl : Nat.clog 2 (s.sites+2*s.edges) ≤ W :=
    (Nat.clog_mono_right 2 (Nat.le_succ _)).trans (by dsimp [W]; omega)
  have hfield : Fintype.card (ProductSlots q (d+1)) = 90*q*(d+2) := by simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]; ring
  have hwires : Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1 ≤ (3+90*q)*W := by
    rw [hfield,Nat.add_mul]
    have h := Nat.mul_le_mul_left (90*q) hd
    omega
  have vol := s.subdivide_volume extra 0
  have hvol : (s.subdivide extra).sites+(s.subdivide extra).edges+1 ≤ (2*extra+1)*N := by
    simpa only [Shape.volume,N,Nat.add_zero] using vol
  have hn : 1 ≤ N := by dsimp [N]; omega
  have hsites : (s.subdivide extra).sites ≤ (2*extra+1)*N := by omega
  have hedges : (s.subdivide extra).edges ≤ (2*extra+1)*N := by omega
  have haddr : s.sites+2*s.edges+1 ≤ 2*N := by dsimp [N]; omega
  have hpow : W^3 ≤ W^e := Nat.pow_le_pow_right hW (le_max_left ..)
  have hpowa : (d+2)^a ≤ W^e := (Nat.pow_le_pow_left hd a).trans (Nat.pow_le_pow_right hW (le_max_right ..))
  have hlinear : W ≤ W^e := (Nat.le_self_pow (by dsimp [e]; omega) W)
  have hcost : 2+3*w ≤ 5*W^e := by omega
  have hrow : 1 ≤ N*W^e := Nat.mul_pos hn (Nat.pow_pos hW)
  have hjoin : 300*(s.sites+2*s.edges+1)*(Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 ≤
      600*(3+90*q)^3*N*W^e := by
    calc
      _ ≤ 300*(2*N)*(((3+90*q)*W)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ haddr) (Nat.pow_le_pow_left hwires 3)
      _ = 600*(3+90*q)^3*N*W^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have hsites' := Nat.mul_le_mul (Nat.mul_le_mul_right A hsites) hpowa
  have hedges' := Nat.mul_le_mul_right 8 (Nat.mul_le_mul hedges hcost)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hjoin hrow) hsites') hedges'
  calc
    _ ≤ N*W^e+copies*(600*(3+90*q)^3*N*W^e + N*W^e + ((2*extra+1)*N)*A*W^e + ((2*extra+1)*N)*(5*W^e)*8) :=
      Nat.add_le_add hrow (Nat.mul_le_mul_left copies hsum)
    _ = _ := by change _ = (1+copies*coeff)*N*W^e; dsimp [coeff]; ring

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySubdivisionReceipt

/-! # Installing the computed initial rows in the enriched physical history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q d j : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ} {P : Type} {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Transport the computed subdivision directory to the exact leaf state of the geometric
execution. The underlying sparse row numbering, dummy sites, and bit assignment agree. -/
theorem initial_reads (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (hp : init.pack=p) (hr : HEq init.routes r) {s : Shape} (row : Rows s p.layout)
    (dummy : Fin s.edges → p.layout.Site) {w : ℕ}
    (x : Fin (s.subdivide ⌈L/h⌉₊).edges ⊕ Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites
      (s.subdivide ⌈L/h⌉₊).edges w w → Bool)
    (read : (initialDirectory p r row dummy hh).Reads (SiteRoutes.startingSites (Cube D) L h)
      (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) x) :
    ∃ a : Directory z (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges,
      HEq a (initialDirectory p r row dummy hh) ∧ a.Reads (SiteRoutes.startingSites (Cube D) L h)
        (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (congrArg (·+1) level)) x := by
  subst d
  have h := eq_of_heq (actual_initial hh z init p r rfl hp hr)
  subst z
  exact ⟨_,HEq.rfl,read⟩

end PackedHistoryCircuit.RouteRows

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m q d : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (enum : Fin q ≃ Cube D) (levels : S.FitsLevels d) (leaves : S.HasLeaves d)
    {P : Type} {bits : P → ℕ} (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) {s : Shape}
    (rows : ∀ i, Rows s (input i).layout) (dummy : ∀ i, Fin s.edges → (input i).layout.Site)
    {w : ℕ} {Aux : Type*} (aux : Fin (S.fanIn^S.rounds) → Aux)

include leaves in
/-- The initial named states of the genuine enriched traversal hold exactly the computed
Boolean row vectors, their actual physical directories, and the supplied retained metadata.
The original input tensor, integral route, and potential witnesses are the ones used
by the uniform site calibration. -/
theorem named_leaves
    (words : Fin (S.fanIn^S.rounds) → Fin (s.subdivide ⌈S.budget/S.radius⌉₊).edges ⊕
      Raw (RouteRows.SiteFields D q (S.high d) S.budget S.radius) (s.subdivide ⌈S.budget/S.radius⌉₊).sites
        (s.subdivide ⌈S.budget/S.radius⌉₊).edges w w → Bool)
    (reads : ∀ i, (RouteRows.initialDirectory (input i) (route i) (rows i) (dummy i) S.radius_pos).Reads
      (SiteRoutes.startingSites (Cube D) S.budget S.radius)
      (segmentField enum (SiteRoutes.startingSites (Cube D) S.budget S.radius) (lev := S.high d) rfl) (words i)) :
    let sites := s.subdivide ⌈S.budget/S.radius⌉₊
    let data := RouteRows.SiteFields D q (S.high d) S.budget S.radius
    ∃ flat : Fin (S.fanIn^S.rounds) → NamedState D P bits K (S.level d 0) sites.sites sites.edges
        (Fin sites.edges ⊕ Raw data sites.sites sites.edges w w) Aux,
    ∃ init : ∀ i, InitialSites (flat i).placed S.budget S.radius_pos,
      ∀ i, (init i).pack=input i ∧ (init i).routes.potential S.weight=(route i).potential S.weight ∧
        HEq (init i).routes (route i) ∧ (flat i).words = words i ∧ (flat i).payload = aux i ∧
        Catalog.PlacedAt (S.source.catalog 0) S.radius (flat i).placed ∧
        HEq (flat i).names (RouteRows.initialDirectory (input i) (route i) (rows i) (dummy i) S.radius_pos) ∧
        (flat i).names.Reads (SiteRoutes.startingSites (Cube D) S.budget S.radius)
          (segmentField enum (SiteRoutes.startingSites (Cube D) S.budget S.radius)
            (congrArg (·+1) levels.1)) (words i) := by
  intro sites data
  obtain ⟨states,init,hp,hcost,hr⟩ := leaves input route
  choose dirs he hrds using fun i => RouteRows.initial_reads enum S.radius_pos (states i).val (init i)
    (input i) (route i) levels.1 (hp i) (hr i) (rows i) (dummy i) (words i) (reads i)
  let flat (i : Fin (S.fanIn^S.rounds)) : NamedState D P bits K (S.level d 0) sites.sites sites.edges
      (Fin sites.edges ⊕ Raw data sites.sites sites.edges w w) Aux :=
    ⟨(states i).val,dirs i,words i,aux i⟩
  exact ⟨flat,init,fun i => ⟨hp i,hcost i,hr i,rfl,rfl,(states i).property,he i,hrds i⟩⟩

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalEnriched

/-!
# Compiled terminal rounding on the complete stored state

The input directory may be part of an enriched state whose history includes
data beyond its placed tensor network. The motion computed on each such
histogram supplies both the calibrated physical output and the exact
flattened route rows used by the next epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.Adaptive Shortening.Catalog Epoch Epoch.Round Cover Crossing Terminal Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

variable {D m q : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {enum : Fin q ≃ Cube D} {d V E w : ℕ} {Data : Type} [Fintype Data]
    {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data}
    {f : Frame (Terminal.Input Data V E w)
      (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)}
    {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u}
    {view : S.GeometricView d P bits states} {F : S.EnrichedProgram d view}

/-- The public frame on the actual enriched terminal data chooses the common
motion for each complete histogram. The same enriched physical output meets
the calibrated potential and exact tensor bounds, and realizes every public
route row after flattening the exterior ports. -/
theorem RunsEnriched.withReturnedRows (runs : S.RunsEnriched.{u,v} d)
    (cert : S.TerminalFrame enum d V E w field f)
    (placed : ∀ z, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds z))
    (measure : ∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion)) (save : F.SaveNames)
    (flat : Fin (S.fanIn^S.rounds) → states 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (dir : ∀ i : F.Hist flat, Directory (F.terminal flat i) V E)
    (x : F.Hist flat → Terminal.Input Data V E w → Bool)
    (reads : ∀ i, (dir i).Reads (S.source.catalog S.rounds) field (x i)) :
    ∃ (σ : F.Hist flat → Cube D → Fin S.motions) (out : EnrichedOutput F flat initial σ),
      (∀ i, S.Minimizes (F.terminal flat i) (σ i)) ∧ ∀ i,
      (∀ τ, f.eval (x i) (.inl τ) = decide (τ=σ i)) ∧
      RouteRows.Ready enum (flattenPack S.rounds (F.terminal flat i).pack) (out.out i).routes.flatten
        (boundaryRows (dir i)).flatten (dir i).dummy (f.eval (x i) ∘ Sum.inr) := by
  choose σ hm flags row using fun i => cert (dir i) (x i) (reads i)
  obtain ⟨out⟩ := runs view F placed measure save flat initial σ hm
  refine ⟨σ,out,hm,fun i => ⟨flags i,?_⟩⟩
  exact ((row i).ready (out.out i).routes (out.origins i) (out.charges i) (out.first i)).flatten

/-- The public rows of a prescribed enriched execution at the ordinary
expansion ordinal, with all exterior attachments in row-major order. -/
theorem TerminalFrame.enrichedReturnedRows (cert : S.TerminalFrame enum d V E w field f)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : EnrichedExecution F input route)
    (j : Fin run.expansion.terms) (dir : Directory (F.terminal run.flat (run.enum j)) V E)
    (x : Terminal.Input Data V E w → Bool) (reads : dir.Reads (S.source.catalog S.rounds) field x)
    (selected : f.eval x (.inl (run.selected (run.enum j))) = true) :
    RouteRows.Ready enum (run.expansion.pack j) (run.expansion.routes j)
      (boundaryRows dir).flatten dir.dummy (f.eval x ∘ Sum.inr) := by
  obtain ⟨σ,_,flags,row⟩ := cert dir x reads
  have heq : run.selected (run.enum j) = σ := of_decide_eq_true ((flags _).symm.trans selected)
  subst σ
  exact (row.ready (run.output.out (run.enum j)).routes (run.output.origins (run.enum j))
    (run.output.charges (run.enum j)) (run.output.first (run.enum j))).flatten

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomBoxBits

/-! # The transmitted private bit string of an original grid site

The box body uses the actual scalar encoding consumed by the packet decoder.
All truth tables have bounded arity. All lane numbers are relative to one
copy, so neither the body nor the stored sidecar repeats with the bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0212 (scalar_records_le)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0187 (small_list factor_fields)

/-- Public bit reservation for one box whose factor count and relative stride
are both at most the indicated capacity. -/
def bodyBudget (capacity : ℕ) : ℕ := (1+19*capacity)*(2*(max 8 capacity).size+2)

private theorem truth_words {ws : List ℕ} {rs : List Bool} (h : (Factor.truth ws rs).TableBound 8) :
    (Packet.factor (.truth ws rs)).length ≤ 19 := by
  obtain ⟨hw,hr⟩ := h
  simp [Packet.factor,Packet.vector]
  omega

private theorem body_words (fs : List Factor) (h : ∀ f ∈ fs,(Packet.factor f).length ≤ 19) :
    (Packet.fieldList Packet.factor fs).length ≤ 1+19*fs.length := by
  have hh : (fs.flatMap Packet.factor).length ≤ 19*fs.length := by
    induction fs with
    | nil => simp
    | cons f fs ih =>
      have hf := h f List.mem_cons_self
      have ht := ih fun a ha => h a (.tail _ ha)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  simp only [Packet.fieldList,List.length_cons]
  omega

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "rows₀" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport
local notation "sites" => Fintype.card {u : N.Site // cell u = v}


/-- Bound every actual key, table length, and scalar of the immutable one-copy
directory. The formerly weighted source tag is serialized in the sidecar. -/
theorem stored_factorFields (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    : ∀ f ∈ box, Packet.FactorFields f (max 8 sz) := by
  have within := stored_within N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf hr
  have tables := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules 0 capFine capReport degree
  intro f hm
  obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v rules capFine capReport f hm
  have ht : (Factor.truth ws rs).TableBound 8 := tables box List.mem_cons_self _ hm
  have reads : ∀ k ∈ ws, k < sz := within (.truth ws rs) hm
  refine ⟨⟨⟨ht.1.trans (le_max_left ..),ht.2.trans (le_max_left ..)⟩,?_⟩,trivial⟩
  exact fun k hk => (reads k hk).le.trans (le_max_right ..)

/-- The true framed private body fits any public reservation derived from the
fine-site capacity plus the private per-copy stride. -/
theorem stored_body_bits (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (capacity : ℕ) (room : sites+sz ≤ capacity) :
    (Packet.Source.boxBody box).length ≤ bodyBudget capacity := by
  have hlen := (stored_length_le N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf).trans room
  have htbl := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules 0 capFine capReport degree
  have hw := body_words box (fun f h => by
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
      portID channelID groupID v rules capFine capReport f h
    exact truth_words (htbl box List.mem_cons_self _ h))
  have hfactors := stored_factorFields N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v rules capFine capReport hf hr degree
  have fields := small_list (U := max 8 capacity) Packet.factor box (hlen.trans (le_max_right ..))
    (fun f hm i hi => by
      have hh := factor_fields f (hfactors f hm) i hi
      have hsz : sz ≤ capacity := (Nat.le_add_left _ _).trans room
      omega)
  apply (scalar_records_le (Packet.fieldList Packet.factor box) (L := (max 8 capacity).size)
    (fun i hi => Nat.size_le_size (by have h := fields i hi; omega))).trans
  exact Nat.mul_le_mul_right _ (hw.trans (by omega))

/-- The actual site string with one fixed-width three-field sidecar entry per
weighted original factor has the promised width, independently of copy count. -/
theorem stored_description_bits (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (header capacity : ℕ) (room : sites+sz ≤ capacity) :
    header+(Packet.Source.boxBody box).length+
      (TallySidecar.bits header (positions (capFine+incoming G v) rows₀)).length ≤
      header+bodyBudget capacity+header*(1+3*capReport) :=
  TallySidecar.description_cap header (bodyBudget capacity) capReport _ _
    (stored_body_bits N cell position pack width owner lane aligned siteID edgeID portID channelID
      groupID v rules capFine capReport hf hr degree capacity room)
    (by simpa only [positions_length] using hr)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedBirthMass

/-!
# Charging a complete private birth box and its public names separately

The public bank contains the box reference and its cable and port ties.
The expanded account also covers the immutable private table, its sweep
syntax and the actual repeat visits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0212 (boxes_words_le)

/-- Separating the public rows from the private table and sweep mass keeps
every word and syntax node of the actual site program in the expanded count. -/
theorem Site.static_le_masses (s : Site) :
    s.staticNodes ≤ s.publicNodes + 6*Packet.storedMass s.directory + s.directory.boxMass + 1 := by
  have h := boxes_words_le s.boxes
  unfold staticNodes publicNodes
  simp only [Packet.fieldList,List.length_cons,Packet.storedMass,Site.directory,
    Directory.tableNodes,Directory.boxMass,sweepMass] at *
  change _ ≤ _ at h
  change _ ≤ _ + (Directory.blockNodes s.directory.blocks+1) + 1
  dsimp only [Site.directory]
  omega

end Packing.Inherited

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s" => bornWith N edges ports v copies capFine stride box

/-- Actual public words, guards and opaque box name are bounded solely by
the number of grouped incidences, independent of the private table and stride. -/
theorem bornWith_publicNodes : (s).publicNodes ≤ 1036*(1+Fintype.card (Row N v)) := by
  have hc : (s).rows.length = 1+Fintype.card (Row N v) := by
    simp [Site.rows,bornWith,ties_length,Nat.add_comm]
  have hf : ((s).rows.flatMap Packet.record).length ≤ 9*(s).rows.length := by
    have words (z : Record) (hz : z ∈ (s).rows) : (Packet.record z).length ≤ 9 := by
      simp only [Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
        List.append_nil,List.singleton_append,List.mem_cons] at hz
      rcases hz with rfl | hz
      · change 5 ≤ 9; decide
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
        rfl
    have aux (rs : List Record) (h : ∀ z ∈ rs, (Packet.record z).length ≤ 9) :
        (rs.flatMap Packet.record).length ≤ 9*rs.length := by
      induction rs with
      | nil => simp
      | cons r rs ih =>
        have hh := h r List.mem_cons_self
        have ht := ih fun u hu => h u (.tail _ hu)
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]; omega
    exact aux _ words
  have hm := bornWith_recordMass N edges ports v copies capFine stride box
  change Directory.recordNodes (s).rows + 1 = _ at hm
  change ((s).rows.flatMap Packet.record).length+1+Directory.recordNodes (s).rows+1 ≤ _
  omega

/-- The actual repeated work slab and expanded factor visits are both
bounded by the common capacity for the fine sites and the copy stride. -/
theorem bornWith_expandedLoad (cap : ℕ) (hstride : stride ≤ cap) (hbox : box.length ≤ cap) :
    (s).expandedLoad ≤ copies*(2*cap) := by
  unfold Site.expandedLoad
  rw [bornWith_visits]
  change copies*stride + copies*box.length ≤ _
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  omega

/-- The one-copy static interpreter cost uses only public incidence rows and
the genuine trivalent factor table and sweep bounds. -/
theorem bornWith_static_charge (cap : ℕ)
    (stored : Packet.storedMass (s).directory ≤ 1+81*cap)
    (sweep : (s).directory.boxMass ≤ 5+810001*cap) :
    (s).staticNodes ≤ 1036*(1+Fintype.card (Row N v)) + 12 + 810487*cap := by
  have h := (s).static_le_masses
  have hp := bornWith_publicNodes N edges ports v copies capFine stride box
  omega

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedCellRecords

/-!
# Physical local records on each original wired grid tile

The regular directed neighbor layout has one source and one destination per
direction at every tile. The repeated bottom bundle has one grouped input
port at that tile, with one copy-sliced word shared by all repeated teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement
open Shortening Finset Diagonal.ExternalSew Inherited InheritedBank
open scoped Classical

variable {R r t pins link inner n D : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (q depth : ℕ)
    (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The actual repeated, grouped input network on which the bottom private
box and all subsequent physical bounds are installed. -/
noncomputable abbrev seedBundle (copies : ℕ) :=
  (wiredGrid G q depth order position).groupedRepeat
    (fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth) order copies

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedCellDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
variable (copies : ℕ)
local notation "N" => seedBundle G q depth order position copies
local notation "H" => seedChannelWidth n r q depth
local notation "g" => GridHosts.inputBlockWidth r n q depth
local notation "J" => Direction q

private theorem src_sum (c : Fin q → Deck (depth+2)) (z : ℕ) :
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1 = c then z else 0) = Fintype.card J*z := by
  rw [Fintype.sum_prod_type_right]; simp

private theorem dst_sum (c : Fin q → Deck (depth+2)) (z : ℕ) :
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1*step q (depth+2) e.2 = c then z else 0) =
      Fintype.card J*z := by
  have one (j : J) : (∑ x : Fin q → Deck (depth+2), if x*step q (depth+2) j = c then z else 0) = z := by
    calc
      _ = ∑ x : Fin q → Deck (depth+2), if x = c then z else 0 := Equiv.sum_comp (Equiv.mulRight _) _
      _ = z := by simp
  rw [Fintype.sum_prod_type_right]; simp [one]

private theorem attach_sum (c : Fin q → Deck (depth+2)) (z : ℕ) :
    (∑ i : Fin (GridHosts.tileCount q depth), if order i = c then z else 0) = z := by
  calc
    _ = ∑ v : Fin q → Deck (depth+2), if v=c then z else 0 := Equiv.sum_comp order _
    _ = _ := by simp

/-- Exact source, target, port and box charges, including self-loops and all
zero-filled unused public channels. -/
theorem seed_localRecords (ex : Bool) (prior payload : (N).Site → ℕ) (c : Fin q → Deck (depth+2)) :
    localRecords N ex prior payload (fun v => v=c) =
      boxCost ex (prior c) (payload c) + 2*Fintype.card J*recordCost ex (copies*H) + recordCost ex (copies*g) := by
  let W := recordCost ex (copies*H)
  let Z := recordCost ex (copies*g)
  unfold localRecords testedWidth
  change (∑ v : Fin q → Deck (depth+2), if v=c then boxCost ex (prior v) (payload v) else 0) +
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1=c then W else 0) +
    (∑ e : (Fin q → Deck (depth+2)) × J, if e.1*step q (depth+2) e.2 = c then W else 0) +
    (∑ i : Fin (GridHosts.tileCount q depth), if order i = c then Z else 0) = _
  rw [src_sum,dst_sum,attach_sum]
  simp only [sum_ite_eq',mem_univ,ite_true,W,Z]
  ring

/-- There are at most two distinct channel records per direction and one
external group. This includes all live records of a one-copy birth box. -/
theorem seed_row_count (c : Fin q → Deck (depth+2)) : Fintype.card (BottomRepeat.Row N c) ≤ 2*Fintype.card J+1 := by
  have hi : Fintype.card (Incident N c) ≤ 2*Fintype.card J := by
    let f (e : (N).Edge) := if (N).src e = c ∨ (N).dst e = c then 1 else 0
    have he : Fintype.card (Incident N c) = ∑ e, f e := by
      rw [← Finset.sum_filter]
      simp [Fintype.card_subtype]
    rw [he]
    have h (e : (N).Edge) : f e ≤ (if (N).src e=c then 1 else 0)+(if (N).dst e=c then 1 else 0) := by
      have split_or (a b : Prop) [Decidable a] [Decidable b] :
          (if a ∨ b then 1 else 0) ≤ (if a then 1 else 0)+(if b then 1 else 0) := by
        by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb]
      exact split_or _ _
    have hs := sum_le_sum (s := univ) (fun e _ => h e)
    rw [sum_add_distrib] at hs
    change _ ≤ (∑ e : (Fin q → Deck (depth+2)) × J, if e.1=c then 1 else 0) +
      (∑ e : (Fin q → Deck (depth+2)) × J, if e.1*step q (depth+2) e.2=c then 1 else 0) at hs
    rw [src_sum q depth c 1,dst_sum q depth c 1] at hs; omega
  have ha : Fintype.card (Attached N c) = 1 := by
    let eqv : Attached N c ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨by
      intro x y _
      apply Subtype.ext
      exact order.injective (x.property.trans y.property.symm), fun _ => ⟨⟨order.symm c,order.apply_symm_apply _⟩,rfl⟩⟩
    exact (Fintype.card_congr eqv).trans Fintype.card_unique
  rw [show Fintype.card (BottomRepeat.Row N c) = Fintype.card (Incident N c)+Fintype.card (Attached N c) from Fintype.card_sum,ha]
  omega

/-- The true one-copy bank's incoming bits, with a self-loop counted once.
The same bound multiplied by the copy count applies to any repeated grid. -/
theorem seed_incoming (c : Fin q → Deck (depth+2)) :
    incoming N c ≤ copies*(2*Fintype.card J*H+g) := by
  have hr := seed_row_count G q depth order position copies c
  let t := order.symm c
  have ha : Fintype.card (Attached N c) = 1 := by
    let eqv : Attached N c ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨by
      intro x y _
      apply Subtype.ext
      exact order.injective (x.property.trans y.property.symm), fun _ => ⟨⟨t,order.apply_symm_apply _⟩,rfl⟩⟩
    exact (Fintype.card_congr eqv).trans Fintype.card_unique
  rw [show Fintype.card (BottomRepeat.Row N c) = Fintype.card (Incident N c)+Fintype.card (Attached N c) from Fintype.card_sum,ha] at hr
  have hi : Fintype.card (Incident N c) ≤ 2*Fintype.card J := by omega
  apply (incoming_eq_widths (N) c).le.trans
  change (∑ _ : Incident N c, copies*H) + (∑ _ : Attached N c, copies*g) ≤ _
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,ha,one_mul]
  calc
    _ ≤ 2*Fintype.card J*(copies*H) + copies*g := Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _
    _ = _ := by ring

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridSidecar

/-! # Actual physical sidecar ordinals enumerate the owned exponent slots once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Diagonal.CellEntries TallySidecar

/-- A fixed ordered list with distinct keys and the exact image of a set of
owned source slots indexes those slots bijectively. -/
noncomputable def ordinalEquiv {S K : Type} (ps : List Position) (key : Position → K)
    (name : S ↪ K) (unique : (ps.map key).Nodup)
    (live : ∀ k, k ∈ ps.map key ↔ ∃ s, name s = k) : Fin ps.length ≃ S := by
  have h (i : Fin ps.length) : ∃ s, name s = key (ps.get i) :=
    (live _).mp (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)
  let f (i : Fin ps.length) := (h i).choose
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    have hk : key (ps.get i) = key (ps.get j) :=
      (h i).choose_spec.symm.trans ((congrArg name hij).trans (h j).choose_spec)
    have ht : Function.Injective (ps.map key).get := List.nodup_iff_injective_get.mp unique
    have he := ht (a₁ := ⟨i.val,by simp⟩) (a₂ := ⟨j.val,by simp⟩) (by
      simpa only [List.get_eq_getElem,List.getElem_map] using hk)
    exact Fin.ext (congrArg (@Fin.val (ps.map key).length) he)
  · intro s
    obtain ⟨p,hp,hps⟩ := List.mem_map.mp ((live (name s)).mpr ⟨s,rfl⟩)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
    exact ⟨i,name.injective ((h i).choose_spec.trans ((congrArg key hi).trans hps))⟩

/-- Decoding each live row recovers exactly its recorded source key. -/
theorem ordinalEquiv_key {S K : Type} (ps : List Position) (key : Position → K) (name : S ↪ K)
    (unique : (ps.map key).Nodup) (live : ∀ k, k ∈ ps.map key ↔ ∃ s, name s = k) (i : Fin ps.length) :
    name (ordinalEquiv ps key name unique live i) = key (ps.get i) :=
  ((live _).mp (List.mem_map.mpr ⟨_,List.get_mem ps i,rfl⟩)).choose_spec

/-- The staged relative address of position i is its compact ordinal plus the
fixed report suffix start. -/
theorem position_lane (next : ℕ) (fs : List CellSparse.Factor) (i : Fin (positions next fs).length) :
    ((positions next fs).get i).stagedReportRel = next+i.val := by
  have h := congrArg (fun xs : List ℕ => xs[i.val]?) (positions_ranks next fs)
  have h1 : i.val < ((positions next fs).map Position.stagedReportRel).length := by simpa using i.isLt
  have h2 : i.val < (List.range' next (count fs)).length := by simpa using i.isLt
  simpa only [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,List.getElem_map,List.getElem_range',
    Nat.one_mul,Option.some.injEq,List.get_eq_getElem] using h

end Packing.BottomReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The stored source name and exponent bit place, in the same order as the
formal weighted input of the actual parse verifier. -/
def sidecarReport (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) (j : WeightSites n g r d) : Port :=
  sourceTag (code j.1) j.2.val

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (c : Fin q → Deck (depth+2)) (next : ℕ)

/-- Real named exponent slots whose verifier vertices were assigned to this cell. -/
abbrev OwnedSlot := {j : WeightSites n g r d // cell position W.route (W.routedPowerSite position j) = c}

/-- Positions in the actual sidecar emitted from the ordered sparse bottom factors. -/
noncomputable abbrev sidecarPositions :=
  positions next (factors (W.routedFine position) (cell position W.route) c siteID edgeID portID
    (fun v => W.routedRules position (sidecarReport code) v.val))

private abbrev labelKey (p : Position) := (p.parameter,p.place)

private def ownedKey : W.OwnedSlot position c ↪ ℕ × ℕ where
  toFun j := (code j.val.1,j.val.2.val)
  inj' := by intro i j he; exact Subtype.ext (Prod.ext (code.injective (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))

private theorem sidecarKeys :
    (W.sidecarPositions position code siteID edgeID portID c next).map labelKey =
      (siteList (W.routedFine position) (cell position W.route) c siteID).filterMap
        (fun v => (ruleTag (W.routedRules position (sidecarReport code) v.val)).map (fun p => (p.base,p.copyStride))) :=
  (grid_labels (W.routedFine position) (cell position W.route) c siteID edgeID portID
    (fun v => W.routedRules position (sidecarReport code) v.val) next).trans List.map_filterMap

private theorem rule_key (v : (W.routedFine position).Site) (k : ℕ × ℕ) :
    (ruleTag (W.routedRules position (sidecarReport code) v)).map (fun p => (p.base,p.copyStride)) = some k ↔
      ∃ j, W.routedPowerSite position j = v ∧ (code j.1,j.2.val) = k := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨p,hp,hk⟩
    obtain ⟨j,hv,rfl⟩ := (W.routed_ruleTag_iff position (sidecarReport code) v p).mp hp
    exact ⟨j,hv,hk⟩
  · rintro ⟨j,hv,rfl⟩
    exact ⟨sidecarReport code j,(W.routed_ruleTag_iff position (sidecarReport code) v _).mpr ⟨j,hv,rfl⟩,rfl⟩

private theorem keyProperties :
    ((W.sidecarPositions position code siteID edgeID portID c next).map labelKey).Nodup ∧
      ∀ k, k ∈ (W.sidecarPositions position code siteID edgeID portID c next).map labelKey ↔
        ∃ j : W.OwnedSlot position c, W.ownedKey position code c j = k := by
  rw [sidecarKeys]
  constructor
  · apply List.Nodup.filterMap
    · intro i j key hi hj
      obtain ⟨s,hs,hsk⟩ := (W.rule_key position code i.val key).mp hi
      obtain ⟨u,hu,huk⟩ := (W.rule_key position code j.val key).mp hj
      have eq : s = u := Prod.ext (code.injective (congrArg Prod.fst (hsk.trans huk.symm)))
        (Fin.ext (congrArg Prod.snd (hsk.trans huk.symm)))
      exact Subtype.ext (hs.symm.trans ((congrArg (W.routedPowerSite position) eq).trans hu))
    · unfold siteList
      apply List.nodup_ofFn_ofInjective
      exact Equiv.injective _
  · intro key
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨v,_,hv⟩
      obtain ⟨j,hj,hk⟩ := (W.rule_key position code v.val key).mp hv
      exact ⟨⟨j,(congrArg (cell position W.route) hj).trans v.property⟩,hk⟩
    · rintro ⟨j,hk⟩
      let v := (⟨W.routedPowerSite position j.val,j.property⟩ : {v // cell position W.route v = c})
      exact ⟨v,mem_siteList ..,(W.rule_key position code v.val key).mpr ⟨j.val,rfl,hk⟩⟩

/-- Bijective decoding of the actual one-copy sidecar's ordinal, retaining the
true physical cell and identifying the named formal power slot. -/
noncomputable def sidecarEquiv :
    Fin (W.sidecarPositions position code siteID edgeID portID c next).length ≃ W.OwnedSlot position c :=
  let properties := W.keyProperties position code siteID edgeID portID c next
  ordinalEquiv _ labelKey (W.ownedKey position code c) properties.1 properties.2

/-- Parameter, bit place, and staged report lane of the actual indexed sidecar row. -/
theorem sidecarEquiv_fields (i : Fin (W.sidecarPositions position code siteID edgeID portID c next).length) :
    let j := W.sidecarEquiv position code siteID edgeID portID c next i
    let p := (W.sidecarPositions position code siteID edgeID portID c next).get i
    p.parameter = code j.val.1 ∧ p.place = j.val.2.val ∧ p.stagedReportRel = next+i.val := by
  intro j p
  have hh := ordinalEquiv_key _ labelKey (W.ownedKey position code c)
    (W.keyProperties position code siteID edgeID portID c next).1 (W.keyProperties position code siteID edgeID portID c next).2 i
  exact ⟨(congrArg Prod.fst hh).symm,(congrArg Prod.snd hh).symm,position_lane next _ i⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryGeometryBranch

/-! # Native profile acceptance and output for each actual outer pack history

The bounded-state verifier checks the original dependent history index on its reachable
subsystem. The copied word is a bijective code for that index. For this word the native pin
and geometry prefix has exactly one path per substituted-index guess, and its outputs are
computed from a representation of the original terminal pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots JointHeader GeometryAdvice
open VerifierNetwork DiagonalResidueRAM Packing Shortening.Adaptive

/-- Accepted chronological paths and their precise physical geometry outputs. -/
structure ProfilePaths {w o : ℕ} (body : Code) (k : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (mem : Memory w) (ok : Prop) (time dest : ℕ) (words : Fin o → ℕ)
    (resident : (Fin k → Bool) → Memory w → Prop := fun _ _ => True) : Prop where
  /-- All malformed words reject, and all valid words have a returning execution. -/
  passes : Nonempty (Returns body pub mac bank mem) ↔ ok
  /-- For a valid word all histories are indexed by their actual fresh private pin bits. -/
  outputs : ok → ∃ E : (Fin k → Bool) ≃ Returns body pub mac bank mem, ∀ g,
    (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ time ∧
    signedWeight (E g).val.1 = 1 ∧ ∀ i, readings (E g).val.2.2 (dest+i.val) = words i

  /-- The actual terminal memory has the specified resident data for the very same private choice. -/
  memory (z : Returns body pub mac bank mem) (g : Fin k → Bool) :
    z.val.1.flatMap TeamRAM.Event.choices = List.ofFn g → resident g z.val.2.2

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- Apply the concrete pin preparation, true joint-input reads and fixed native geometry
table to the actual copied profile word. -/
theorem profile_paths {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := geometryTable history order fit emit x
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks t.size reserve o b w)
      (Allocation.dest fresh reserve t.size o b) (emittedWords history order fit emit x word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro t ok alloc ci cf ch width loops
  obtain ⟨pins,pinMem,run⟩ := pin_geometry_runs history order fit emit x P f A rp pub mac bank m word declarations tally extra
    claims post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops
  obtain ⟨accept,paths⟩ := pinGeometry_paths pins ok fresh (Allocation.dest fresh reserve t.size o b)
    (pinSetup.slots+17*L.count+1) (GeometryAdviceRate.ticks t.size reserve o b w)
    (emittedWords history order fit emit x word) run
  refine ⟨accept,fun valid => ?_,fun z g zg => ?_⟩
  · obtain ⟨E,hE⟩ := paths valid
    exact ⟨E,fun g => ⟨(hE g).1,(hE g).2.1,(hE g).2.2.1,(hE g).2.2.2.1⟩⟩
  · obtain ⟨E,hE⟩ := paths (accept.mp ⟨z⟩)
    obtain ⟨b,rfl⟩ := E.surjective z
    obtain rfl : b = g := List.ofFn_injective ((hE b).1.symm.trans zg)
    exact fun i hi => ((hE b).2.2.2.2 i hi).trans (congrFun (pinMem b) i)

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- Genuine physical pack histories are exactly the public words on which the native table
returns. Its written rows are evaluated on a state representing that history's true pack
and integral routes. The correspondence separates choices even when two final packs agree. -/
theorem bounded_history_paths (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
    (good : ∀ j, A j → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {a // good 0 a}) (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A W) (steps : Steps K T W G) (correct : LocalCorrect C (fun j z a => rep j z a.val) steps)
    (bottom : Frame σ (W 0)) (x : σ → Bool) (base : rep 0 (bottom.eval x) leaf.val)
    (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b))
    (body : Code) (k : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (time dest : ℕ) (word : Fin reserve → Bool) {resident : (Fin k → Bool) → Memory w → Prop} :
    let f := compile steps T le_rfl (repeatLeaf K bottom T)
    let ord := broadcastOrder K width order T
    let ok := validProfile ord fit (fun g => f.eval (Sum.elim x g) (.inr ()) = true) word
    let checked := acceptedOuterBounded epoch good closed leaf C rep steps correct bottom x base
    let E := acceptedBroadcastOfEquiv ord fit _ checked
    ProfilePaths body k pub mac bank mem ok time dest (emittedWords f ord fit emit x word) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (E q).val = word) ∧
    ∀ q, (E q).val = word → ∃ z : W T → Bool, rep T z ((packHistory leaf.val epoch T).term q) ∧
      ∃ R : (Fin k → Bool) ≃ Returns body pub mac bank mem, ∀ g,
        (R g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (R g).val.1 ≤ time ∧
        signedWeight (R g).val.1 = 1 ∧ ∀ i : Fin o, readings (R g).val.2.2 (dest+i.val) =
          ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x word) z) (i,j)) := by
  intro f ord ok checked E paths
  have iffWord : ok ↔ ∃! q, (E q).val = word := by
    constructor
    · intro h
      let q := E.symm ⟨word,h⟩
      have eq := congrArg Subtype.val (E.apply_symm_apply ⟨word,h⟩)
      exact ⟨q,eq,fun r hr => E.injective (Subtype.ext (hr.trans eq.symm))⟩
    · rintro ⟨q,h,_⟩
      dsimp only [ok]; rw [← h]; exact (E q).property
  refine ⟨paths.passes.trans iffWord,fun q eq => ?_⟩
  let y := readProfile ord fit word
  let z := output steps T le_rfl (repeatLeaf K bottom T) x y
  have rd : y = (checked q).val := by
    change readProfile ord fit word = _
    rw [← eq]
    exact readProfile_of_broadcast ord fit _ checked q
  have state : rep T z ((packHistory leaf.val epoch T).term q) := by
    dsimp only [z]; rw [rd]; exact acceptedOuterBounded_state epoch good closed leaf C rep steps correct bottom x base q
  have pass : ok := by dsimp only [ok]; rw [← eq]; exact (E q).property
  exact ⟨z,state,paths.outputs pass⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
