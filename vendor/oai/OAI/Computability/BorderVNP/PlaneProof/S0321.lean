module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0237
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0312
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0199
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.VPVNP.VerifierMachineSplice
public import OAI.Computability.BorderVNP.PlaneProof.S0313

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDenseOperands

/-! # The selected numeric source operands on the previous physical child rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Crossing Cover Epoch Packing DirectoryCircuit PublicPopulation StaticRows PublicParallel
open BorderVNP.PackedHistoryCircuit.Normalized VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

/-- Fixed bin code width on the actual congruence level, prior to any choice of
field table, geometric motion or histogram. -/
noncomputable def operandBits (D : ℕ) (B : Type) [Fintype B] (lev : ℕ) : ℕ :=
  Nat.clog 2 (Fintype.card B) + Cover.AddressCircuit.keyWidth (Fintype.card (Cube D)) (lev+1)

/-- The old-only numeric table of the actual selector. The public bin alphabet,
permutation and every live wire position are fixed before evaluating it. -/
structure Operands (Input A : Type) [Fintype Input] (D rows w : ℕ) where
  /-- Physical pins of the intermediate shared table. -/
  Pin : Type
  /-- Enumeration of the intermediate wires in the finite circuit. -/
  finite : Fintype Pin
  /-- Number of bits in each moved seed address. -/
  keyBits : ℕ
  /-- Compiled numeric stage on the old child words, before guessing a profile. -/
  frame : @Frame Input Pin _ finite
  /-- Active bit, moved seed key and full width at every physical cable row. -/
  pop : PublicPopulation.Pins (Fin rows) Pin keyBits w
  /-- Original occupancy, signed direction and both old endpoint pointers. -/
  col : Columns Pin rows D w
  /-- The encoded address of each absolute tile and relative bin. -/
  code : A ↪ Fin (2^keyBits)
  /-- The public permutation that pairs bins across each geometric direction. -/
  perm : Fin D → Equiv.Perm A

attribute [instance] Operands.finite

variable {Input B : Type} [Fintype Input] [Fintype B]
    {D m lev prior copies V rows seeds w : ℕ} [NeZero D] {K : Type*} [Field K]
    {P : Type} {bits : P → ℕ} {child : Fin copies → PlacedPack D P bits K (Cube D) prior}

local notation "A" => (Cube D → Deck (lev+1)) × B

/-- The observed population, width, row occupancy, endpoint pointers and
orientation of exactly the installed stage, with its own fixed seed numbering.
Vacant rows carry the certified padding pointers for the same output directory. -/
def Operands.OnStage (O : Operands Input A D rows w) (e : PaidIdentity K D m) (s : Stage m B lev child)
    (old : (raw child).layout.Site ↪ Fin V) (slot : (raw child).layout.Edge ↪ Fin rows)
    (seed : A ≃ Fin seeds) (x : Input → Bool) : Prop :=
  s.perm = O.perm ∧ ∃ dummy : Fin (edgeCapacity e rows seeds) → SiteShape e (densePack (raw child) slot) A,
    Ready e O.pop O.col O.code seed (raw child) s.bin s.positive old slot dummy (O.frame.eval x)

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySubdivisionFrame

/-! # A complete public Boolean subdivision of the actual site-routed input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private def arrange {Y : Type*} {V E w : ℕ} :
    Fin E ⊕ Raw Y V E w w → (Fin V × Y) ⊕ (Fin E × CableBit w)
  | .inl i => .inr (i,.inl true)
  | .inr (.inl i) => .inr (i,.inl false)
  | .inr (.inr (.inl v)) => .inl v
  | .inr (.inr (.inr (i,b))) => .inr (i,.inr b)

/-- Chart and coordinate pins at the initial subdivision level. -/
noncomputable abbrev SiteFields (D q d : ℕ) (L h : ℝ) :=
  ProductSlots q (d+1) ⊕ ↥(SiteRoutes.startingSites (Cube D) L h)

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

set_option maxHeartbeats 1400000 in
/-- The first physical frame of a shortening epoch reconstructs the true equality
subdivision, including every live and padded endpoint, every cable width, the charge
mask, all finite relative chart labels and the modular coordinates of each site. -/
theorem subdivision_frame (hh : 0 < h) :
    ∃ C e : ℕ, ∀ (d : ℕ) (s : Shape) (w : ℕ), (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w →
      ∃ f : Frame (Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w)
          (Fin (s.subdivide ⌈L/h⌉₊).edges ⊕ Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges w w),
        f.size ≤ 300*(s.sites+2*s.edges+1)*(Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
          1 + (s.subdivide ⌈L/h⌉₊).sites*C*(d+2)^e + (s.subdivide ⌈L/h⌉₊).edges*(2+3*w)*8 ∧
        ∀ {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (p : Pack D P bits K)
          (r : SiteRoutes p (Cube D) d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) (x : Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w → Bool),
          Ready enum p r row dummy x →
          let init := r.initialPlacedPack hh
          let placed := row.siteRoutes r h
          SegmentReady (SiteRoutes.startingSites (Cube D) L h) init.pack.layout placed.site placed.edge (stripeDummy p r row dummy) init.site
            (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) init.charged (f.eval x ∘ Sum.inr) ∧
          ∀ i, f.eval x (.inl i) = true ↔ i ∈ Set.range placed.edge := by
  let S := SiteRoutes.startingSites (Cube D) L h
  let extra := ⌈L/h⌉₊
  obtain ⟨C,e,sites⟩ := subdivision_sites (L := L) enum hh
  refine ⟨C,e,?_⟩
  intro d s w fit
  let next := s.subdivide extra
  let B := SiteFields D q d L h
  let move := allowedMoves (Cube D) L
  have hf : s.sites ≤ 2^w := (Nat.le_add_right s.sites (extra*s.edges)).trans fit
  obtain ⟨sf,hs,ev⟩ := sites d s w hf
  let cf := cableFrame move q (d+1) s.sites s.edges w extra
  let f := (parallelFrame sf cf).select (arrange (Y := B))
  refine ⟨f,?_,?_⟩
  · have hj := endpoints_size q (d+1) s.sites s.edges w move hf
    have hc := cableFrame_size move q (d+1) s.sites s.edges w extra
    have sz : f.size = sf.size + cf.size := by simp [f]
    exact sz.le.trans (Nat.add_le_add (hs.trans (Nat.add_le_add_right (Nat.add_le_add_right hj 1) _)) hc)
  · intro P K _ bits p r row dummy x ready init placed
    have flag (i : Fin next.edges) (side : Bool) :
        f.eval x (if side then .inl i else .inr (.inl i)) = cf.eval x (i,.inl side) := by
      cases side <;> simp [f,arrange]
    have col (i : Fin next.edges) (b : Fin w ⊕ Bool × Fin w) :
        f.eval x (.inr (.inr (.inr (i,b)))) = cf.eval x (i,.inr b) := by simp [f,arrange]
    have addr (i : Fin next.edges) (side : Bool) :
        address ((f.eval x ∘ Sum.inr) ∘ Sum.inr) i side =
          ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inr (side,b)))) :=
      congrArg ParseBatchSort.value (funext fun b => col i (.inr (side,b)))
    have wt (i : Fin next.edges) :
        ParseBatchSort.value (fun b => f.eval x (.inr (.inr (.inr (i,.inl b))))) =
          ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inl b))) :=
      congrArg ParseBatchSort.value (funext fun b => col i (.inl b))
    have site (i : Fin next.sites) (b : B) : f.eval x (.inr (.inr (.inl (i,b)))) = sf.eval x (i,b) := by
      simp [f,arrange]
    constructor
    · refine ⟨r.initial_site_catalog hh,?_,?_,?_,?_⟩
      · apply represents_of_rows
        · rintro ⟨a,j⟩
          let t := j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h a))
          have hi : placed.edge ⟨a,j⟩ = edgeIndex s.edges extra (row.edge a,t) := live_edgeIndex p r row a j
          constructor
          · intro side
            apply (addr (placed.edge ⟨a,j⟩) side).trans
            have hcol := cableFrame_pointer x (row.edge a) t side
            rw [ready.active a] at hcol
            exact (congrArg (fun i => ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inr (side,b))))) hi).trans
              (hcol.trans (physical_pointer enum p r row dummy ready fit a j side))
          · exact (wt (placed.edge ⟨a,j⟩)).trans (live_width enum p r row dummy ready a j)
        · intro i missing
          obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
          have hempty := empty_stripe enum p r row dummy ready u j missing
          exact ⟨fun side => (addr _ side).trans (hempty.1 side),(wt _).trans hempty.2.1⟩
      · intro v j
        apply (site (placed.site v) (segmentField enum S rfl j)).trans
        exact (congrFun (ev p r row dummy x ready v) _).trans
          (congrFun (quotientRow_siteBits enum S rfl (init.site v) (r.initial_site_catalog hh v)) j)
      · rintro ⟨a,j⟩
        have hg := cableFrame_charge x (row.edge a) (j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h a)))
        exact (flag (placed.edge ⟨a,j⟩) false).trans
          ((congrArg (fun z => cf.eval x (z,.inl false)) (live_edgeIndex p r row a j)).trans (hg.trans (ready.active a)))
      · intro i missing
        obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
        exact (flag _ false).trans (empty_stripe enum p r row dummy ready u j missing).2.2
    · intro i
      obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
      exact (Iff.of_eq (congrArg (· = true) (flag (edgeIndex s.edges extra (u,j)) true))).trans
        (stripe_present enum p r row dummy ready u j)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSchedule

/-!
# Executable terminal rounding on a calibrated dense epoch

The schedule supplies the finite terminal catalog, motions and level drop.
The same Boolean frame works on every terminal histogram. Its selected
motion realizes the calibrated site expansion and its returned sparse rows
are exactly the input format of the next epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.Adaptive Epoch Cover Crossing Terminal Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] BorderVNP.Epoch.Round.portFintype

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
  (S : SiteSchedule e) (enum : Fin q ≃ Cube D)

/-- All columns of a public terminal pass are certified on every occupied
input assignment of the schedule's last catalog. -/
def TerminalFrame {Data : Type} [Fintype Data] (d V E w : ℕ)
    (field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data)
    (f : Frame (Terminal.Input Data V E w) (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)) : Prop :=
  ∀ {P : Type} {bits : P → ℕ} {p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)}
    (dir : Directory p V E) (x : Terminal.Input Data V E w → Bool), dir.Reads (S.source.catalog S.rounds) field x →
    ∃ σ, S.Minimizes p σ ∧ (∀ τ, f.eval x (.inl τ) = decide (τ=σ)) ∧
      CandidateRows enum (S.finish_level d) (fun i => S.clears (σ i)) dir S.budget (f.eval x ∘ Sum.inr)

/-- A single nearly linear gate bound covers all terminal packs in all epochs
of the fixed schedule, including the full occupied and move rows. -/
theorem terminal_frames : ∃ G k : ℕ, ∀ {Data : Type} [Fintype Data] (d V E w : ℕ)
    (field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data), V ≤ 2^w →
    ∃ f, S.TerminalFrame enum d V E w field f ∧ f.size ≤ (V+E+1)*G*(d+w+Nat.clog 2 (V+2*E+1)+3)^k := by
  obtain ⟨Cs,ks,Cm,km,h⟩ := selected_frames enum (S.source.catalog S.rounds) S.budget S.clears S.hasMotion
  obtain ⟨G,k,hbound⟩ := TerminalArgmin.whole_cost_le ↥(allowedMoves (Cube D) S.budget)
    (Fintype.card (Cube D → Fin S.motions)) q Cs ks Cm km
  refine ⟨G,k,?_⟩
  intro Data _ d V E w field fit
  obtain ⟨f,hf,hr⟩ := h d (S.level d S.rounds) (S.finish_level d) field V E w fit
  exact ⟨f,fun dir x hx => hr dir x hx,hf.trans (hbound d V E w)⟩

variable {S enum} {d V E w : ℕ} {Data : Type} [Fintype Data]
  {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data}
  {f : Frame (Terminal.Input Data V E w) (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)}
  {P : Type} [Fintype P] {bits : P → ℕ} {M : SiteMachine S d P bits}

/-- The selected rows on the actual enumerated output, after flattening its
external port labels, satisfy the complete next-epoch input contract. -/
theorem TerminalFrame.returnedRows (cert : S.TerminalFrame enum d V E w field f)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : SiteExecution S M input route)
    (j : Fin run.expansion.terms) (dir : Directory (M.F.terminal run.flat (run.enum j)) V E)
    (x : Terminal.Input Data V E w → Bool) (reads : dir.Reads (S.source.catalog S.rounds) field x)
    (selected : f.eval x (.inl (run.selected (run.enum j))) = true) :
    RouteRows.Ready enum (run.expansion.pack j) (run.expansion.routes j)
      (boundaryRows dir).flatten dir.dummy (f.eval x ∘ Sum.inr) := by
  obtain ⟨σ,_,flags,rows⟩ := cert dir x reads
  have heq : run.selected (run.enum j) = σ := of_decide_eq_true ((flags _).symm.trans selected)
  subst σ
  apply RouteRows.Ready.flatten
  exact rows.ready (run.out (run.enum j)).routes (run.origins (run.enum j))
    (run.charges (run.enum j)) (run.first (run.enum j))

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomBoxLocality

/-! # Locality of the original repeated grid boxes

The public records access the private copy slabs and the following cable words.
Inside each immutable box, the original tests, selected-bit reports, relocation
checks and padding tests read relative lanes within the very same copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

private theorem rowEnd (r : Row N v) :
    oneStart N edges ports v r + rowWidth N v r ≤ incoming N v := by
  cases r with
  | inl z => exact wireEnd_le N edges ports v z
  | inr z => exact portEnd_le N edges ports v z

private theorem wideEnd (copies : ℕ) (r : Row N v) :
    wideStart N edges ports v copies r + copies * rowWidth N v r ≤ incoming (wide N copies) v := by
  cases r with
  | inl z => exact wireEnd_le (wide N copies) edges ports v z
  | inr z => exact portEnd_le (wide N copies) edges ports v z

private theorem copyBit_lt {copies stride i k : ℕ} (hi : i < copies) (hk : k < stride) :
    i*stride+k < copies*stride := by
  have h := Nat.mul_le_mul_right stride hi
  rw [Nat.succ_mul] at h
  omega

private theorem mapM_same {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.mapM_cons,h a List.mem_cons_self,ih fun b hb => h b (.tail _ hb)]

/-- Both sides of every strided incidence equality, and the complete ordered
list of observations from the repeated box, depend only on this site's bank. -/
theorem bornWith_local (copies capFine stride : ℕ) (box : List Factor)
    (fits : capFine + incoming N v ≤ stride) (localReads : ∀ f ∈ box, FactorWithin stride f) :
    (bornWith N edges ports v copies capFine stride box).Local := by
  let s := bornWith N edges ports v copies capFine stride box
  intro x y h
  have same (k) (hk : k < copies*stride+incoming (wide N copies) v) := h k hk
  have tiesEq : (∀ r ∈ s.rows,r.Valid s.boxes x) ↔ ∀ r ∈ s.rows,r.Valid s.boxes y := by
    have pass (b : ℕ → Bool) := (bornWith_rows_valid N edges ports v copies capFine stride box b).trans
      (ties_valid N edges ports v copies capFine stride [box] b)
    apply (pass x).trans
    apply Iff.trans _ (pass y).symm
    apply forall_congr'; intro r
    apply forall_congr'; intro i
    apply forall_congr'; intro k
    have he := rowEnd N edges ports v r
    have ha := copyBit_lt i.isLt (show capFine+oneStart N edges ports v r+k.val < stride by omega)
    have hw := wideEnd N edges ports v copies r
    have hb := copyBit_lt i.isLt k.isLt
    rw [same (i.val*stride+capFine+oneStart N edges ports v r+k.val) (by omega),
      same (copies*stride+wideStart N edges ports v copies r+i.val*rowWidth N v r+k.val) (by omega)]
  have obsEq : s.directory.observations x = s.directory.observations y := by
    unfold Directory.observations
    apply mapM_same
    intro occ ho
    rw [bornWith_occurrences] at ho
    obtain ⟨i,hi,hocc⟩ := List.mem_flatMap.mp ho
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hocc
    apply factor_agrees stride f (localReads f hf)
    intro k hk
    exact same _ ((copyBit_lt (List.mem_range.mp hi) hk).trans_le (Nat.le_add_right _ _))
  change s.observe x = s.observe y
  rw [Site.observe,Site.observe]
  by_cases hx : ∀ r ∈ s.rows,r.Valid s.boxes x
  · rw [ite_eq_left hx,ite_eq_left (tiesEq.mp hx),obsEq]
  · rw [ite_eq_right hx,ite_eq_right (mt tiesEq.mpr hx)]

/-- Relative reads below a smaller stride remain inside any containing stride. -/
theorem FactorWithin.mono {n m : ℕ} {f : Factor} (h : FactorWithin n f) (le : n ≤ m) :
    FactorWithin m f := by
  cases f with
  | truth | sign | gadget => exact fun k hk => (h k hk).trans_le le
  | unary => exact h.elim

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical

private theorem compare_within {n wire rel : ℕ} (hw : wire < n) (hr : rel < n) :
    FactorWithin n (compareUse wire rel) := by
  simp [FactorWithin,compareUse,hw,hr]

private theorem zero_within {n addr : ℕ} (h : addr < n) : FactorWithin n (GridPadding.zeroFactor addr) := by
  simp [FactorWithin,GridPadding.zeroFactor,h]

private theorem stage_within (n next : ℕ) (fs : List Factor) (room : next+count fs ≤ n)
    (fits : ∀ f ∈ fs, match f with | .unary wire _ => wire < n | _ => FactorWithin n f) :
    ∀ f ∈ stage next fs, FactorWithin n f := by
  induction fs generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hhead,htail⟩ := List.forall_mem_cons.mp fits
    cases f with
    | unary wire tag =>
      simp only [count] at room
      exact List.forall_mem_cons.mpr ⟨compare_within hhead (by omega),ih _ (by omega) htail⟩
    | truth | sign | gadget =>
      exact List.forall_mem_cons.mpr ⟨hhead,ih _ room htail⟩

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
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport

/-- The relocation and zero-padding checks alone use only the fine storage
and grouped inputs. A scalar bottom box can use this bound with no report slab. -/
theorem wiring_within (hf : GridBoxes.stride N cell v ≤ capFine) :
    ∀ f ∈ wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine,
      FactorWithin (capFine+incoming G v) f := by
  simp only [wiring,List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro f h
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    have hk := (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v k).isLt
    apply compare_within
    · exact (Nat.add_lt_add_left k.isLt _).trans_le (hf.trans (Nat.le_add_right _ _))
    · omega
  · intro f h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hk
    apply zero_within
    omega
  · intro f h
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
    apply zero_within
    unfold channelAddress
    have hlt := (sourceOrder G channelID groupID v (.inl ⟨l.1,l.2⟩)).isLt
    omega

/-- Every actual immutable factor, including padding at privately unused
cable lanes, is relative and reads below the declared copy stride. -/
theorem stored_within (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count fs ≤ capReport) :
    ∀ f ∈ box, FactorWithin sz f := by
  simp only [stored,List.forall_mem_append]
  have hspan : GridBoxes.stride N cell v ≤ sz := hf.trans (by unfold bottomStride; omega)
  refine ⟨⟨stage_within _ _ _ (by unfold bottomStride; omega) ?_,?_⟩,?_⟩
  · intro f h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    cases hru : rules u with
    | truth t =>
      change ∀ k ∈ List.ofFn (fun i => (GridBoxes.lane N cell v edgeID portID u
        ((Fintype.equivFin _).symm i)).val), k < sz
      intro k hk
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
      exact Fin.isLt _ |>.trans_le hspan
    | unary k tag => exact (GridBoxes.lane N cell v edgeID portID u k).isLt.trans_le hspan
  · intro f h
    exact (wiring_within N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine hf f h).mono (Nat.le_add_right _ _)
  · intro f h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hk
    apply zero_within
    unfold bottomStride
    omega

/-- The full program at a real routed bottom cell is an intrinsic local site
for every copy multiplicity, including an empty bundle. -/
theorem born_local (copies : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count fs ≤ capReport) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).Local :=
  bornWith_local G channelID groupID v copies capFine sz box (Nat.le_add_right _ _) <|
    stored_within N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules capFine capReport hf hr

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridWitnessAlive

/-! # Successful seed terms are precisely the passing physically stored rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)
    {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Every site of a given cell reads the correct sparse descriptor from the same
physical assignment slab. -/
theorem accepts_cellRead (rules : ∀ v, Rule N v) (c : Cell) (v : {v : N.Site // cell v = c})
    (a x) (bank : ℕ → Bool) (off copy : ℕ)
    (aligned : ∀ i, bank (off+i.val) = physicalBits cell position hidden packing edgeID portID c a x i) :
    accepts N cell c edgeID portID v bank off copy (rules v.val) =
      cellRead cell position hidden packing (guard rules (fun p => bank (p.atBit copy 0))) c v a x := by
  rcases v with ⟨v,rfl⟩
  exact accepts_ownerRead cell position hidden packing edgeID portID rules v a x bank off copy aligned

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance aliveDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- Survival of the chosen term of the actual prewired seed grid is equivalent
to zero at every unused cable lane and success of every Boolean base guard. -/
theorem seed_alive (z : W.Hidden position) (c a x) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
        (baseTable (W.routedRules position report)) c v a x = true := by
  apply cell_alive _ _ _ _ _ _
  apply routed_alive
  intro v read
  have ha := verifier_alive (Gadget := Gadget) (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) report v read
  unfold originalRule
  cases h : verifierRule (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) BooleanLayout.powerWeight report v <;>
    rw [h] at ha <;> exact ha

/-- When the report lanes are assigned to the true unary bits, the seed term
survives exactly when every actual full sparse site check and padding check passes. -/
theorem seed_alive_checked (z : W.Hidden position) (use : Port → Bool) (c a x)
    (correct : ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      (reportTable (W.routedRules position report) use) c v a x = true) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
        (guard (W.routedRules position report) use) c v a x = true := by
  apply (W.seed_alive (Gadget := Gadget) position report z c a x).trans
  exact and_congr_right' (cell_checks (W.routedRules position report) (cell position W.route) position z
    (routedPacking position W.route (fun _ => le_rfl)) use c a x correct).symm

/-- The same exact criterion on the sparse verifier's physical bank, at arbitrary
copy and offset. It applies before any gadget coefficients are specialized. -/
theorem seed_alive_bank (z : W.Hidden position) {m p : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (bank : ℕ → Bool) (off copy : ℕ) (c a x)
    (aligned : ∀ i, bank (off+i.val) = physicalBits (cell position W.route) position z
      (routedPacking position W.route (fun _ => le_rfl)) edgeID portID c a x i)
    (correct : ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      (reportTable (W.routedRules position report) (fun p => bank (p.atBit copy 0))) c v a x = true) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, accepts (W.routedFine position) (cell position W.route) c edgeID portID v bank off copy
        (W.routedRules position report v.val) = true := by
  apply (W.seed_alive_checked (Gadget := Gadget) position report z _ c a x correct).trans
  exact and_congr_right' (forall_congr' fun v => (congrArg (· = true)
    (accepts_cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      edgeID portID (W.routedRules position report) c v a x bank off copy aligned)).symm.to_iff)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewStoredRow

/-! # Stored endpoint rows of the sewn and grouped layout

Each occupied exterior interval has the same global ordinal in the appended
arithmetic directory and in the exported Boolean field table. The decoded
team and block are the low endpoint, and the live row's partner and remote
block are the high endpoint of that very cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing
open scoped Classical

variable (p : Params) (hp : p.Valid) {E : Type*} {old : ℕ} (previous : E ↪ Fin old)

/-- The new cable ID in the physical scan is the same global ordinal used
by the arithmetic four-slot reader after the old reserved rectangle. -/
theorem merged_pieceOrdinal (c : p.Wires) :
    mergedEdges p hp previous (.inr c) =
      FourSlot.pieceOrdinal old p.sites hp.block hp.small
        (show p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link by omega) hp.room c := rfl

/-- Splitting the global physical ID selects the appended field at the
real cable's local directory ordinal. -/
theorem merged_pieceSlot (c : p.Wires) :
    finSumFinEquiv.symm (mergedEdges p hp previous (.inr c)) = Sum.inr (p.ordinal hp c) :=
  finSumFinEquiv.symm_apply_apply (Sum.inr (p.ordinal hp c) : Fin old ⊕ Fin p.slots)

/-- Arithmetic decoding of the global ID agrees with the physical low team,
its site block, and the two selected probes. -/
theorem merged_pieceDecode (c : p.Wires) :
    let idx := (mergedEdges p hp previous (.inr c)).val-old
    idx/4/p.sites = c.1.1.val.1.val ∧ idx/4%p.sites = c.2.val.1 ∧
      idx%4/2 = (FourSlot.rightProbe c).toNat ∧ idx%4%2 = (FourSlot.nextBlock c).toNat :=
  FourSlot.appendedSlot_decode old _ _ _ _

/-- The Boolean row at the cable's true ID, including the decoded remote
partner block and the physical first offset inside the shared field. -/
theorem Params.record_ordinal (c : p.Wires) :
    p.record (p.ordinal hp c) =
      ⟨true,c.1.2.val,(fieldRank c.1.1 false).val,c.1.1.val.2.val,c.2.val.2,
        (pieceBounds _ _ c).1,cableWidth c⟩ := by
  have key : p.key (p.ordinal hp c) = FourSlot.index p.sites hp.block (by omega) hp.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  unfold Params.record
  rw [key]
  exact FourSlot.row_index c hp.block hp.small (by omega)

/-- Every unoccupied exterior directory row has canonical zero pointers and
width, even if its arithmetic probe computes nonzero candidate fields. -/
theorem Params.empty_fields (name : ℕ → ℕ → ℕ) (j : Fin p.slots)
    (unused : j ∉ Set.range (p.ordinal hp)) :
    (p.record j).live = false ∧ p.pointer name j false = 0 ∧
      p.pointer name j true = 0 ∧ p.width j = 0 := by
  have live : (p.record j).live = false := by
    cases h : (p.record j).live with
    | false => rfl
    | true =>
      obtain ⟨c,hc⟩ := (FourSlot.row_live_iff hp.block hp.small (by omega) hp.room (p.key j)).mp h
      exact False.elim (unused ⟨c,(FourSlot.slotOrdinal _ _).symm.injective
        (((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans hc)⟩)
  simp [live,Params.pointer,Params.width]

variable {D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P} (h : BlockHosts N phys p.g)

/-- The decoded source and destination addresses name the two actual retained
hosts in the grouped network, and the stored width is its physical cable width. -/
theorem endpoint_fields (c : p.Wires) :
    let j := p.ordinal hp c
    let row := p.record j
    ∃ partner : Fin (p.R+1), partner.val = row.partner ∧
      (finalLayout p h).src (.inr c) = h.host ((p.key j).1,(p.key j).2.1.val) ∧
      (finalLayout p h).dst (.inr c) = h.host (partner,row.remote) ∧
      (finalLayout p h).width (.inr c) = p.width j := by
  let j := p.ordinal hp c
  have key : p.key j = FourSlot.index p.sites hp.block (by omega) hp.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  dsimp only
  refine ⟨c.1.1.val.2,?_,?_,?_,?_⟩
  · exact (congrArg FourSlot.Row.partner (p.record_ordinal hp c)).symm
  · rw [show p.key (p.ordinal hp c) = _ from key]
    rfl
  · exact congrArg (fun row : FourSlot.Row => h.host (c.1.1.val.2,row.remote)) (p.record_ordinal hp c).symm
  · exact (p.ordinal_fields hp (fun _ _ => 0) c).2.2.symm

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryPinGeometry

/-! # Every substituted pin choice reaches the geometry table with its real copied profile

The native evaluation branch performs its finite pin guess before interpreting the history.
All its returns are indexed by the actual guessed bits. The geometry trace following any such
return is unique if its public history is valid and is absent otherwise.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding VerifierNetwork

/-- The setup words and pointer bounds for the history circuit's actual physical installation.
These depend on the public circuit and fixed allocation, independently of the trial profile. -/
structure ProfileAllocation {reserve o b w d : ℕ} {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (f : BroadcastFrame) (rp : ReferencePacket w d) (pub : Arg → Word w)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (t : Table (Fin reserve ⊕ Fin 0) o b)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) : Prop where
  /-- The input processors hold the actual serialized geometry packet and private site strings. -/
  image : JointImage D head free boot (Allocation.stripe fresh reserve t.size o b off ell) bootBits
    (serialized (packet (w := w) fresh (Allocation.packed fresh reserve t.size o b w) t (profileSources f))) strings team P
  /-- The chosen reference packet carries the physical geometry operands. -/
  extension : rp.extension = Allocation.fields old fresh reserve t.size o b off ell
  /-- Logical broadcast and processor input ranges fit the machine word. -/
  broadcast : f.Fits w (pub 0).val
  /-- The copied header follows all ordinary and extended frame fields. -/
  headerAfter : (pub 0).val+112 ≤ f.dst
  /-- The copied profile finishes before the five geometry working regions. -/
  profileEnd : f.dst+1+reserve ≤ fresh
  /-- An emitted word fits. -/
  width : b ≤ w
  /-- The deinterleaver uses positive width. -/
  positive : 0 < ell
  /-- The physical stripe fits each literal. -/
  literal : off+ell ≤ f.literal
  /-- The serialized geometry packet fits all stripes. -/
  capacity : GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell
  /-- The last allocated geometry word and its sentinel fit. -/
  stop : Allocation.stop fresh reserve t.size o b w < 2^w

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- All the native index-guess returns, with the exact geometry acceptance criterion,
complete trace and public words after each one. -/
theorem pin_geometry_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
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
    ∃ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub mac bank m,
    (∀ g, (pins g).val.2.2 = Pins.preparedMemory L (Pins.extendGuess g) m L.count) ∧ ∀ g,
      let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinSetup.slots + 17*L.count+1 ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fit emit x word) es after result) := by
  intro t ok alloc ci cf ch width loops
  obtain ⟨dims,lit,stride⟩ := packet_dimensions post.frame
  have ff := alloc.broadcast
  have fs := ff.frame
  have fe := ff.out
  have fn := ff.input
  have nt := ff.three
  have hp := ff.procs
  have hstr : L.stride < 2^w := by rw [stride]; have := Nat.le_mul_of_pos_left f.stride hp; omega
  have ht : 0 < L.teams := by
    have he := post.frame.pins.teams.symm.trans post.frame.broadcast.2.1; omega
  have hc : L.count < 2^w := by
    change L.processors*L.literal < 2^w
    have lb : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
    rw [dims,lit]; exact (Nat.mul_le_mul_left _ lb).trans_lt (by omega)
  obtain ⟨pins,eff⟩ := Pins.preparePins_exact L pub mac m bank post.frame.pins (by change (pub 0).val+24 < _; omega)
    ht hstr hc width loops
  refine ⟨pins,fun g => (eff g).2.2.2.2,fun g => ?_⟩
  have h := eff g
  have copied := post.prepared (Pins.extendGuess g) ci cf ch
  rw [← h.2.2.2.2] at copied
  have run := checked_geometry_runs history order fit emit x P f A rp pub mac (pins g).val.2.1 (pins g).val.2.2
    word declarations tally extra claims copied D head free team boot bootBits strings fresh off ell old alloc.broadcast
    alloc.image alloc.extension alloc.headerAfter alloc.profileEnd alloc.width alloc.positive alloc.literal alloc.capacity alloc.stop
  exact ⟨h.1,h.2.1,run⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedBirthAdjust

/-! # Shared word circuit for intrinsic work prefixes

The immutable seed packet reads its multiplicities and canonical virtual
endpoints. Its location fields use zero offsets and zero local box IDs.
Every occupied endpoint obtains one site-work addition, with a fixed scale
determined by the paid template. Absent fields share the zero expression.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening.StaticRows BankJoint ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Intrinsic arithmetic at one pin of the complete shared paid-site directory. -/
noncomputable def adjust : Raw e → WidthExpr (Raw e)
  | .inl i => .field (.inl i)
  | .inr ⟨_,none⟩ | .inr ⟨_,some none⟩ => .const 0
  | .inr ⟨v,some (some b)⟩ =>
    match reference e v b with
    | none => .const 0
    | some _ => .binary .add (PoolCircuit.scaleExpr (.inl (workCount e v)) (workScale e v))
        (.field (.inr ⟨v,some (some b)⟩))

/-- Once the final nonnegative operand fits, the repeated scaling and its final addition fit too. -/
theorem adjust_fits (w : ℕ) (source : Raw e → ℕ) (h : ∀ i, source i < 2^w) (r : Raw e)
    (hout : (adjust e r).eval source < 2^w) : (adjust e r).Fits w source := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact h _
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _
  · cases he : reference e v b with
    | none => simp [adjust,he,WidthExpr.Fits]
    | some u =>
      simp only [adjust,he,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval] at hout
      simp only [adjust,he,WidthExpr.Fits,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval]
      exact ⟨PoolCircuit.scale_fits w source _ _ (h _) (by omega),h _,hout⟩

/-- Static cost coefficient of all relative address computations at one seed. -/
noncomputable def adjustNodes := ∑ r : Raw e, (adjust e r).nodes

/-- The common adjustment frame returns all origin, terminal and paid-site
relative operands from one shared source, for every fitting input setting. -/
theorem exists_adjustFrame {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Raw e × Fin w), f.size ≤ source.size + 1 +
      Fintype.card S * (adjustNodes e * (100*(w+1)^2)) ∧
      ∀ x s r, let raw := fun i => value (fun j => source.eval x (s,i,j))
        (adjust e r).eval raw < 2^w → value (fun j => f.eval x (s,r,j)) = (adjust e r).eval raw := by
  let leaf (z : S × Raw e) := ((adjust e z.2).frame w).subst
    (Frame.initial (fun i : Raw e × Fin w => (z.1,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let picks (i : S × Raw e × Fin w) : Σ _ : S × Raw e, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select picks).subst source,?_,?_⟩
  · have hl (z : S × Raw e) : (leaf z).size ≤ (adjust e z.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (adjust e z.2).frame_size w
    have ht := Finset.sum_le_sum (s := Finset.univ) fun z _ => hl z
    have hsum : (∑ z : S × Raw e, (adjust e z.2).nodes*(100*(w+1)^2)) =
        Fintype.card S * (adjustNodes e*(100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
        adjustNodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [hsum] at ht
    simp only [Frame.subst_size,Frame.select_size]
    omega
  · intro x s r raw hout
    let localBits := fun i : Raw e × Fin w => source.eval x (s,i)
    have hval : (fun j => ((joint.select picks).subst source).eval x (s,r,j)) = ((adjust e r).frame w).eval localBits := by
      funext j
      simp [picks,he,leaf,localBits]
      congr 1
      funext i
      simp
    rw [hval]
    exact (adjust e r).frame_value w localBits (adjust_fits e w raw (fun _ => value_lt _) r hout)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedPaidEmit

/-! # Shared relative-address emitter writes the actual paid birth history

The seed compiler receives the virtual endpoint columns before any relocation.
At each paid site the emitted rows and all address marks equal the permanent
local history used in the observation and field models.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedProfile
open scoped Classical

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (position : e.Entry → ℕ)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID
local notation3 "raw₀" => relativeRaw e p bin perm positive first q s edgeID portID
local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

omit [NeZero D] in
/-- Work in the compiler is exactly the two input and staging blocks of the paid program. -/
theorem raw_work (j : ℕ) (hist : Fin e.count → ℕ) :
    intrinsicWork e j hist tag₀ = work ws (hist a) := by
  change 2*(∑ r,ws r)*hist a = hist a*(∑ r,ws r)+hist a*(∑ r,ws r)
  ring

/-- Each genuine intrinsic seed operand is the actual base of the paid-site cable in its finite bank. -/
theorem raw_base (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    raw₀ (.inr ⟨tag₀,some (some r)⟩) = work ws cp₀ + start₀ r := by
  obtain ⟨u,side,href,hs⟩ := referenced_start e p bin perm positive first q s a v edgeID portID r
  rw [relative_raw_ref e p bin perm positive first q s edgeID portID tag₀ r u side href,raw_work]
  exact congrArg (work ws cp₀ + ·) hs

/-- The new paid-site rows installed in the attained history are the actual output
of the common public seed-packet encoder, including every private staging and bundle tie. -/
theorem relative_emitted :
    emitted e first raw₀ tag₀ = (state₀).rows :=
  emitted_rows e p bin perm positive first q s a v edgeID portID position raw₀ rfl rfl rfl
    (raw_base e p bin perm positive first q s a v edgeID portID)

/-- Its persistent address/ID relocation marks are emitted in precisely the recorded order. -/
theorem relative_marks :
    ((rows e first tag₀).flatMap markedCode).map
      (fun z => (z.1,z.2.eval (fun i => word e raw₀ (pin e tag₀ i)))) = (state₀).markedWords :=
  emitted_marks e p bin perm positive first q s a v edgeID portID position raw₀
    (relative_emitted e p bin perm positive first q s a v edgeID portID position)

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewFieldFrame

/-! # Composition of the public sewn fields with the retained-history Boolean frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical VPVNP.VerifierNetwork

/-- Exposing fine lanes for the contraction retains every *internal* sparse field.
No fine-lane directory is created or read. -/
theorem CoreColumns.fine {D s old n C d k w : ℕ} {A P : Type} {width : A → ℕ}
    {L : Network D A width} (lane : P ↪ Σ a, Fin (width a)) {cell : L.Site → Fin C} {aux : L.Site → ℕ}
    {siteID : L.Site ↪ Fin s} {edgeID : L.Edge ↪ Fin old} {σ : Type*} {F : Fields s old n C d k w σ}
    {x : σ → Bool} (h : CoreColumns L cell aux siteID edgeID F x) :
    CoreColumns (FineView.layout L lane) cell aux siteID edgeID F x :=
  ⟨h.owner,h.src,h.dst,h.edge,h.stage,h.edgeHole,h.stageHole⟩

/-- Add the sewn-field pins to a true public history frame. The dynamic internal
data is shared, and only two additional constant Boolean gates are needed. -/
noncomputable def withSewnFields {σ γ : Type*} [Fintype σ] [Fintype γ]
    (source : Frame γ σ) : Frame γ (σ ⊕ Bool) := (constants σ).subst source

/-- The composed gate count charges the entire prior public history. -/
theorem withSewnFields_size {σ γ : Type*} [Fintype σ] [Fintype γ] (source : Frame γ σ) :
    (withSewnFields source).size ≤ source.size+2 := by
  rw [withSewnFields,Frame.subst_size]
  exact Nat.add_le_add_left (constants_size _) _

/-- From the original compressed pack's already checked sparse field representation,
the composite public Boolean frame represents the actual physically sewn and
grouped network, with the exact same internal gate sharing and physical slot order. -/
theorem frame_represents {D s old n C d k w : ℕ} (p : Params) (hp : p.Valid)
    {A P : Type} {bits : A → ℕ} (L : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts (FineView.layout L lane) phys p.g) (cell : L.Site → Fin C) (aux : L.Site → ℕ)
    (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin old) (portID : A ↪ Fin n)
    {σ γ : Type*} [Fintype σ] [Fintype γ] (F : Fields s old n C d k w σ) (source : Frame γ σ) (y : γ → Bool)
    (checked : Represents L cell aux siteID edgeID portID F (source.eval y)) (name : ℕ → ℕ → ℕ)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (siteID (h.host (u,i)))).val)
    (word : p.g < 2^w) :
    Represents (finalLayout p h) cell aux siteID (mergedEdges p hp edgeID)
      finProdFinEquiv.toEmbedding (fields F p name) ((withSewnFields source).eval y) := by
  have vals : (withSewnFields source).eval y = (constants σ).eval (source.eval y) :=
    funext fun i => Frame.subst_eval _ _ y i
  rw [vals]
  exact sewn_represents p hp h cell aux siteID edgeID F _ ((CoreColumns.of_represents checked).fine lane)
    name host word

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedProfileObserve

/-! # Intrinsic profile observations on every finite bank

At birth the complete native site returns its empty observation list exactly
when the guessed work equals the canonical padded word and the actual sewn
factor is one. The physical wires are read from the tail of the intrinsic bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit BankPacket CellSparse CellAddresses
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (a : S)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID
local notation3 "pack₀" => output e p bin perm positive first q

/-- The unique intrinsic origin staging vector determined by the physical assignment. -/
noncomputable def originWork (y : (G₀).Assignment) : Fin ((orig₀).work) → Bool :=
  fun k => paddedBank (originLayout (Fin D × Bool) j₀ e.count)
    (fun u i l => finTwoEquiv (selectors e p bin perm positive first q a y u i l)) k.val

variable (ext : Ports bits) (bank : ℕ → Bool)

/-- The physical three-block origin semantics gives the native finite-bank observation. -/
theorem origin_observe :
    let v := v₀ (.inl ())
    let y := (cellView G₀ work₀ bank).wires edgeID portID v
    (orig₀).observe bank = if (fun k : Fin ((orig₀).work) => bank k.val) =
      originWork e p bin perm positive first q a siteID edgeID portID y ∧
      (G₀).read (pack₀).table y ext v = 1 then some [] else none := by
  intro v y
  let W := cellView G₀ work₀ bank
  have hl := origin_local e p bin perm positive first q a siteID edgeID portID bank (W.read v)
    (fun _ h => (view_read G₀ v work₀ bank h).symm)
  have h := physical_origin_iff e p bin perm positive first q a id work₀ siteID edgeID portID (fun _ => 0) W [] ext rfl
  dsimp only at h
  have hv : (∀ r ∈ (orig₀).rows,r.Valid [] (W.read v)) ↔
      (fun k : Fin ((orig₀).work) => bank k.val) = originWork e p bin perm positive first q a siteID edgeID portID y ∧
        (G₀).read (pack₀).table y ext v = 1 := by
    simp only [originSite,Site.rows,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,List.flatten_nil,
      List.append_nil]
    apply h.trans
    apply and_congr_left'
    have hk := view_stage G₀ v work₀ siteID (profile_empty e p bin perm positive first q a (.inl ())) bank
    constructor
    · intro hwork
      funext k
      exact (hk k).symm.trans (hwork k)
    · intro hwork k
      exact (hk k).trans (congrFun hwork k)
  rw [hl,observe_empty_boxes _ rfl]
  by_cases hc : ∀ r ∈ (orig₀).rows,r.Valid [] (W.read v)
  · rw [ite_eq_left hc,ite_eq_left (hv.mp hc)]
  · rw [ite_eq_right hc,ite_eq_right (mt hv.mpr hc)]

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- The true gathered hook word and the physical bank cables determine the terminal work vector. -/
noncomputable def terminalWork (t : Fin D × Bool) (y : (G₀).Assignment) : Fin ((term₀ t).work) → Bool :=
  fun k => paddedBank (terminalLayout j₀ m (q a).val)
    (terminalData (q a).val (selectors e p bin perm positive first q a y t)
      (feederBlocks e p bin perm positive first q a y t)
      ((bundle p.layout bin perm m positive a).gather (cuts e p bin perm positive first q a y) t)) k.val

/-- The intrinsic terminal checks exactly its unique work vector and sewn physical factor. -/
theorem terminal_observe (t : Fin D × Bool) :
    let v := v₀ (.inr (.inl t))
    let y := (cellView G₀ work₀ bank).wires edgeID portID v
    (term₀ t).observe bank = if (fun k : Fin ((term₀ t).work) => bank k.val) =
      terminalWork e p bin perm positive first q a siteID edgeID portID binName t y ∧
      (G₀).read (pack₀).table y ext v = 1 then some [] else none := by
  intro v y
  let W := cellView G₀ work₀ bank
  have hl := terminal_local e p bin perm positive first q a siteID edgeID portID binName t bank (W.read v)
    (fun _ h => (view_read G₀ v work₀ bank h).symm)
  have h := physical_terminal_iff e p bin perm positive first q a id work₀ siteID edgeID portID (fun _ => 0) W []
    ext binName (fun _ => 0) t rfl
  dsimp only at h
  have hv : (∀ r ∈ (term₀ t).rows,r.Valid [] (W.read v)) ↔
      (fun k : Fin ((term₀ t).work) => bank k.val) = terminalWork e p bin perm positive first q a siteID edgeID portID binName t y ∧
        (G₀).read (pack₀).table y ext v = 1 := by
    simp only [terminalSite,Site.rows,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.forall_mem_append]
    rw [hookRows_valid_iff e p bin perm positive first q a siteID edgeID portID binName (fun _ => 0)]
    apply h.trans
    apply and_congr_left'
    have hk := view_stage G₀ v work₀ siteID (profile_empty e p bin perm positive first q a (.inr t)) bank
    constructor
    · intro hwork
      funext k
      exact (hk k).symm.trans (hwork k)
    · intro hwork k
      exact (hk k).trans (congrFun hwork k)
  rw [hl,observe_empty_boxes _ rfl]
  by_cases hc : ∀ r ∈ (term₀ t).rows,r.Valid [] (W.read v)
  · rw [ite_eq_left hc,ite_eq_left (hv.mp hc)]
  · rw [ite_eq_right hc,ite_eq_right (mt hv.mpr hc)]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end
