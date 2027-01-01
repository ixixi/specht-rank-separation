module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0247
public import OAI.Computability.BorderVNP.PlaneProof.S0103
public import OAI.Computability.BorderVNP.PlaneProof.S0240
public import OAI.Computability.BorderVNP.PlaneProof.S0227
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0129

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochTerminalMinimum

/-!
# Integer width minimization for the terminal motion

A finite table is calibrated from the allowed lengths. Minimizing the sum
of widths of charged cables whose moved addresses differ attains the width
estimate. The other estimates apply to every candidate in this table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open Cover Cover.Frame Shortening Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {D : ℕ} {P R : Type*} {bits : P → ℕ}

/-- Nonlocal integer width, calculated from the two tile names of each old cable. -/
noncomputable def terminalScore (p : Pack D P bits R) {d : ℕ}
    (moved : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool) : ℕ :=
  ∑ e, if ch e ∧ productAddress d (moved (p.layout.src e)) ≠
    productAddress d (moved (p.layout.dst e)) then p.layout.width e else 0

/-- The integer objective sums the same moved widths as the geometric averaging estimate. -/
theorem score_as_sum (p : Pack D P bits R) {d : ℕ}
    (moved : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool) :
    (terminalScore p moved ch : ℝ) = ∑ e : Wires p ch, (p.layout.width e.val : ℝ)*
      coordinateRoundingFailure d (fun i => moved (p.layout.src e.val) i)
        (fun i => moved (p.layout.dst e.val) i) := by
  let f (e : p.layout.Edge) : ℝ := if ch e ∧ productAddress d (moved (p.layout.src e)) ≠
    productAddress d (moved (p.layout.dst e)) then p.layout.width e else 0
  have hsum : (terminalScore p moved ch : ℝ) = ∑ e, f e := by
    simp only [terminalScore,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,f]
  rw [hsum,← Fintype.sum_subtype_add_sum_subtype (fun e => ch e = true) f]
  have hn : (∑ e : {e // ¬ch e = true}, f e.val) = 0 := sum_eq_zero (fun e _ => by simp [f,e.property])
  rw [hn,add_zero]
  apply sum_congr rfl
  intro e _
  rw [failure_address]
  by_cases h : productAddress d (moved (p.layout.src e.val)) = productAddress d (moved (p.layout.dst e.val))
  · simp [f,e.property,h]
  · simp [f,e.property,h]

/-- The fixed length-dependent table supports any global minimizer of the rounded
integer width. Tile labels and charge bits refer to the same minimizing candidate. -/
theorem final_site_minimum :
    ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), ∃ L > (0:ℝ),
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {T : Type} [Fintype T] (r : T → ℝ), (∀ j, 0 ≤ r j) → (∀ j, 4*r j ≤ 1) → (∀ j, r j ≤ h) →
    ∃ (a m N H : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a), Nonempty (I → Fin m) ∧
    ∀ d {D : ℕ} {P R : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits R)
      (pos : p.layout.Site → SurfaceHost I (d+2+2*a)) (ch : p.layout.Edge → Bool)
      (tag : Wires p ch → T),
      (∀ e : Wires p ch, dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) = r (tag e)) →
      let moved (τ : I → Fin m) (v : p.layout.Site) :=
        productMotion (d+2) (Equiv.refl _) (fun k => hu (τ k)) (pos v)
      ∀ σ, (∀ τ, terminalScore p (moved σ) ch ≤ terminalScore p (moved τ) ch) →
      ∃ s : SiteRoutes p I (d+1) L,
      (∀ v, reduceMove (d+1) (s.origin v) = productAddress (d+1) (moved σ v)) ∧
      (∀ e, s.active e ↔ ch e ∧ productAddress (d+1) (moved σ (p.layout.src e)) ≠
        productAddress (d+1) (moved σ (p.layout.dst e))) ∧
      s.nonlocalWidth ≤ Fintype.card I*C*chargedLength p.layout pos ch ∧
      s.incidenceConcentration ≤ 2*N*tileConcentration (midpointMass (by omega) pos ch) ∧
      ∀ (ex : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
        (∀ t, localRecords p.layout ex prior payload (fun v => (fun k =>
          addressAt (d+2+2*a) (by omega) (pos v k)) = t) ≤ M) →
        ∀ t, localRecords p.layout ex prior payload (fun v => reduceMove (d+1) (s.origin v) = t) ≤ H*M := by
  obtain ⟨C,hC,hchoose⟩ := finite_site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro I _ h
  obtain ⟨L,hL,hgen,hroutes⟩ := rounded_site_routes (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro T _ r hr h4 hlen
  obtain ⟨a,m,u,hu,hn⟩ := hchoose r hr h4
  obtain ⟨_,select⟩ := hn (I := I) (max h 0)
  obtain ⟨N,hinc⟩ := all_motion_loads I (max h 0) a
  obtain ⟨H,hload⟩ := final_round_record_bounds a I
  have hn : Nonempty (I → Fin m) := by
    obtain ⟨σ,_⟩ := select 0 (W := Empty) Empty.elim (fun _ => 0) (fun _ => le_rfl)
      Empty.elim (fun b => b.1.elim) (fun j => nomatch j) (fun b => nomatch b.1)
    exact ⟨σ⟩
  refine ⟨a,m,N,H,u,hu,hn,?_⟩
  intro d D P R _ bits p pos ch tag he moved σ hmin
  let w (e : Wires p ch) := (p.layout.width e.val : ℝ)
  let center (e : Wires p ch) := surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
  let ends (b : Wires p ch × Bool) := pos (endAt p.layout b.1.val b.2)
  have hab (e : Wires p ch) (k : I) : dist (ends (e,false) k) (ends (e,true) k) ≤ r (tag e) :=
    (PiLp.dist_apply_le _ _ k).trans_eq (he e)
  have hnear (b : Wires p ch × Bool) (k : I) : dist (center b.1 k) (ends b k) ≤ max h 0 := by
    apply (PiLp.dist_apply_le (center b.1) (ends b) k).trans
    obtain ⟨e,t⟩ := b
    have hh := hlen (tag e)
    have hm := surfaceMidpoint_dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
    rw [he e] at hm
    cases t
    · change dist _ (pos (p.layout.src e.val)) ≤ _
      rw [hm.1]; linarith [hr (tag e),le_max_left h 0]
    · change dist _ (pos (p.layout.dst e.val)) ≤ _
      rw [hm.2]; linarith [hr (tag e),le_max_left h 0]
  obtain ⟨τ,hw,_⟩ := select d tag w (fun _ => Nat.cast_nonneg _) (fun e k => center e k)
    (fun b k => ends b k) hab hnear
  have hshort (e : p.layout.Edge) (hc : ch e) : dist (moved σ (p.layout.src e)) (moved σ (p.layout.dst e)) ≤ h :=
    (productMotion_dist_le _ _ _ _ _).trans ((he ⟨e,hc⟩).le.trans (hlen (tag ⟨e,hc⟩)))
  obtain ⟨s,hs,hc,_⟩ := hroutes p (moved σ) ch hshort
  obtain ⟨hb,hx⟩ := final_wire_identities (moved σ) ch s hs hc
  let keep (e : Wires p ch) := w e * coordinateRoundingFailure (d+1)
    (fun k => moved σ (p.layout.src e.val) k) (fun k => moved σ (p.layout.dst e.val) k)
  have hkeep (e : Wires p ch) : 0 ≤ keep e ∧ keep e ≤ w e := by
    dsimp only [keep]; rw [failure_address]
    split <;> simp [w]
  have hi := hinc d (fun k => u (σ k)) (fun k => hu (σ k)) (fun e k => center e k)
    (fun b k => ends b k) w keep (fun _ => Nat.cast_nonneg _) hkeep hnear
  refine ⟨s,hs,hc,?_,?_,?_⟩
  · rw [hb,← score_as_sum p (moved σ) ch,← length_as_sum pos ch]
    have hle : (terminalScore p (moved σ) ch : ℝ) ≤ terminalScore p (moved τ) ch := by exact_mod_cast hmin τ
    apply hle.trans
    rw [score_as_sum]
    simpa only [← he,w,ends,endAt,Bool.false_eq_true,↓reduceIte,moved,productMotion,Equiv.refl_apply] using hw
  · unfold SiteRoutes.incidenceConcentration
    rw [hx]
    simp only [surfaceAddress_roundedSite]
    exact hi
  · intro ex prior payload M hM t
    simp only [hs]
    have hz := hload d (fun k => u (σ k)) (fun k => hu (σ k)) p.layout pos prior payload ex M hM t
    simp only [surfaceAddress_roundedSite] at hz
    exact hz

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOuterReplay

/-! # Independent private assignments on the public outer tree of site epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Outer

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

universe u

variable {D K b : ℕ} {P Team Param Gadget Hidden E : Type} [Fintype Team] [Fintype Param]
    [Fintype Hidden] [Field E] {bits : P → ℕ} {A : ℕ → Type u}
    (layout : ∀ n, A n → Network D (Port K P n) (width bits K n))
    (bottom : A 0) (epoch : ∀ n, (Fin K → A n) → ProfileSum (A (n+1)))

/-- Row-major enumeration of the original batches after these packing stages. -/
local instance {n : ℕ} : Fintype (Port K Team n) := Replay.batchFinite K Team n

/-- The local evaluator for one actual site epoch, with a separate
conditioned tagged table for every child. `SiteReplay.term` supplies this
map on the geometric execution and its attained profile index. -/
abbrev Advance :=
  ∀ n (child : Fin K → A n),
    (∀ i, Tracked (Port K Team n) Param Gadget b (layout n (child i))) →
    (q : (epoch n child).Index) →
      Tracked (Port K Team (n+1)) Param Gadget b (layout (n+1) ((epoch n child).term q))

variable (base : Hidden → Tracked Team Param Gadget b (layout 0 bottom))
    (advance : Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := b) layout epoch)

/-- Replay the very same public epoch index used by the packing procedure.
The independently supplied bottom private strings are indexed row-major. -/
noncomputable def term : (n : ℕ) → (Fin (K^n) → Hidden) →
    (q : (packHistory bottom epoch n).Index) →
      Tracked (Port K Team n) Param Gadget b (layout n ((packHistory bottom epoch n).term q))
  | 0, z, _ => base (z 0)
  | n+1, z, q =>
    let h := packHistory bottom epoch n
    let child := fun i : Fin K => h.term (q.1 i)
    let tagged := fun i : Fin K => term n (fun j => z (copyIndex K n (i,j))) (q.1 i)
    advance n child tagged q.2

omit [Fintype Hidden] in
/-- The product over the conditioned inputs is the sum over exactly the
public profile histories returned by the recursive outer packing procedure. -/
theorem sum_terms (values : Gadget → E) (top : ℕ)
    (exact : ∀ n, n < top → ∀ child tagged x, (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance n child tagged q).valued values).tensor x)
    (n : ℕ) (hn : n ≤ top) (z : Fin (K^n) → Hidden) (x : Ports (fun q : Fin (K^n) × P => bits q.2)) :
    (∏ i, ((base (z i)).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((term layout bottom epoch base advance n z q).valued values).tensor
        (nestedPorts bits K n x) := by
  induction n with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => ((base (z i)).valued values).tensor (fun p => x (i,p)))).trans
      (Fintype.sum_unique (fun _ : PUnit => ((base (z 0)).valued values).tensor (fun p => x (0,p)))).symm
  | succ n ih =>
    let h := packHistory bottom epoch n
    let val := fun i : Fin (K^(n+1)) => ((base (z i)).valued values).tensor (fun p => x (i,p))
    have flat := (copyIndex K n).prod_comp val
    rw [Fintype.prod_prod_type] at flat
    refine flat.symm.trans ?_
    let z' := fun (i : Fin K) (j : Fin (K^n)) => z (copyIndex K n (i,j))
    let x' := fun (i : Fin K) (p : Fin (K^n) × P) => x (copyIndex K n (i,p.1),p.2)
    trans ∏ i : Fin K, ∑ q : h.Index,
      ((term layout bottom epoch base advance n (z' i) q).valued values).tensor (nestedPorts bits K n (x' i))
    · exact Finset.prod_congr rfl fun i _ => ih (by omega) (z' i) (x' i)
    rw [Fintype.prod_sum]
    change _ = ∑ q : Σ c : Fin K → h.Index, (epoch n (fun i => h.term (c i))).Index, _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact exact n (by omega) (fun i => h.term (c i))
      (fun i => term layout bottom epoch base advance n (z' i) (c i)) (nestedPorts bits K (n+1) x)

/-- Sum over all fine inputs as well, commuting the finite hidden choices
past the public profile enumeration. This order matches a processor that
chooses the common public history before reading private cell factors. -/
theorem sum_private_and_public (values : Gadget → E) (top : ℕ)
    (exact : ∀ n, n < top → ∀ child tagged x, (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance n child tagged q).valued values).tensor x)
    (n : ℕ) (hn : n ≤ top) (x : Ports (fun q : Fin (K^n) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z : Fin (K^n) → Hidden, ((term layout bottom epoch base advance n z q).valued values).tensor
        (nestedPorts bits K n x) := by
  rw [Fintype.prod_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => sum_terms layout bottom epoch base advance values top exact n hn z x

end Diagonal.CellEntries.Outer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedSiteCharges

/-! # Charges of the actual retained site program

The site adds one flat nine-word equality and its guard for each emitted
interval. The retained program keeps its one-copy table, factor sweeps and
expanded visits. Its work area grows by the width of the previous incoming
words, in their original site-local order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Static word input, public guard nodes, stored one-copy table and resolved
one-copy sweeps of the actual site-local sparse directory. -/
def Site.staticNodes (s : Site) : ℕ :=
  (Packet.fieldList Packet.record s.rows).length +
    (Packet.fieldList (Packet.fieldList Packet.factor) s.boxes).length +
    Directory.recordNodes s.rows + Directory.tableNodes s.boxes + Directory.blockNodes s.directory.blocks

/-- Private site bits and individual visits of the expanded repeated boxes. -/
def Site.expandedLoad (s : Site) : ℕ := s.work + s.directory.visitCount

/-- The retained block list is literally the old one, with no extra lookups
from the newly appended wiring equalities. -/
theorem Site.retain_blocks (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).directory.blocks = s.directory.blocks := by
  change Directory.resolvedRows s.boxes (s.retain n cuts).rows = Directory.resolvedRows s.boxes s.rows
  have hempty : Directory.resolvedRows s.boxes (cuts.map (Slice.record s)) = [] := by
    apply Directory.resolvedRows_wires
    intro r hr id base copies stride
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    simp [Slice.record]
  rw [s.retain_rows,Directory.resolvedRows_append,hempty,List.append_nil]

private theorem tieWords (s : Site) (cuts : List Slice) :
    ((cuts.map (Slice.record s)).flatMap Packet.record).length = 9*cuts.length := by
  induction cuts with
  | nil => rfl
  | cons c cuts ih => simp [Slice.record,Packet.record,Packet.port,ih,Nat.mul_succ]

private theorem tieGuards (s : Site) (cuts : List Slice) :
    ((cuts.map (Slice.record s)).map Record.guardMassBound).sum = 1024*cuts.length := by
  induction cuts with
  | nil => rfl
  | cons c cuts ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]
    change 1024 + 1024 * cuts.length = 1024 * cuts.length + 1024
    omega

/-- Each actual emitted tie costs nine serialized words and 1,025 guard nodes.
The original row count prefix and private table packet still occur once. -/
theorem Site.staticNodes_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).staticNodes = s.staticNodes + 1034*cuts.length := by
  simp only [staticNodes,s.retain_blocks,s.retain_rows,Directory.recordNodes,Packet.fieldList,
    List.length_cons,List.flatMap_append,List.length_append,List.length_map,List.map_append,List.sum_append,
    tieWords,tieGuards]
  simp only [Site.retain]
  omega

/-- Carrying the old complete bank and factor observations adds exactly the
previous input width to the cumulative expanded budget. -/
theorem Site.expandedLoad_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).expandedLoad = s.expandedLoad + s.incoming := by
  simp only [expandedLoad,Directory.visitCount_eq,s.retain_occurrences]
  change s.work + s.incoming + s.directory.occurrences.length = _
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- The physical incoming array has one lane for every distinct incident cable
bit and attached external bit; the virtual site's self-loops appear once. -/
theorem incoming_eq_widths :
    incoming N v = incidentWidth N v + portWidth N v := by
  let wire := (Fintype.equivFin N.Edge).toEmbedding
  let port := (Fintype.equivFin P).toEmbedding
  have h := Fintype.card_congr (sourceOrder N wire port v)
  rw [Fintype.card_fin] at h
  simpa only [InputLane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,incidentWidth,portWidth]
    using h.symm

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m) (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

variable (old : p.layout.Site) {next : ℕ} (oldID : p.layout.Edge ↪ Fin ne)
  (newID : (G e p bin perm positive first q).Edge ↪ Fin next)

/-- The actual cut-descriptor enumeration has the cardinal charged at its
owning physical site, including the retained self-loop convention. -/
theorem layerCuts_length :
    (layerCuts e p bin perm binName positive first q old oldID newID portID).length =
      tieRows (G e p bin perm positive first q) (gathered e p bin perm positive first q (.inl old)) (.inl old) := by
  rw [old_tieRows e p bin perm positive first q old]
  simp [layerCuts,LayerRow]

/-- The actual sparse site-local program installed at this inherited site fits
the same cumulative fields that are propagated by the typed adaptive history. -/
theorem Site.retain_charged (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = Inherited.incoming p.layout old) (hs : s.staticNodes ≤ prior old) (he : s.expandedLoad ≤ payload old) :
    let cuts := layerCuts e p bin perm binName positive first q old oldID newID portID
    let out := s.retain (Inherited.incoming (G e p bin perm positive first q) (.inl old)) cuts
    out.staticNodes ≤ nextPrior e p bin perm positive first q prior (.inl old) ∧
      out.expandedLoad ≤ nextPayload e p bin perm positive first q payload (.inl old) := by
  dsimp only
  rw [s.staticNodes_retain,s.expandedLoad_retain,layerCuts_length,hin,incoming_eq_widths p.layout old]
  dsimp only [nextPrior,Sum.elim_inl,nextPayload]
  exact ⟨Nat.add_le_add hs (Nat.mul_le_mul_right _ (by decide)),Nat.add_le_add_right he _⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedPaidState

/-! # Persistent private state of a newly inserted paid term

The auxiliary bits are guessed first; the incident word array follows them.
The strided site fragment uses zero as its intrinsic offset and a single
private factor at local ordinal zero. Only one auxiliary string is accepted
for each incident input. These facts remain true for an empty multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing CellSparse PaidBox
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_left bits_right)

variable {n : ℕ} (w : Fin n → ℕ) (c incoming : ℕ) (starts : Fin n → ℕ)

/-- Two equal-size regions, cable-major and copy-major, of the intrinsic paid-site work bank. -/
def work := c*(∑ r,w r) + c*(∑ r,w r)

/-- Addresses of the actual cable bundles in the current incoming array. -/
def source (r : Fin n) := work w c + starts r

/-- A fresh persistent site with one local box, one layer, and the certified work extent. -/
def born (f : Factor) : Site :=
  ⟨work w c,incoming,[[f]],[(PaidBinding.fragment w c 0 0 (source w c starts) [[f]]).records]⟩

/-- The initial state exposes the true paid fragment, including its whole-bundle ties. -/
theorem directory (f : Factor) :
    (born w c incoming starts f).directory = PaidBinding.fragment w c 0 0 (source w c starts) [[f]] := by
  simp [Site.directory,Site.rows,born,PaidBinding.fragment]

/-- Every canonical incoming bundle lies in the site's current incidence area. -/
def Room : Prop := ∀ r, starts r + c*w r ≤ incoming

private theorem data_fits (room : Room w c incoming starts) (i : Fin c) (k : Fin (∑ r,w r)) :
    let b := (finSigmaFinEquiv (n := w)).symm k
    source w c starts b.1 + i.val*w b.1 + b.2.val < work w c + incoming := by
  intro b
  have h := (finProdFinEquiv (i,b.2)).isLt
  have hi : i.val*w b.1+b.2.val < c*w b.1 := by simpa [Nat.mul_comm,Nat.add_comm] using h
  have hr := room b.1
  unfold source
  omega

private theorem data_congr (room : Room w c incoming starts) {a b : ℕ → Bool}
    (h : ∀ k < work w c + incoming, a k = b k) :
    PaidBinding.data w c (source w c starts) a = PaidBinding.data w c (source w c starts) b := by
  funext i k
  exact h _ (data_fits w c incoming starts room i k)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (starts : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)

local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "f₀" => tableFactor e position a v
local notation3 "source₀" => source ws c starts
local notation3 "born₀" => born ws c incoming starts f₀
local notation3 "dir₀" => PaidBinding.fragment ws c 0 0 source₀ [[f₀]]

/-- On an arbitrary bit bank, the paid site succeeds precisely when its whole
work block is canonical. Each successful copy observes its actual paid-entry address. -/
theorem observe (bank : ℕ → Bool) :
    (born₀).observe bank = if ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t then
      some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ bank i)))) else none := by
  have hrows : (born₀).rows = (dir₀).records := by simp [Site.rows,born]
  have iff' : (∀ r ∈ (born₀).rows, r.Valid (born₀).boxes bank) ↔
      ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t := by
    rw [hrows]
    simpa only [work,born,PaidBinding.fragment,List.length_cons,List.length_nil,zero_lt_one,true_and,Nat.zero_add] using
      PaidBinding.valid_iff ws c 0 0 source₀ [[f₀]] bank
  unfold Site.observe
  by_cases h : ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t
  · have hv := iff'.2 h
    rw [ite_eq_left hv,ite_eq_left h,directory]
    exact PaidBinding.observations c 0 0 e position a v source₀ [[f₀]] bank (by rfl) (hrows ▸ hv)
  · rw [ite_eq_right (mt iff'.1 h),ite_eq_right h]

/-- Every recorded entry and validity test of a newly born paid site depends only
on its complete finite bank. This is the locality invariant needed for inheritance. -/
theorem local_born (room : Room ws c incoming starts) : (born₀).Local := by
  intro b₁ b₂ h
  have hd := data_congr ws c incoming starts room h
  have hc : PaidBinding.canonical ws c source₀ b₁ = PaidBinding.canonical ws c source₀ b₂ := by
    unfold PaidBinding.canonical
    rw [hd]
  have ht : (∀ k < work ws c, b₁ k = PaidBinding.canonical ws c source₀ b₁ k) ↔
      ∀ k < work ws c, b₂ k = PaidBinding.canonical ws c source₀ b₂ k := by
    rw [hc]
    apply forall_congr'; intro k
    apply imp_congr_right; intro hk
    rw [h k (hk.trans_le (Nat.le_add_right _ _))]
  rw [observe,observe]
  by_cases hvalid : ∀ k < work ws c, b₁ k = PaidBinding.canonical ws c source₀ b₁ k
  · rw [ite_eq_left hvalid,ite_eq_left (ht.mp hvalid)]
    congr 2
    funext i
    unfold PaidBinding.entryAt
    rw [hd]
  · rw [ite_eq_right hvalid,ite_eq_right (mt ht.mpr hvalid)]

/-- With a fixed incoming vector, all physical source reads are independent of
the current private work guess. -/
theorem data_fixed (room : Room ws c incoming starts) (input : Fin incoming → Bool)
    (g₁ g₂ : Fin (work ws c) → Bool) :
    PaidBinding.data ws c source₀ (bits g₁ input) = PaidBinding.data ws c source₀ (bits g₂ input) := by
  funext i k
  let b := (finSigmaFinEquiv (n := ws)).symm k
  let off := starts b.1 + i.val*ws b.1 + b.2.val
  have ht : off < incoming := by
    have h := data_fits ws c incoming starts room i k
    change work ws c + starts b.1 + i.val*ws b.1 + b.2.val < work ws c + incoming at h
    dsimp only [off]
    omega
  let l : Fin incoming := ⟨off,ht⟩
  have hpos : work ws c + starts b.1 + i.val*ws b.1 + b.2.val = work ws c + l.val := by
    dsimp only [l,off]
    omega
  change bits g₁ input (work ws c + starts b.1 + i.val*ws b.1 + b.2.val) =
    bits g₂ input (work ws c + starts b.1 + i.val*ws b.1 + b.2.val)
  rw [hpos]
  exact (bits_right g₁ input l).trans (bits_right g₂ input l).symm

/-- The unique choice of all intrinsic paid work bits at a fixed input. -/
noncomputable def canonicalWork (input : Fin incoming → Bool) (t : Fin (work ws c)) : Bool :=
  PaidBinding.canonical ws c source₀ (bits (fun _ : Fin (work ws c) => false) input) t.val

/-- At fixed input the actual accepted work is exactly the canonical work vector,
and its entire list is returned before any specialization of an entry. -/
theorem observe_work (room : Room ws c incoming starts) (input : Fin incoming → Bool)
    (g : Fin (work ws c) → Bool) :
    let b := bits (fun _ : Fin (work ws c) => false) input
    (born₀).observe (bits g input) =
      if g = canonicalWork c incoming e a v starts input then
        some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ b i)))) else none := by
  intro b
  let workBits := canonicalWork c incoming e a v starts input
  have hd := data_fixed c incoming e a v starts room input g (fun _ => false)
  have hc : PaidBinding.canonical ws c source₀ (bits g input) = PaidBinding.canonical ws c source₀ b := by
    unfold PaidBinding.canonical
    exact congrArg (fun f => Crossing.CellBox.stageBank (copies := c) (inputBank ws f) (c*∑ r,ws r) (src ws c)) hd
  have hcond : (∀ k < work ws c, bits g input k = PaidBinding.canonical ws c source₀ (bits g input) k) ↔
      g = workBits := by
    rw [hc]
    constructor
    · intro h
      funext k
      exact (bits_left g input k).symm.trans (h k.val k.isLt)
    · rintro rfl k hk
      exact bits_left workBits input ⟨k,hk⟩
  rw [observe]
  by_cases hg : g = workBits
  · rw [ite_eq_left (hcond.mpr hg),ite_eq_left hg]
    congr 2
    funext i
    unfold PaidBinding.entryAt
    exact congrArg (fun f => (false,some (position (⟨a,v,(fun u k => f i ((laneOrder (e.net a) v) (.inl ⟨u,k⟩))),
      (fun u k => f i ((laneOrder (e.net a) v) (.inr ⟨u,k⟩)))⟩ : e.Entry)))) hd
  · rw [ite_eq_right (mt hcond.mp hg),ite_eq_right hg]

/-- Summation over the entire fresh work block leaves exactly one observation
sequence with one genuine position per copy, for any additive interpretation. -/
theorem value_born {R : Type*} [AddCommMonoid R] (room : Room ws c incoming starts)
    (weight : List (Bool × Option ℕ) → R) (input : Fin incoming → Bool) :
    let b := bits (fun _ : Fin (work ws c) => false) input
    (born₀).value weight input =
      weight (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ b i)))) := by
  intro b
  change (∑ g : Fin (work ws c) → Bool, ((born₀).observe (bits g input)).elim 0 weight) = _
  simp_rw [observe_work c incoming e position a v starts room input]
  simp [apply_ite (fun o => Option.elim o 0 weight),b]

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedValue

/-! # Retaining the contraction of a nondeterministic private site

A site's value is the sum over its private choices. The new interval rows
determine exactly one copy of its old incident words for each successor
assignment, while the old private choices and their weights are preserved.
The reconstruction is expressed in the physical virtual-cell input order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- Pack the actual old incident words and attached exterior ports in virtual-cell order. -/
noncomputable def inputWords (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (k : Fin (incoming N v)) : Bool :=
  ((sourceOrder N edgeID portID v).symm k).elim (fun b => z b.1 b.2) (fun b => x b.1 b.2)

/-- The stored input vector returns the physical cable at its exact source ordinal. -/
theorem inputWords_wire (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (c : Incident N v) (k : Fin (N.width c.val)) :
    inputWords N edgeID portID v z x (sourceOrder N edgeID portID v (.inl ⟨c,k⟩)) = z c k := by
  rw [inputWords,(sourceOrder N edgeID portID v).symm_apply_apply]; rfl

/-- The stored input vector returns the external port at its exact source ordinal. -/
theorem inputWords_port (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (u : Attached N v) (k : Fin (bits u.val)) :
    inputWords N edgeID portID v z x (sourceOrder N edgeID portID v (.inr ⟨u,k⟩)) = x u k := by
  rw [inputWords,(sourceOrder N edgeID portID v).symm_apply_apply]; rfl

/-- A private program realizes the physical local table after summing all of its
old work bits for every cable and port input. -/
def Site.Models {R : Type*} [AddCommMonoid R] (s : Site) (hsize : s.incoming = Inherited.incoming N v)
    (weight : List (Bool × Option ℕ) → R) (table : N.Tables R) : Prop :=
  ∀ z x, s.value weight (fun k => inputWords N edgeID portID v z x (Fin.cast hsize k)) = table v z x

variable [NeZero D] {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm)

private noncomputable abbrev out := output e p bin perm positive first q

/-- Once the concrete interval cover reads the physical successor bits, retaining
the older sparse state realizes the actual old-site entry of the sewn pack.
This includes arbitrary multiplicity of successful old private assignments. -/
theorem value_retain_read (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (s : Site) (hsize : s.incoming = incoming p.layout v) (locality : s.Local)
    (weight : List (Bool × Option ℕ) → K) (models : s.Models p.layout oldID portID v hsize weight p.table)
    {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read)
    (input : Fin n → Bool) (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (hread : ∀ k, input (read k) = inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hsize k)) :
    (s.retain n cuts).value weight input =
      (out e p bin perm positive first q).layout.read (out e p bin perm positive first q).table y x (.inl v) := by
  rw [value_retain s locality cuts read cover,old_table_read]
  exact (congrArg (s.value weight) (funext hread)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
