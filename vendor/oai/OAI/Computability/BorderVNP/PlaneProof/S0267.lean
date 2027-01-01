module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0227
public import OAI.Computability.BorderVNP.PlaneProof.S0154

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochTerminalChoice

/-!
# Public motion and route choices on the terminal catalog

The finite motion list is fixed before the cover level and before any pack
arrives. Every minimizer of the computable integer score yields a physical
site output. For a cable whose addresses differ, the move is the first
aligned move in the fixed allowed list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Shortening Crossing Finset
open scoped Classical

variable {D d : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {L : ℝ} {p : Pack D P bits R}

/-- Candidate move indices that carry the source tile to the destination. -/
noncomputable def alignedIndices (L : ℝ) (d : ℕ) (x y : I → Deck (d+1)) :=
  univ.filter fun j : Fin (Fintype.card (allowedMoves I L)) =>
    y = x * reduceMove d ((Fintype.equivFin (allowedMoves I L)).symm j).val

/-- Canonical physical move names. Congruence levels with colliding candidates
resolve the tie by the fixed list order. -/
def FirstAligned (s : SiteRoutes p I d L) : Prop :=
  ∀ e he, ∀ j ∈ alignedIndices L d (reduceMove d (s.origin (p.layout.src e)))
    (reduceMove d (s.origin (p.layout.dst e))),
    Fintype.equivFin (allowedMoves I L) (s.step e he) ≤ j

/-- Reselect every active move by its public ordinal. Integral origins, active
flags and both tile histograms retain their original values. -/
noncomputable def firstRoutes (s : SiteRoutes p I d L) : SiteRoutes p I d L := by
  let candidates e := alignedIndices L d (reduceMove d (s.origin (p.layout.src e)))
    (reduceMove d (s.origin (p.layout.dst e)))
  have nonempty e (he : s.active e) : (candidates e).Nonempty := by
    refine ⟨Fintype.equivFin _ (s.step e he),?_⟩
    simpa only [candidates,alignedIndices,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]
      using s.aligned e he
  exact { origin := s.origin, active := s.active
          step := fun e he => (Fintype.equivFin _).symm ((candidates e).min' (nonempty e he))
          aligned := fun e he => (mem_filter.mp ((candidates e).min'_mem (nonempty e he))).2 }

/-- The chosen physical route has the least aligned public ordinal at each active cable. -/
theorem firstRoutes_first (s : SiteRoutes p I d L) : s.firstRoutes.FirstAligned := by
  intro e he j hj
  change Fintype.equivFin _ ((Fintype.equivFin _).symm _) ≤ j
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ hj

end Cover.SiteRoutes

namespace Epoch.Round

open Shortening Shortening.Catalog Cover Cover.Frame Crossing Finset
open scoped Classical

/-- Uniform physical realization by the minimizing motion and least aligned
move on every reached terminal pack. The coefficient and initial move budget
are chosen before the length catalog. -/
theorem terminal_catalog_minimum : ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), 4*h ≤ 1 →
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ (V : Set (SegmentType I)), V.Finite →
    ∃ (a m H : ℕ) (Cout : ℝ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
      0 ≤ Cout ∧ Nonempty (I → Fin m) ∧
      ∀ {d l D : ℕ} (η : l+1 = d+2+2*a) {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
        (p : PlacedPack D P bits R I l), p.canonical → FitsCatalog p V h →
        let moved (σ : I → Fin m) (v : p.pack.layout.Site) :=
          productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (levelCast η (p.site v))
        ∀ σ, (∀ τ, terminalScore p.pack (moved σ) p.active ≤ terminalScore p.pack (moved τ) p.active) →
        ∃ o : SiteOutput p (d+1) L (Fintype.card I*C) Cout H,
          (∀ v, reduceMove (d+1) (o.routes.origin v) = productAddress (d+1) (moved σ v)) ∧
          (∀ e, o.routes.active e ↔ p.active e ∧ productAddress (d+1) (moved σ (p.pack.layout.src e)) ≠
            productAddress (d+1) (moved σ (p.pack.layout.dst e))) ∧ o.routes.FirstAligned := by
  obtain ⟨C,hC,round⟩ := final_site_minimum
  refine ⟨C,hC,?_⟩
  intro I _ h h4
  obtain ⟨L,hL,hgen,prep⟩ := round I h
  refine ⟨L,hL,hgen,?_⟩
  intro V hV
  let S := {v : SegmentType I | v ∈ V ∧ dist v.ends.1 v.ends.2 ≤ h}
  let _ := (hV.subset (show S ⊆ V from fun _ hv => hv.1)).fintype
  let r (s : S) := dist s.val.ends.1 s.val.ends.2
  obtain ⟨a,m,N,H,u,hu,hm,run⟩ := prep r (fun _ => dist_nonneg) (fun s => by linarith [s.property.2])
    (fun s => s.property.2)
  refine ⟨a,m,H,2*N,u,hu,by positivity,hm,?_⟩
  intro d l D η P _ R bits p hcanon hfit moved σ hmin
  have htag (e : Wires p.pack p.active) : ∃ j : S,
      dist (levelCast η (p.site (p.pack.layout.src e.val))) (levelCast η (p.site (p.pack.layout.dst e.val))) = r j := by
    obtain ⟨hcap,v,hv,_,_,_,he⟩ := hfit e
    exact ⟨⟨v,hv,he.le.trans hcap⟩,(levelCast_dist η _ _).trans he.symm⟩
  choose tag ht using htag
  obtain ⟨s,hs,hch,hw,hx,hr⟩ := run d p.pack (levelCast η ∘ p.site) p.active tag ht σ hmin
  obtain ⟨hW,hX⟩ := p.final_coordinates η hcanon
  rw [hW] at hw
  rw [hX] at hx
  refine ⟨⟨s.firstRoutes,hw,hx,?_⟩,hs,hch,s.firstRoutes_first⟩
  intro ex prior payload M hold t
  apply hr ex prior payload M _ t
  have htrans {n : ℕ} (eqn : l+1 = n) : ∀ s,
      localRecords p.pack.layout ex prior payload (fun v =>
        (fun k => addressAt n (by omega) (levelCast eqn (p.site v) k)) = s) ≤ M := by
    subst n; exact hold
  exact htrans η

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBirthCharges

/-! # Exact resource accounting when a persistent seed site is born

The frozen packet and its actual private table determine the fixed costs.
Clipped-hook equalities contribute nine words and 1,025 public guard nodes
each. All paid visits resolve to the unique local table at the selected count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing BankCharges BankPacket Shortening Shortening.StaticRows
open scoped Classical

private theorem equalityCosts (rs : List Record)
    (hr : ∀ r ∈ rs, ∃ n w s t, r = .equal n w s t) :
    (rs.flatMap Packet.record).length = 9*rs.length ∧ Directory.recordNodes rs = 1025*rs.length := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨n,w,s,t,rfl⟩ := hr r List.mem_cons_self
    obtain ⟨hword,hguard⟩ := ih (fun u hu => hr u (.tail _ hu))
    constructor
    · simp [Packet.record,Packet.port,hword,Nat.mul_succ]
    · change Directory.recordNodes ([Record.equal n w s t] ++ rs) = _
      rw [Directory.recordNodes_append,hguard]
      simp [Directory.recordNodes,Record.guardMassBound,Nat.mul_succ,Nat.add_comm]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The complete intrinsic site directory created by a frozen seed template
with appended clipped equalities. The formulas hold for all installed bit
addresses and every attained count vector. -/
theorem Site.birth_metrics (s : Site) (position : e.Entry → ℕ) (first : Fin D × Bool)
    (v : TemplateSite e) (x : (format e first v).1 → ℕ) (extra : List Record) (j : ℕ) (h : Fin e.count → ℕ)
    (hb : s.boxes = metadata e position v)
    (hr : s.rows = (format e first v).2.map (RecordCode.read x) ++ extra)
    (he : ∀ r ∈ extra, ∃ n w a b, r = .equal n w a b)
    (hx : ResolvedOperands e position first s.boxes h v x) :
    s.staticNodes = InheritedBank.staticLoad e first v + 1034*extra.length ∧
      s.expandedLoad = s.work + bankUses e j h v := by
  let rs := (format e first v).2.map (RecordCode.read x)
  let bs := Directory.resolvedRows s.boxes rs
  have none : Directory.resolvedRows s.boxes extra = [] := by
    apply Directory.resolvedRows_wires
    intro r hm id b c st
    obtain ⟨n,w,a,d,rfl⟩ := he r hm
    simp
  have blocks : s.directory.blocks = bs := by
    change Directory.resolvedRows s.boxes s.rows = _
    rw [hr,Directory.resolvedRows_append,none,List.append_nil]
  have words := encoded_words e position first v x
  change (Packet.fieldList Packet.record rs).length +
    (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length = wordCount e first v at words
  obtain ⟨hw,hg⟩ := equalityCosts extra he
  have wg : (Packet.fieldList Packet.record s.rows).length = (Packet.fieldList Packet.record rs).length + 9*extra.length := by
    rw [hr]
    simp only [Packet.fieldList,List.length_cons,List.flatMap_append,List.length_append,hw,rs]
    omega
  have g : Directory.recordNodes s.rows = guardNodes e first v + 1025*extra.length := by
    rw [hr,Directory.recordNodes_append,emitted_recordNodes,hg]
  have t : Directory.tableNodes s.boxes = stored e v := hb ▸ emitted_tableNodes e position v
  obtain ⟨hs,hv⟩ := emitted_blocks e position first s.boxes j h v x hx
  change Directory.blockNodes bs = _ at hs
  change (bs.map fun b => b.copies*b.factors.length).sum = _ at hv
  constructor
  · rw [staticNodes,wg,g,t,blocks,hs,hb,InheritedBank.staticLoad]
    omega
  · rw [expandedLoad,Directory.visitCount,blocks,hv]

namespace PaidSite

variable (position : e.Entry → ℕ) (first : Fin D × Bool) (a : Fin e.count) (v : (e.net a).Site)
  (j : ℕ) (h : Fin e.count → ℕ) (incoming : ℕ)
  (starts : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)) → ℕ)

/-- The actual intrinsic paid birth directory has its fixed sparse template
cost and the exact copy-dependent work/visit volume of the physical output. -/
theorem born_charges :
    let w := PaidBox.widths (e.net a) v
    let born := born w (h a) incoming starts (PaidBox.tableFactor e position a v)
    let site : TemplateSite e := .inr (.inr ⟨a,v⟩)
    born.staticNodes = InheritedBank.staticLoad e first site ∧ born.expandedLoad = volume e j h site := by
  intro w state site
  let x := PaidBinding.fields w (h a) 0 0 (source w (h a) starts)
  have hb : state.boxes = metadata e position site := rfl
  have hr : state.rows = (format e first site).2.map (RecordCode.read x) ++ [] := by
    simp [state,Site.rows,born,PaidBinding.fragment,x,site,format,w]
  have hx : ResolvedOperands e position first state.boxes h site x := ⟨rfl,rfl⟩
  obtain ⟨hs,he⟩ := state.birth_metrics e position first site x [] j h hb hr (by simp) hx
  refine ⟨by simpa using hs,he.trans ?_⟩
  change (h a*(∑ r,w r)+h a*(∑ r,w r)) + h a = h a*(1+2*(∑ r,w r))
  ring

end PaidSite

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedProfileState

/-! # Intrinsic origin and terminal states at birth

A newly inserted profile site stores one concrete packet block. An origin
checks its spokes, while a terminal adds the one hook row per cable of its
oriented pool. A virtual singleton owner gives both blocks their physical
site-local addresses before they are carried into further combining steps.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- Work allocation used by the virtual address pass for newly inserted profile sites. -/
noncomputable def workAt : (G e p bin perm positive first q).Site → ℕ
  | .inl _ => 0
  | .inr ⟨a,v⟩ => BankCharges.volume e (blocks p.layout bin perm m a) (q a).val v

variable (a : S) {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- Numeric profile operands installed by the site's virtual singleton cell. -/
noncomputable def raw := physicalRaw e p bin perm positive first q a id
  (workAt e p bin perm positive first q) siteID edgeID portID (fun _ => 0)

/-- One native origin block, with the selected first spoke and the fixed histogram. -/
noncomputable def originSite : Site :=
  let v := seedSite e p bin perm positive first q a (.inl ())
  let tape := emitted e first (raw e p bin perm positive first q a siteID edgeID portID) (.inl ())
  ⟨workAt e p bin perm positive first q v,incoming (G e p bin perm positive first q) v,[],[tape]⟩

variable (binName : S → ℕ)

/-- Charged cables at the terminal, in the allocator's stable physical cable order. -/
noncomputable def eligible (d : Fin D) : List {z : p.layout.Edge // bin z = some (perm d a)} :=
  let key := fun z : {z : p.layout.Edge // bin z = some (perm d a)} => Fintype.equivFin p.layout.Edge z.val
  letI := LinearOrder.lift' key ((Fintype.equivFin _).injective.comp Subtype.val_injective)
  Finset.univ.sort

omit [NeZero D] [Field K] [Fintype P] [Fintype S] in
/-- The physical cable numbers strictly increase through the complete hook enumeration. -/
theorem eligible_increasing (d : Fin D) :
    (eligible p bin perm a d).Pairwise (fun u v => cableName p.layout u.val < cableName p.layout v.val) := by
  let key := fun z : {z : p.layout.Edge // bin z = some (perm d a)} => Fintype.equivFin p.layout.Edge z.val
  let _ := LinearOrder.lift' key ((Fintype.equivFin _).injective.comp Subtype.val_injective)
  exact (Finset.sortedLT_sort (Finset.univ : Finset {z : p.layout.Edge // bin z = some (perm d a)})).pairwise

omit [NeZero D] [Field K] [Fintype P] [Fintype S] in
private theorem mem_eligible (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) :
    z ∈ eligible p bin perm a d := by
  simp [eligible]

/-- For this orientation there is exactly one hook of each old matched cable at the terminal. -/
noncomputable def hookRows (t : Fin D × Bool) : List Record :=
  (eligible p bin perm a t.1).map fun z =>
    terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
      siteID edgeID portID binName t.1 z (decide (positive z.val = t.2))

/-- One native terminal block: selector, feeder and padding checks, followed by its
actual clipped hook rows in public old-cable order. -/
noncomputable def terminalSite (t : Fin D × Bool) : Site :=
  let v := seedSite e p bin perm positive first q a (.inr (.inl t))
  let tape := emitted e first (raw e p bin perm positive first q a siteID edgeID portID) (.inr (.inl t))
  ⟨workAt e p bin perm positive first q v,incoming (G e p bin perm positive first q) v,[],
    [tape ++ hookRows e p bin perm positive first q a siteID edgeID portID binName t]⟩

/-- The compact terminal hook block has one row per eligible old cable. -/
theorem hookRows_length (t : Fin D × Bool) :
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length =
      Fintype.card {z : p.layout.Edge // bin z = some (perm t.1 a)} := by
  simp [hookRows,eligible]

/-- Validity of this native per-terminal row list is precisely validity of the
physical hook rows whose decoded direction and sign select this terminal. -/
theorem hookRows_valid_iff (siteName : p.layout.Site → ℕ) (t : Fin D × Bool)
    (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ hookRows e p bin perm positive first q a siteID edgeID portID binName t,r.Valid boxes bank) ↔
      ∀ d z src, let row := endpointRecord p.layout bin perm m binName siteName positive a d z src
        (d,row.side) = t → (terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
          siteID edgeID portID binName d z src).Valid boxes bank := by
  rcases t with ⟨d,side⟩
  simp only [hookRows,List.forall_mem_map,mem_eligible,true_implies]
  constructor
  · intro h d' z src he
    obtain rfl : d' = d := congrArg Prod.fst he
    have hv : (if src then positive z.val else !(positive z.val)) = side := congrArg Prod.snd he
    have hs : decide (positive z.val = side) = src := by
      cases src <;> cases hz : positive z.val <;> cases side <;> simp_all
    simpa only [hs] using h z
  · intro h z
    apply h d z (decide (positive z.val = side))
    refine Prod.ext ?_ ?_
    · rfl
    change (if decide (positive z.val = side) then positive z.val else !(positive z.val)) = side
    cases hz : positive z.val <;> cases side <;> decide

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end
