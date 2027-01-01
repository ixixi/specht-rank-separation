module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0143
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import Mathlib.Data.Nat.Bits
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0116
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0127
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0137

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzSubdivisionCounts

/-!
# Site loads during geodesic subdivision

The table for each hop sends records to one fixed offset of the initial
tile. Consequently the fan-in and fan-out are bounded independently of
the congruence level, for both public records and expanded bit slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset

section Arrays

variable {G S J : Type*} [Group G] [Fintype S] [Fintype J]

/-- Charge each wire at its initial tile and separate the charges by move type. -/
def sourceMass (rows : G → S → ℝ) (g : G) : ℝ := ∑ s, rows g s

/-- Reassign one copy of each record to each prescribed segment slot, preserving its mass. -/
def slotMass (rows : G → S → ℝ) (offset : S × J → G) (b : G) : ℝ :=
  ∑ t : S × J, rows (b * (offset t)⁻¹) t.1

/-- Bounded initial load per tile implies bounded load at every fixed slot type. -/
theorem slotMass_le_max (rows : G → S → ℝ) (offset : S × J → G) {M : ℝ}
    (hpos : ∀ g s, 0 ≤ rows g s) (hM : ∀ g, sourceMass rows g ≤ M) (b : G) :
    slotMass rows offset b ≤ Fintype.card (S × J) * M := by
  calc
    _ ≤ ∑ _t : S × J, M := by
      apply sum_le_sum
      intro t _
      exact (single_le_sum (fun s _ => hpos _ s) (mem_univ t.1)).trans (hM _)
    _ = _ := by simp

/-- Squared midpoint loads are bounded using Cauchy–Schwarz and the fact that every
fixed carry acts as a permutation of the tile names. -/
theorem slotMass_energy [Fintype G] (rows : G → S → ℝ) (offset : S × J → G)
    (hpos : ∀ g s, 0 ≤ rows g s) :
    ∑ b, (slotMass rows offset b)^2 ≤
      (Fintype.card (S × J) : ℝ)^2 * ∑ a, (sourceMass rows a)^2 := by
  let T := Fintype.card (S × J)
  have term (b : G) (t : S × J) : rows (b*(offset t)⁻¹) t.1 ^ 2 ≤ sourceMass rows (b*(offset t)⁻¹)^2 :=
    pow_le_pow_left₀ (hpos _ _) (single_le_sum (fun s _ => hpos _ s) (mem_univ t.1)) 2
  calc
    _ ≤ ∑ b, (T:ℝ) * ∑ t : S × J, sourceMass rows (b*(offset t)⁻¹)^2 := by
      apply sum_le_sum
      intro b _
      calc
        _ ≤ (T:ℝ) * ∑ t : S × J, rows (b*(offset t)⁻¹) t.1 ^ 2 := by
          simpa only [T,slotMass,card_univ] using (sq_sum_le_card_mul_sum_sq
            (s := (univ : Finset (S × J))) (f := fun t => rows (b*(offset t)⁻¹) t.1))
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => term b t)) (Nat.cast_nonneg _)
    _ = (T:ℝ) * ∑ t : S × J, ∑ b : G, sourceMass rows (b*(offset t)⁻¹)^2 := by
      rw [← mul_sum, sum_comm]
    _ = _ := by
      have he (t : S × J) : (∑ b : G, sourceMass rows (b*(offset t)⁻¹)^2) =
          ∑ b : G, sourceMass rows b^2 :=
        Equiv.sum_comp (Equiv.mulRight ((offset t)⁻¹)) (fun b => sourceMass rows b ^ 2)
      simp_rw [he]
      simp [T,pow_two,mul_assoc]

variable {E : Type*} [Fintype E]

/-- Populate the public rows by grouping the actual wires by source tile and chosen move. -/
noncomputable def sourceRows (atTile : E → G) (move : E → S) (charge : E → ℝ) (a : G) (s : S) : ℝ := by
  classical
  exact ∑ e, if atTile e = a ∧ move e = s then charge e else 0

omit [Group G] [Fintype S] [Fintype J] in
/-- Nonnegative wire charges give nonnegative public rows. -/
theorem sourceRows_nonneg (atTile : E → G) (move : E → S) {charge : E → ℝ} (hc : ∀ e, 0 ≤ charge e) :
    ∀ a s, 0 ≤ sourceRows atTile move charge a s := by
  classical
  exact fun _ _ => sum_nonneg fun e _ => by split_ifs <;> simp_all

omit [Group G] [Fintype J] in
/-- Grouping by move preserves the source count. -/
theorem sourceMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ) (a : G) :
    sourceMass (sourceRows atTile move charge) a = ∑ e, if atTile e = a then charge e else 0 := by
  classical
  simp only [sourceMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : atTile e = a <;> simp [h]

/-- The histogram with carries counts exactly the wires whose actual slot lands at the
specified tile. -/
theorem slotMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ)
    (offset : S × J → G) (b : G) :
    slotMass (sourceRows atTile move charge) offset b =
      ∑ e, ∑ j : J, if atTile e * offset (move e,j) = b then charge e else 0 := by
  classical
  simp only [slotMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (move e)]
  · simp [eq_mul_inv_iff_mul_eq]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

end Arrays

open BorderVNP.Epoch
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- Exact histogram of physical midpoints, with wires indexed by their actual start and move. -/
theorem midpoint_histogram {E : Type*} [Fintype E] (d : ℕ) (a : E → I → gamma 1)
    (s : E → allowedMoves I L) (charge : E → ℝ) (b : I → Deck (d+1)) :
    slotMass (sourceRows (fun e => reduceMove d (a e)) s charge)
      (fun t : Hop I L h => reduceMove d (hopCarry t (1/2))) b =
    ∑ e, ∑ j : Fin (hopCount L h), if productAddress d (productProjection (d+1)
      (translatePoint (a e) (hopPosition (s e,j) (1/2)))) = b then charge e else 0 := by
  classical
  simp_rw [hopAddress]
  exact slotMass_rows _ _ _ _ _

/-- Midpoint concentration after subdivision is bounded by the site-incidence concentration
times the fixed catalog size. Incoming endpoint incidences may also be charged in `ends`. -/
theorem initial_concentration_le (d : ℕ) (rows : (I → Deck (d+1)) → allowedMoves I L → ℝ)
    (ends : (I → Deck (d+1)) → ℝ) (hpos : ∀ a s, 0 ≤ rows a s)
    (he : ∀ a, sourceMass rows a ≤ ends a) :
    Real.sqrt (Fintype.card (I → Deck (d+1))) *
      Real.sqrt (∑ b, (slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t (1/2))) b)^2) ≤
    Fintype.card (Hop I L h) * (Real.sqrt (Fintype.card (I → Deck (d+1))) *
      Real.sqrt (∑ a, (ends a)^2)) := by
  have hsum : (∑ a, (sourceMass rows a)^2) ≤ ∑ a, (ends a)^2 :=
    sum_le_sum (fun a _ => pow_le_pow_left₀ (sum_nonneg (fun s _ => hpos a s)) (he a) 2)
  have hz := (slotMass_energy rows (fun t : Hop I L h => reduceMove d (hopCarry t (1/2))) hpos).trans
    (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  have hroot := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hroot
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)

/-- Retaining the old tile records and adding the new first-end, equality-site and last-end
records costs a level-independent multiple of the input per-tile bound. The same proof
applies with expanded records charged by their slot widths. -/
theorem subdivision_tile_load_le (d : ℕ) (rows : (I → Deck (d+1)) → allowedMoves I L → ℝ)
    (retained : (I → Deck (d+1)) → ℝ) {M : ℝ} (hpos : ∀ a s, 0 ≤ rows a s)
    (he : ∀ a, sourceMass rows a ≤ M) (hr : ∀ a, retained a ≤ M) (b : I → Deck (d+1)) :
    retained b + slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t 0)) b +
      slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t 0)) b +
      slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t 1)) b ≤
      (1 + 3*(Fintype.card (Hop I L h) : ℝ))*M := by
  have hs (f : ℝ) := slotMass_le_max rows (fun t : Hop I L h => reduceMove d (hopCarry t f)) hpos he b
  linarith only [hr b,hs 0,hs 1]

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryWire

/-! # Typed sparse packets at the team-to-private boundary

Lists are prefixed by their numbers of entries. All natural fields are binary
records. Box contents occur once in the directory, independent of the number
of times or copies in which a box is visited. External wire values occupy a
separate private input stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- Length followed by the concatenation of the elements' word sequences. -/
def fieldList {α : Type} (enc : α → List ℕ) (xs : List α) : List ℕ :=
  xs.length :: xs.flatMap enc

/-- Three word fields for a possibly strided assignment-bank port. -/
def port (p : Port) : List ℕ := [p.base,p.copyStride,p.laneStride]

/-- One profile route uses two scalar fields and two ports. -/
def route (r : Route) : List ℕ := [r.term,r.lanes] ++ port r.original ++ port r.compact

/-- One length-prefixed vector of scalar words. -/
def vector (xs : List ℕ) : List ℕ := xs.length :: xs

/-- Tagged representation of one private factor, including its one-copy table. -/
def factor : Factor → List ℕ
  | .truth ws rs => [0] ++ vector ws ++ vector (rs.map Bool.toNat)
  | .sign ws rs => [1] ++ vector ws ++ vector (rs.map Bool.toNat)
  | .gadget ws rs => [2] ++ vector ws ++ vector rs
  | .unary i p => [3,i] ++ port p

/-- Tagged representation of a public sparse record. -/
def record : Record → List ℕ
  | .zero c l p => [0,c,l] ++ port p
  | .equal c l p q => [1,c,l] ++ port p ++ port q
  | .box id base c stride => [2,id,base,c,stride]
  | .profile c p w hist rs => [3,c] ++ port p ++ [w] ++ vector hist ++ fieldList route rs

/-- Complete compact word input to the private evaluator. -/
def words (D : Directory) (privateWires : ℕ) : List ℕ :=
  [privateWires] ++ fieldList (fieldList factor) D.boxes ++ fieldList record D.records ++
    fieldList vector D.reportedCounts

/-- Actual bit framing consumed by the private stack machine. -/
def bits (D : Directory) (privateWires : ℕ) : List Bool :=
  CellMacro.Generator.records ((words D privateWires).map Nat.bits)

/-- The single packed burst delimits the typed packet and leaves external
assignment bits in their physical stack order. -/
def input (D : Directory) (privateWires : ℕ) (external : List Bool) : List Bool :=
  RationalHitting.StackLanguage.codeWord (bits D privateWires) ++ external

/-- A word parser may consume a prefix and return the untouched suffix. -/
abbrev Parser (α : Type) := List ℕ → Option (α × List ℕ)

/-- Read a scalar from the stream. -/
def scalar : Parser ℕ
  | [] => none
  | x::xs => some (x,xs)

/-- Run an element parser exactly the indicated number of times. -/
def many {α : Type} (p : Parser α) : ℕ → Parser (List α)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (a,xs) ← p xs
    let («as»,xs) ← many p n xs
    return (a::«as»,xs)

/-- Parse a length-prefixed list without consuming following fields. -/
def list {α : Type} (p : Parser α) : Parser (List α) := fun xs => do
  let (n,xs) ← scalar xs
  many p n xs

private theorem many_append {α : Type} (enc : α → List ℕ) (p : Parser α)
    (h : ∀ a rest, p (enc a ++ rest) = some (a,rest)) («as» : List α) (rest : List ℕ) :
    many p «as».length («as».flatMap enc ++ rest) = some («as»,rest) := by
  induction «as» with
  | nil => rfl
  | cons a «as» ih => simp [many, List.append_assoc, h, ih]

/-- Exact prefix/suffix behavior of a framed list parser. -/
theorem list_append {α : Type} (enc : α → List ℕ) (p : Parser α)
    (h : ∀ a rest, p (enc a ++ rest) = some (a,rest)) («as» : List α) (rest : List ℕ) :
    list p (fieldList enc «as» ++ rest) = some («as»,rest) := by
  simpa [list,fieldList,scalar] using many_append enc p h «as» rest

private theorem vector_append (xs rest : List ℕ) :
    list scalar (vector xs ++ rest) = some (xs,rest) := by
  simpa [fieldList,vector] using list_append (fun a : ℕ => [a]) scalar (fun _ _ => rfl) xs rest

/-- Decode a three-word port. -/
def readPort : Parser Port
  | a::b::c::xs => some (⟨a,b,c⟩,xs)
  | _ => none

private theorem port_append (p : Port) (rest : List ℕ) : readPort (port p ++ rest) = some (p,rest) := rfl

/-- Decode both ports and scalar fields of a route. -/
def readRoute : Parser Route
  | t::l::xs => do
    let (p,xs) ← readPort xs
    let (q,xs) ← readPort xs
    return (⟨t,l,p,q⟩,xs)
  | _ => none

private theorem route_append (r : Route) (rest : List ℕ) : readRoute (route r ++ rest) = some (r,rest) := by
  simp [readRoute, route, List.append_assoc, port_append]

private def booleans (xs : List ℕ) : Option (List Bool) :=
  xs.mapM fun x => if x = 0 then some false else if x = 1 then some true else none

private theorem booleans_map (xs : List Bool) : booleans (xs.map Bool.toNat) = some xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [booleans] at ih ⊢ <;> rw [ih] <;> rfl

/-- Reject unknown factor tags and Boolean rows with non-Boolean scalar words. -/
def readFactor : Parser Factor
  | 0::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.truth ws (← booleans rs),xs)
  | 1::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.sign ws (← booleans rs),xs)
  | 2::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.gadget ws rs,xs)
  | 3::i::xs => do
    let (p,xs) ← readPort xs
    return (.unary i p,xs)
  | _ => none

private theorem factor_append (f : Factor) (rest : List ℕ) : readFactor (factor f ++ rest) = some (f,rest) := by
  cases f <;> simp [readFactor,factor,List.append_assoc,vector_append,booleans_map,port_append]

/-- Decode a sparse record and retain all following words. -/
def readRecord : Parser Record
  | 0::c::l::xs => do
    let (p,xs) ← readPort xs
    return (.zero c l p,xs)
  | 1::c::l::xs => do
    let (p,xs) ← readPort xs
    let (q,xs) ← readPort xs
    return (.equal c l p q,xs)
  | 2::id::base::c::stride::xs => some (.box id base c stride,xs)
  | 3::c::xs => do
    let (p,xs) ← readPort xs
    let (w,xs) ← scalar xs
    let (hist,xs) ← list scalar xs
    let (rs,xs) ← list readRoute xs
    return (.profile c p w hist rs,xs)
  | _ => none

private theorem record_append (r : Record) (rest : List ℕ) : readRecord (record r ++ rest) = some (r,rest) := by
  cases r <;> simp [readRecord,record,List.append_assoc,port_append,scalar,vector_append,list_append route _ route_append]

/-- Decode the public row stream, private one-copy descriptions, and reported
subtotal addresses. A well-formed packet has no trailing words. -/
def parse : List ℕ → Option (ℕ × Directory) := fun xs => do
  let (priv,xs) ← scalar xs
  let (boxes,xs) ← list (list readFactor) xs
  let (rs,xs) ← list readRecord xs
  let (reports,xs) ← list (list scalar) xs
  if xs.isEmpty then return (priv,⟨boxes,rs,reports⟩) else none

/-- The parser recovers the complete original directory, with all offsets and multiplicities. -/
theorem parse_words (D : Directory) (priv : ℕ) : parse (words D priv) = some (priv,D) := by
  have hbox := list_append factor readFactor factor_append
  have h1 := list_append (fieldList factor) (list readFactor) hbox D.boxes
  have h2 := list_append record readRecord record_append D.records
  have h3 := list_append vector (list scalar) vector_append D.reportedCounts []
  simp [parse,words,List.append_assoc,scalar,h1,h2] at *
  exact h3 ▸ rfl

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochPhysicalMidpoints

/-!
# Actual midpoint support of the three classes of output cables

The input direction bins may use any geodesic midpoints of the moved cables.
The output tile names use the chosen quotient midpoints of the physical
output endpoints. The proof therefore also covers nonunique geodesics in a
quotient. Each hook is compared to its own original lifted endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m d : ℕ} [NeZero D] {K : Type*} [Field K]
    {P : Type*} {bits : P → ℕ} {I B : Type} [Fintype I] [Fintype B]

variable (p : Pack D P bits K) (bin : p.layout.Edge → Option (((I → Deck (d+1)) × B)))
    (perm : Fin D → Equiv.Perm (((I → Deck (d+1)) × B))) (e : PaidIdentity K D m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)

/-- Genuine quotient midpoint of a physical sewn output cable. -/
noncomputable def Placement.outputMidpoint (x : (physical p bin perm e positive q).Edge) :=
  let N := physical p bin perm e positive q
  let s := g.postSites p bin perm e positive q
  surfaceMidpoint (s (N.src x)) (s (N.dst x))

/-- The actual midpoints of new hooks and internal profile cables are at
bounded distance from the common seed center. -/
theorem Placement.new_midpoints_near_center {h ν : ℝ} (hν : 0 ≤ ν) (fits : g.fits p bin perm positive h ν) :
    let t := partition p.layout bin perm m
    let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
    (∀ a (k : (layout p.layout bin perm m).CutPorts (t.part a)),
      dist (g.outputMidpoint p bin perm e positive q (.inl (t.includePort a k)))
        (g.project a (g.chart a).center) ≤ 2*h + ν/8*h) ∧
    ∀ a (x : (G a).Edge), dist (g.outputMidpoint p bin perm e positive q (.inr (.inr ⟨a,x⟩)))
      (g.project a (g.chart a).center) ≤ 2*h := by
  let t := partition p.layout bin perm m
  let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
  let N := physical p bin perm e positive q
  let pos := g.postSites p bin perm e positive q
  let mid := g.outputMidpoint p bin perm e positive q
  let site (a : ((I → Deck (d+1)) × B)) (v : (G a).Site) := g.project a ((g.chart a).atSite ((G a).position v))
  have halves (x : N.Edge) : dist (mid x) (pos (N.src x)) = dist (pos (N.src x)) (pos (N.dst x)) / 2 ∧
      dist (mid x) (pos (N.dst x)) = dist (pos (N.src x)) (pos (N.dst x)) / 2 := surfaceMidpoint_dist _ _
  constructor
  · intro a k
    let x : N.Edge := .inl (t.includePort a k)
    have hs : pos (N.src x) = g.project a (g.lift a k) := by rw [g.projects]; cases k <;> rfl
    have hd : pos (N.dst x) = site a ((G a).attach k) := by
      change t.parallelSites G site ((t.parallel G).attach (t.includePort a k)) = _
      exact congrArg (t.parallelSites G site) (t.attach_include G a k)
    have hm := (halves x).2
    rw [hs,hd,dist_comm (g.project a (g.lift a k))] at hm
    have hd0 := (g.chart a).hook_midpoint_distance (fits.1 a).1 (g.project a) (g.nonexpanding a) _
      ((G a).in_ball ((G a).attach k)) _ _ (fits.2 a k) hm.le
    have hν8 : 0 ≤ ν/8 := by positivity
    have hh := mul_le_mul_of_nonneg_left (fits.1 a).2 hν8
    linarith only [hd0,(fits.1 a).2,hh]
  · intro a x
    let y : N.Edge := .inr (.inr ⟨a,x⟩)
    have hd0 := (g.chart a).internal_midpoint_distance (fits.1 a).1 (g.project a) (g.nonexpanding a)
      _ _ ((G a).in_ball ((G a).src x)) ((G a).in_ball ((G a).dst x)) (halves y).1.le
    linarith only [hd0,(fits.1 a).2]

/-- All three midpoint support implications required by the second row of
(6.3) follow from the chart fit and the actual tile addresses of input
midpoints and seed centers. The neighborhood sizes are uniform in the depth. -/
theorem physical_midpoint_support (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ M : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset (((I → Deck (d+1)) × B)),
      (∀ o, (near o).card ≤ M * Fintype.card B) ∧
      (∀ a, (univ.filter fun o => a ∈ near o).card ≤ M) ∧
      ∀ {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option (((I → Deck (d+1)) × B))) (perm : Fin D → Equiv.Perm (((I → Deck (d+1)) × B)))
        (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
      g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)) (addr : p.layout.Edge → ((I → Deck (d+1)) × B)),
      (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ q : Counts e p bin perm,
      let t := partition p.layout bin perm m
      let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
      (∀ o (c : {c : (layout p.layout bin perm m).Edge // c ∉ t.selected}),
        g.inTile p bin perm e positive q tile o (.inr (.inl c)) → addr c.val.1 ∈ near o) ∧
      (∀ o a k, g.inTile p bin perm e positive q tile o (.inl (t.includePort a k)) → perm 0 a ∈ near o) ∧
      ∀ o a x, g.inTile p bin perm e positive q tile o (.inr (.inr ⟨a,x⟩)) → perm 0 a ∈ near o := by
  obtain ⟨M,hM⟩ := quotient_seed_neighbors (I := I) (B := B) (2*h + ν/8*h)
  refine ⟨M,?_⟩
  intro d
  obtain ⟨near,hin,hout,hmem⟩ := hM d
  refine ⟨near,hin,hout,?_⟩
  intro P bits p bin perm positive g fits oldMid addr hbin hctr q t tile
  have hr : 0 ≤ ν/8*h := by positivity
  let mid := g.outputMidpoint p bin perm e positive q
  have seed (a : ((I → Deck (d+1)) × B)) (x : (physical p bin perm e positive q).Edge)
      (hd : dist (mid x) (g.project a (g.chart a).center) ≤ 2*h + ν/8*h) :
      perm 0 a ∈ near (tile x) := by
    have H := hmem _ _ ((dist_comm _ _).le.trans hd) (perm 0 a).2
    rw [←hctr a] at H
    exact H
  have hdist := g.new_midpoints_near_center p bin perm e positive q hν fits
  constructor
  · intro o c hc
    obtain ⟨hc,_,rfl⟩ := hc
    have hact : (bin c.val.1).isSome = true := hc
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hact
    obtain ⟨he,ht,hd⟩ := hbin _ _ ha
    let x : (physical p bin perm e positive q).Edge := .inr (.inl c)
    have hm : dist (mid x) (g.old (p.layout.src c.val.1)) =
        dist (g.old (p.layout.src c.val.1)) (g.old (p.layout.dst c.val.1))/2 := (surfaceMidpoint_dist _ _).1
    have htri := dist_triangle (oldMid c.val.1) (g.old (p.layout.src c.val.1)) (mid x)
    rw [dist_comm (g.old (p.layout.src c.val.1)) (mid x),hm] at htri
    have hclose : dist (oldMid c.val.1) (mid x) ≤ 2*h + ν/8*h := by
      linarith only [htri,hd,g.bin_length _ _ ha,(fits.1 a).2,hr]
    have H := hmem _ _ hclose a.2
    rw [← ht] at H
    simpa only [he] using H
  · constructor
    · intro o a k hc
      rw [←hc.2.2]; exact seed _ _ (hdist.1 a k)
    · intro o a x hc
      rw [←hc.2.2]; exact seed _ _ ((hdist.2 a x).trans (by linarith only [hr]))

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverSiteRoundingSelection

/-!
# Choosing the final rounding motion of an epoch

The motion list is chosen using only the fixed finite set of lengths. For
any later pack, a joint choice of one listed motion per factor has rounded
nonlocal bit count bounded by a host constant times total charged length.
Zero-length segments contribute no failures, and all wires use the same
joint motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame

/-- The failure of simultaneous site rounding on the product surface. -/
noncomputable def productRoundingFailure {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) : ℝ := by
  classical
  exact if (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) then 0 else 1

private theorem product_failure_le {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) :
    productRoundingFailure d x y ≤ ∑ i, roundingFailure d (x i) (y i) := by
  classical
  have hnon (i : Fin q) : 0 ≤ roundingFailure d (x i) (y i) := by
    unfold roundingFailure; split <;> norm_num
  unfold productRoundingFailure
  split_ifs with h
  · exact sum_nonneg fun i _ => hnon i
  · obtain ⟨i,hi⟩ : ∃ i, roundedSite d (x i) ≠ roundedSite d (y i) := by
      by_contra! hall
      exact h (funext hall)
    have hb := single_le_sum (fun k _ => hnon k) (mem_univ i)
    simpa [roundingFailure,hi] using hb

/-- A table chosen before the input network bounds the nonlocal charged width after
rounding. One selected product motion is applied to every endpoint of every wire. -/
theorem exists_rounding_choice : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hclear : ∀ i, Clears (u i) a),
      ∀ {W : Type*} [Fintype W] (q d : ℕ) (lengthClass : W → L) (width : W → ℝ),
        (∀ j, 0 ≤ width j) →
        ∀ x y : W → Fin q → Surface (d+1+2*a),
        (∀ j k, dist (x j k) (y j k) ≤ r (lengthClass j)) →
        ∃ σ : Fin q → Fin m,
          (∑ j, width j * productRoundingFailure d
            (fun k => surfaceMotion (hclear (σ k)) (d+1) (x j k))
            (fun k => surfaceMotion (hclear (σ k)) (d+1) (y j k))) ≤
          q*C * ∑ j, width j * r (lengthClass j) := by
  classical
  obtain ⟨C,hC,table⟩ := finite_rounding_motions
  refine ⟨C,hC,?_⟩
  intro L _ r hr hsmall
  let Pos := {l : L // 0 < r l}
  obtain ⟨a,m,w,u,hclear,hw,hw1,law⟩ := table (fun l : Pos => r l.val)
    (fun l => l.property) (fun l => hsmall l.val)
  refine ⟨a,m,u,hclear,?_⟩
  intro W _ q d lengthClass width hwid x y hdist
  let p (i : Fin m) : ℝ := w i
  have hp (i : Fin m) : 0 ≤ p i := by unfold p; exact_mod_cast (hw i).le
  have hp1 : ∑ i, p i = 1 := by unfold p; exact_mod_cast hw1
  let prob (σ : Fin q → Fin m) : ℝ := ∏ k, p (σ k)
  have hpσ (σ : Fin q → Fin m) : 0 ≤ prob σ := prod_nonneg fun k _ => hp _
  have htotal : ∑ σ, prob σ = 1 := by
    simp [prob, ← Fintype.prod_sum, hp1]
  let X (j : W) (k : Fin q) (i : Fin m) := surfaceMotion (hclear i) (d+1) (x j k)
  let Y (j : W) (k : Fin q) (i : Fin m) := surfaceMotion (hclear i) (d+1) (y j k)
  let F (j : W) (k : Fin q) (i : Fin m) := roundingFailure d (X j k i) (Y j k i)
  let U (j : W) (σ : Fin q → Fin m) :=
    productRoundingFailure d (fun k => X j k (σ k)) (fun k => Y j k (σ k))
  have hfactor (j : W) (k : Fin q) : ∑ i, p i * F j k i ≤ C*r (lengthClass j) := by
    by_cases h : r (lengthClass j) = 0
    · have he : x j k = y j k := dist_le_zero.mp (h ▸ hdist j k)
      simp [F,X,Y,roundingFailure,he,h]
    · exact law ⟨_,(hr _).lt_of_ne' h⟩ d (x j k) (y j k) (hdist j k)
  have hwire (j : W) : ∑ σ, prob σ * U j σ ≤ (q:ℝ)*C*r (lengthClass j) := by
    calc
      _ ≤ ∑ σ, prob σ * ∑ k, F j k (σ k) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (product_failure_le _ _ _) (hpσ σ)
      _ = ∑ k, ∑ i, p i * F j k i := by
        simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl
        intro k _
        exact Epoch.single_moment (fun (_ : Fin q) => p) (fun _ => hp1) k (F j k)
      _ ≤ ∑ _ : Fin q, C*r (lengthClass j) := sum_le_sum fun k _ => hfactor j k
      _ = _ := by simp [mul_assoc]
  let cost (σ : Fin q → Fin m) := ∑ j, width j * U j σ
  obtain ⟨σ,_,hσ⟩ := Epoch.exists_le_weighted prob cost hpσ htotal
  refine ⟨σ,hσ.trans ?_⟩
  calc
    _ = ∑ j, width j * ∑ τ, prob τ * U j τ := by
      simp_rw [cost,mul_sum]; rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro τ _
      ring
    _ ≤ ∑ j, width j * ((q:ℝ)*C*r (lengthClass j)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwire j) (hwid j)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro j _; ring

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenRelativeEndpoints

/-!
# Finite relative point and segment catalogs

Normalize a point in each surface factor to its actual tie-resolved base
tile. A bounded wire whose endpoints have catalogued relative positions
then has only finitely many types: the second endpoint differs from its
representative by an integral displacement of bounded length. This works
for quotient wires using a separate distance-realizing lift for each one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Cover Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Pointwise

variable {I : Type*}

/-- Integral translation from a lifted point's tile to the base tile. -/
noncomputable def toTile (x : HyperbolicHost I) : I → gamma 1 :=
  fun i => Frame.toBaseTile (x i)

/-- Product of the exact relative endpoint positions. -/
noncomputable def normalize (x : HyperbolicHost I) := translatePoint (toTile x) x

/-- Relative endpoint of a quotient point; this is independent of its lift. -/
noncomputable def relative (d : ℕ) (x : SurfaceHost I (d+1)) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => relativePosition d (x i)

/-- Projection commutes with taking the relative endpoint in every factor. -/
theorem relative_projection (d : ℕ) (x : HyperbolicHost I) :
    relative d (productProjection (d+1) x) = normalize x := rfl

private theorem translate_mul (a b : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint (a*b) x = translatePoint a (translatePoint b x) := by
  ext1 i
  change gammaSL 1 (a i*b i) • x i = gammaSL 1 (a i) • (gammaSL 1 (b i) • x i)
  rw [map_mul,mul_smul]

private theorem translate_inv (a : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint a⁻¹ (translatePoint a x) = x := by
  ext1 i
  change gammaSL 1 (a i)⁻¹ • (gammaSL 1 (a i) • x i) = x i
  rw [map_inv, inv_smul_smul]

/-- An integral tile translation changes only the address, even at a seam. -/
theorem normalize_translate (a : I → gamma 1) (x : HyperbolicHost I) :
    normalize (translatePoint a x) = normalize x := by
  ext1 i
  change gammaSL 1 (Frame.toBaseTile (gammaSL 1 (a i) • x i)) • (gammaSL 1 (a i) • x i) = _
  rw [Frame.toBaseTile_smul, map_mul, map_inv, mul_smul, inv_smul_smul]
  rfl

/-- Full product motion on the lifted positions, including the factor permutation. -/
noncomputable def motion (σ : Equiv.Perm I) (g : I → SL) (x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => g i • x (σ i)

variable [Fintype I]

/-- A finite catalog of relative sites survives every choice in a fixed finite
motion list, uniformly over input lifts, tile addresses, level and deck translation. -/
theorem finite_moved_points {M : Type*} [Finite M] {a : ℕ}
    (σ : M → Equiv.Perm I) (g : M → I → SL) (clear : ∀ m i, Clears (g m i) a)
    {S : Set (HyperbolicHost I)} (hS : S.Finite) :
    ∃ R : Set (HyperbolicHost I), R.Finite ∧ ∀ m x, normalize x ∈ S →
      ∀ deck : I → gamma 1, normalize (translatePoint deck (motion (σ m) (g m) x)) ∈ R := by
  classical
  let := hS.fintype
  obtain ⟨F,hF,hrel⟩ := finite_relative_catalog
    (fun z : M × I => g z.1 z.2) (fun z => clear z.1 z.2)
    (fun z : S × I => (z.1.val z.2).toSL2R)
  let := hF.fintype
  let coord := fun f : I → F => WithLp.toLp 2 (fun i => (f i).val • UpperHalfPlane.I)
  refine ⟨range coord, finite_range coord, ?_⟩
  intro m x hx deck
  rw [normalize_translate]
  let j := σ m
  let lift := fun i => (toTile x (j i))⁻¹
  let z := fun i => g m i * (gammaSL 1 (lift i) * ((normalize x) (j i)).toSL2R)
  have hf (i) : relativeFrame (z i) ∈ F := hrel (m,i) (⟨normalize x,hx⟩,j i) (lift i)
  refine ⟨fun i => ⟨_,hf i⟩, ?_⟩
  ext1 i
  change relativeFrame (z i) • UpperHalfPlane.I =
    gammaSL 1 (toBaseTile (g m i • x (j i))) • (g m i • x (j i))
  have hz : z i • UpperHalfPlane.I = g m i • x (j i) := by
    change (g m i * (gammaSL 1 ((toTile x (j i))⁻¹) * ((normalize x) (j i)).toSL2R)) •
      UpperHalfPlane.I = _
    rw [mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,map_inv]
    exact congrArg (fun p : UpperHalfPlane => g m i • p)
      (inv_smul_smul (gammaSL 1 (toTile x (j i))) (x (j i)))
  rw [relativeFrame,mul_smul,hz]

/-- Both endpoints of a quotient wire are obtained from this one local
lifted type with one common tile translation, preserving their distance. -/
def Realizes {d : ℕ} (x y : SurfaceHost I (d+1)) (t : HyperbolicHost I × HyperbolicHost I) : Prop :=
  ∃ b : I → gamma 1, productProjection (d+1) (translatePoint b t.1) = x ∧
    productProjection (d+1) (translatePoint b t.2) = y ∧ dist t.1 t.2 = dist x y

/-- Bounded quotient wires with endpoints in a finite relative site catalog
have a finite set of ordered, jointly lifted endpoint pairs, uniform in the level. -/
theorem finite_pairs {S : Set (HyperbolicHost I)} (hS : S.Finite) (L : ℝ) :
    ∃ T : Set (HyperbolicHost I × HyperbolicHost I), T.Finite ∧
      ∀ d (x y : SurfaceHost I (d+1)), relative d x ∈ S → relative d y ∈ S →
        dist x y ≤ L → ∃ t ∈ T, Realizes x y t := by
  classical
  obtain ⟨r,hr⟩ := (hS.image (fun z => dist (productOrigin I) z)).bddAbove
  let moves := {k : I → gamma 1 | moveLength k ≤ r+L+r}
  have hm : moves.Finite := finite_bounded_moves _
  let := hS.fintype
  let := hm.fintype
  let f := fun t : S × moves × S => (t.1.val, translatePoint t.2.1.val t.2.2.val)
  refine ⟨range f,finite_range f,?_⟩
  intro d x y hx hy hlen
  obtain ⟨u,hu,_⟩ := productProjection_closest_lift (productOrigin I) x
  obtain ⟨v,hv,hd⟩ := productProjection_closest_lift u y
  rw [hu] at hd
  have hux : normalize u ∈ S := by rw [← relative_projection d u,hu]; exact hx
  have hvy : normalize v ∈ S := by rw [← relative_projection d v,hv]; exact hy
  let k := toTile u * (toTile v)⁻¹
  have hk : translatePoint k (normalize v) = translatePoint (toTile u) v := by
    dsimp only [k,normalize]
    rw [translate_mul,translate_inv]
  have hdist : dist (normalize u) (translatePoint k (normalize v)) = dist x y := by
    rw [hk,normalize,(translatePoint_isometry _).dist_eq,hd]
  have hkm : k ∈ moves := by
    change dist (productOrigin I) (translatePoint k (productOrigin I)) ≤ r+L+r
    have hb := hr (show dist (productOrigin I) (normalize u) ∈ _ from ⟨_,hux,rfl⟩)
    have he := hr (show dist (productOrigin I) (normalize v) ∈ _ from ⟨_,hvy,rfl⟩)
    have hlast : dist (translatePoint k (normalize v)) (translatePoint k (productOrigin I)) ≤ r := by
      rw [(translatePoint_isometry k).dist_eq,dist_comm]; exact he
    linarith only [hb,hlast,hdist,hlen,
      dist_triangle (productOrigin I) (normalize u) (translatePoint k (normalize v)),
      dist_triangle (productOrigin I) (translatePoint k (normalize v)) (translatePoint k (productOrigin I))]
  refine ⟨(normalize u,translatePoint k (normalize v)), ⟨(⟨_,hux⟩,⟨_,hkm⟩,⟨_,hvy⟩),rfl⟩,
    (toTile u)⁻¹, ?_, ?_,hdist⟩
  · change productProjection (d+1) (translatePoint (toTile u)⁻¹ (translatePoint (toTile u) u)) = x
    rw [translate_inv,hu]
  · change productProjection (d+1) (translatePoint (toTile u)⁻¹ (translatePoint k (normalize v))) = y
    rw [hk,translate_inv,hv]

/-- An oriented relative segment as used by the next round's frame motion. -/
structure SegmentType (I : Type*) [Fintype I] where
  /-- Lifted representative center. -/
  center : HyperbolicHost I
  /-- Product unit tangent, including the speeds of all factors. -/
  direction : PiLp 2 (fun _ : I => ℂ)
  /-- Half-length of the segment. -/
  radius : ℝ
  unit : ‖direction‖ = 1
  positive : 0 < radius

/-- Both oriented endpoints of a relative segment type. -/
noncomputable def SegmentType.ends (s : SegmentType I) : HyperbolicHost I × HyperbolicHost I :=
  (shiftTo s.center (productLine s.direction (-s.radius)), shiftTo s.center (productLine s.direction s.radius))

/-- Positive charged wires admit a finite level-independent catalog including
their lengths, midpoint positions and oriented tangent data. -/
theorem finite_segments {S : Set (HyperbolicHost I)} (hS : S.Finite) (L : ℝ) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∀ d (x y : SurfaceHost I (d+1)),
      relative d x ∈ S → relative d y ∈ S → x ≠ y → dist x y ≤ L →
        ∃ v ∈ V, Realizes x y v.ends := by
  classical
  obtain ⟨T,hT,h⟩ := finite_pairs hS L
  let U := {t ∈ T | t.1 ≠ t.2}
  have hU : U.Finite := hT.subset fun _ ht => ht.1
  let := hU.fintype
  have line (t : U) := exists_product_midpoint_line t.val.1 t.val.2 t.property.2
  choose c v hv hl hr using line
  let f := fun t : U => (⟨c t,v t,dist t.val.1 t.val.2 / 2,hv t,half_pos (dist_pos.mpr t.property.2)⟩ : SegmentType I)
  refine ⟨range f,finite_range f,?_⟩
  intro d x y hx hy hne hb
  obtain ⟨t,ht,realizes⟩ := h d x y hx hy hb
  have hn : t.1 ≠ t.2 := by
    obtain ⟨_,_,_,hd⟩ := realizes
    exact dist_pos.mp (hd.symm ▸ dist_pos.mpr hne)
  let u : U := ⟨t,ht,hn⟩
  refine ⟨f u,⟨u,rfl⟩,?_⟩
  have eq : (f u).ends = t := Prod.ext (hl u) (hr u)
  rw [eq]; exact realizes

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPackHeckeLaw

/-!
# Marginal counts of the actual quaternion and deck motions

One sample chooses a speed permutation, a Hecke word in each factor, and a
uniform deck post-translation. The same sample moves every cable in its pack.
The bin tag of a particular charged cable uses its own source frame and carry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing MeasureTheory Set
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
variable {depth n : ℕ}

/-- Real probability used for each whole-pack sample, identical for all input copies. -/
noncomputable def sampleProb (depth n : ℕ) (_i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n) : ℝ :=
  (packWeight (lattice 1) elliptic s : ℝ)

/-- The finite weights used on each pack are positive and normalized. -/
theorem sampleProb_probability (depth n : ℕ) (i : Fin copies) :
    (∀ s, 0 < sampleProb (I := I) depth n i s) ∧ ∑ s, sampleProb (I := I) depth n i s = 1 := by
  unfold sampleProb
  constructor
  · intro s
    exact_mod_cast packWeight_pos (lattice 1) elliptic s
  · exact_mod_cast sum_packWeight (lattice 1) elliptic (I := I) depth n

variable (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)

/-- The moved cable's actual destination deck address and relative configuration bin. -/
noncomputable def sampleAddress (w : Active input charged) (s : PackSample (lattice 1) elliptic I depth n) :
    (I → Deck depth) × B :=
  (shiftedAddress s.2.2 (carry w s.1 s.2.1),
    code w (segmentChart (speed w) s.1 (productPoint (lattice 1) elliptic n (frame w s.1) s.2.1)))

/-- The sample tags precisely the active old cables. -/
noncomputable def sampledBin (i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n)
    (e : (input i).layout.Edge) : Option ((I → Deck depth) × B) :=
  if h : charged i e then some (sampleAddress input charged speed code frame carry ⟨i,e,h⟩ s) else none

omit [Fintype I] in
/-- Sampling preserves the old charge mask, including frozen cables. -/
theorem sampledBin_mask (i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n)
    (e : (input i).layout.Edge) : (sampledBin input charged speed code frame carry i s e).isSome = charged i e := by
  cases hc : charged i e <;> simp [sampledBin, hc]

/-- A charged cable's exact sample law is the geometric address mass from the Hecke estimate. -/
theorem finiteWireLaw_eq_actualBinMass (w : Active input charged) (a : (I → Deck depth) × B) :
    finiteWireLaw input charged (sampledBin input charged speed code frame carry) (sampleProb depth n) w a =
      actualBinMass (speed w) ((code w) ⁻¹' {a.2}) (frame w) (carry w) a.1 := by
  unfold finiteWireLaw actualBinMass
  apply Finset.sum_congr rfl
  intro s _
  let tag := shiftedAddress s.2.2 (carry w s.1 s.2.1)
  let x := segmentChart (speed w) s.1 (productPoint (lattice 1) elliptic n (frame w s.1) s.2.1)
  have htag : sampledBin input charged speed code frame carry w.1 s w.2.val =
      some (tag,code w x) := by simp [sampledBin,w.2.property]; rfl
  rw [htag]
  simp only [Option.some.injEq, Set.indicator_apply, Set.mem_preimage,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  change (if (tag, code w x) = a then _ else 0) =
    if tag = a.1 then if code w x = a.2 then _ else 0 else 0
  rcases a with ⟨t,b⟩
  by_cases ht : tag = t <;> by_cases hx : code w x = b <;> simp [ht,hx,sampleProb]

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBandLookup

/-! # Computing and scattering the band boundaries to the live cables

Only one copy of the population and pool computations is run. A sorted batch of sparse
queries returns the cut positions from each live cable's own bin, even when the assignment
of cable rows to bins depends on all earlier public profiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening Shortening.SeedIntervals
open scoped Classical

/-- Read every field of a sparse table at the dynamic address of each query. Independent
fields share all gates of the source, including the computation of addresses and payloads. -/
theorem table_reads {A U F σ : Type*} [Fintype A] [Fintype U] [Fintype F] [Fintype σ]
    (k w : ℕ) (code : A ↪ Fin (2^k)) (field : A → F → Fin w → σ) (addr : U → Fin k → σ) :
    let n := Fintype.card A + Fintype.card U
    ∃ f : Frame σ (U × F × Fin w),
      f.size ≤ 1 + Fintype.card F * (2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w) ∧
      ∀ x u a, value (x ∘ addr u) = (code a).val →
        ∀ f' j, f.eval x (u,f',j) = x (field a f' j) := by
  intro n
  let row (v : F) := PackedLookup.lookup (PackedHistogram.layout A U) code
    (fun a j => .input (field a v j)) (fun u j => .input (addr u j))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames row
  refine ⟨joint.select (fun z => ⟨z.2.1,(z.1,z.2.2)⟩),?_,?_⟩
  · have hpad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
      by_cases hz : n = 0
      · simp [hz]
      · exact (PackedHistogram.layout_size A U (Nat.pos_of_ne_zero hz)).le.trans (by dsimp [n]; omega)
    have hr (v : F) : (row v).size ≤ 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w := by
      refine (PackedHistogram.queries_size _ _ _ _ 3 (by decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)).trans ?_
      exact Nat.mul_le_mul_right _ hpad
    rw [Frame.select_size]
    apply hj.trans (Nat.add_le_add_left _ 1)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hr v)
  · intro x u a hu v j
    rw [Frame.select_eval,he]
    exact PackedLookup.lookup_bits (PackedHistogram.layout A U) code
      (fun a j => .input (field a v j)) (fun u j => .input (addr u j)) x u a hu j

/-- The combined gate count for compiling bin populations, their pool directories, all
band endpoints and one scatter of those endpoints back to every sparse old row. -/
def scatterCost (A U D C e k w : ℕ) : ℕ :=
  let n := A+U
  let sort := 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w
  sort + (2 + A*(C*(w+1)^e)) + 1 + A*(endpointNodes D*(100*(w+1)^2)) +
    (1 + Fintype.card (Band D × Bool) * sort)

/-- A single deterministic Boolean DAG returns the geometric allocator's cut endpoints
at the reserved slot of each charged cable. Both its bin and its pool widths are dynamic. -/
theorem scatter_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ (k w : ℕ) {A : Type} {U σ : Type*} [Fintype A] [Fintype U] [Fintype σ]
      (p : PublicPopulation.Pins U σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ (U × (Band D × Bool) × Fin w),
        f.size ≤ scatterCost (Fintype.card A) (Fintype.card U) D C e k w ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ U) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          ∀ c a, bin c = some a → ∀ b r, value (fun j => f.eval x (slot c,(b,r),j)) =
            bandEnd (count N bin a) (count N bin a / D) (take N bin perm m a) b r := by
  obtain ⟨C,e,ds⟩ := directory_frames D m hm
  refine ⟨C,e,fun k w A U σ _ _ _ p code perm => ?_⟩
  obtain ⟨dir,hd,ed⟩ := ds w perm
  let pop := PublicPopulation.frame p code
  let directory := dir.subst pop
  obtain ⟨ends,hs,es⟩ := endpoints_frame D w directory
  let retained := Crossing.parallelFrame (Frame.initial (id : σ → σ)) ends
  let pos := fun (a : A) (f : Band D × Bool) (j : Fin w) =>
    (Sum.inr (a,f.1,f.2,j) : σ ⊕ (A × Band D × Bool × Fin w))
  let addr := fun u j => (Sum.inl (p.key u j) : σ ⊕ (A × Band D × Bool × Fin w))
  obtain ⟨reads, hr, er⟩ := table_reads k w code pos addr
  refine ⟨reads.subst retained,?_,?_⟩
  · rw [Frame.subst_size]
    simp only [retained,Crossing.parallelFrame_size,Frame.initial_size,zero_add]
    have hp := PublicPopulation.frame_size p code
    simp only [directory,Frame.subst_size,pop] at hs
    dsimp only [scatterCost]
    dsimp only at hr hp
    rw [Nat.add_comm (Fintype.card U) (Fintype.card A)] at hp
    omega
  · intro P bits N bin slot x hx fit c a hc b r
    have ep := PublicPopulation.frame_count p N bin slot code x hx fit
    have hdir (a : A) (j : LocalWord D) :
        value (fun i => directory.eval x (a,j,i)) = localWord N bin perm m a j := by
      simp only [directory,Frame.subst_eval]
      exact ed N bin (pop.eval x) ep a j
    let fld := fun j : LocalWord D => value (fun i => directory.eval x (a,j,i))
    have hpool : D*fld (.inl 1) ≤ fld (.inl 0) := by
      simpa only [fld,hdir,localWord,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one,
        Nat.mul_comm D] using Nat.div_mul_le_self (count N bin a) D
    have htake : ∀ d : Fin D, fld (.inr d) ≤ fld (.inl 1) := by
      intro d
      simpa [fld,hdir,localWord] using take_le N bin perm m a d
    have haddr : value (retained.eval x ∘ addr (slot c)) = (code a).val := by
      have heq : retained.eval x ∘ addr (slot c) = x ∘ p.key (slot c) := by
        funext j
        simp [retained,addr,Function.comp_apply]
      rw [heq]
      exact hx.address c a hc
    have hre : (fun j => (reads.subst retained).eval x (slot c,(b,r),j)) =
        fun j => ends.eval x (a,b,r,j) := by
      funext j
      rw [Frame.subst_eval, er _ _ _ haddr]
      simp [retained,pos]
    rw [hre]
    simpa [hdir,localWord] using es x a hpool htake b r

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStaticOldRows

/-!
# End-to-end shared Boolean circuit for the three old-cable rectangles

Given the computed interval spans, inverse seed IDs and old public row
columns, this one circuit emits every old-cable row of every sewn histogram
branch, including all virtual padding loops. Unused seed words may have any
value: the terminal-address capacity test is needed only at an occupied hook.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {D m nEdges nSites nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

/-- Physical span supplied by the cut stage on charged and frozen old cables. -/
noncomputable def emittedSpan (c : p.layout.Edge) (b : Band D) : ℕ :=
  match h : bin c with
  | none => (frozenDescriptor p.layout 0 c b).span
  | some a => (descriptor p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).span

omit [Field K] [Fintype A] in
/-- Both descriptor cases supply the exact width of the corresponding old band. -/
theorem emittedSpan_eq (c : p.layout.Edge) (b : Band D) :
    emittedSpan (m := m) p bin perm seed c b = (SeedIntervals.layout p.layout bin perm m).width (c,b) := by
  unfold emittedSpan
  split
  · rename_i h
    exact (frozen_width p.layout bin perm m 0 c h b).symm
  · rename_i a h
    exact (descriptor_width p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).symm

/-- Source-stage correspondence for one candidate row. The seed operand is constrained only
for matched-prefix rows with an actual bin. The span is the preceding cut circuit's result. -/
structure DirectoryRepresents (r : Row nEdges D) (flag : Flag → Bool) (v : DirectoryWord → ℕ) : Prop where
  /-- Old record occupancy in the public rectangle. -/
  occupied : flag .occupied = true ↔ r.1 ∈ Set.range old
  /-- Each occupied old row carries its actual charge and orientation bits. -/
  flags : ∀ c, old c = r.1 → flag .charged = (bin c).isSome ∧ flag .positive = positive c
  /-- Old endpoint site names and retained bit count supplied to the mux. -/
  fields : ∀ c, old c = r.1 → v .oldSrc = (oldSite (p.layout.src c)).val ∧
    v .oldDst = (oldSite (p.layout.dst c)).val ∧ v .span = emittedSpan (m := m) p bin perm seed c r.2.1
  /-- Destination site for unused virtual rows. -/
  padding : v .pad =
    (siteRows e p oldSite seed (dummy (Packing.Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val
  /-- Inverting the public bin permutation recovers the seed number for either hook. -/
  seedNumber : ∀ c, old c = r.1 → ∀ d, r.2.1 = some (d,true) → ∀ a, bin c = some a →
    v .seed = (seed ((perm d).symm a)).val

variable {e p bin perm positive oldSite old seed dummy} {r : Row nEdges D} {flag : Flag → Bool}
variable {v : DirectoryWord → ℕ}

omit [Fintype A] in
/-- The arithmetic computation of both terminal identifiers supplies the exact mux input
columns required for the physically sewn row. -/
theorem DirectoryRepresents.expanded
    (h : DirectoryRepresents e p bin perm positive oldSite old seed dummy r flag v) :
    Represents e p bin perm positive oldSite old seed dummy r.2.2 r.1 r.2.1 flag
      (expandWords e nSites (direction r.2.1) v) where
  occupied := h.occupied
  charged c hc := (h.flags c hc).1
  orientation c hc := (h.flags c hc).2
  src c hc := (h.fields c hc).1
  dst c hc := (h.fields c hc).2.1
  span c hc := (h.fields c hc).2.2.trans (emittedSpan_eq _ _ _ _ _ _)
  pad := h.padding
  terminal := by
    intro c hc d hb a ha side
    have hid := h.seedNumber c hc d hb a ha
    cases side <;> simp only [expandWords,hb,direction,Option.elim_some,hid] <;> rfl

/-- Every used inverse-seed address fits in the allocated global site-ID field, regardless
of the contents of the unused seed operands of absent or retained candidates. -/
theorem DirectoryRepresents.usedAddressFits
    (h : DirectoryRepresents e p bin perm positive oldSite old seed dummy r flag v) {w : ℕ}
    (hc : siteCapacity e nSites nSeeds ≤ 2^w)
    (hused : enabled r.2.2 (isPrefix r.2.1) flag = true) (hkind : r.2.2.val < 2) (side : Bool) :
    address e nSites (direction r.2.1) side (v .seed) < 2^w := by
  obtain ⟨c,hr,hs⟩ := (bandCandidate_mem_iff e p bin perm old seed _ _ _).mp (h.expanded.enabled_iff.mp hused)
  obtain ⟨ht,d,hb⟩ := (selected_iff p bin perm _ _).mp (hs.mpr hkind)
  cases ha : bin c with
  | none => simp [ha] at ht
  | some a =>
    rw [h.seedNumber c hr d hb a ha]
    exact address_fits e nSites nSeeds w _ _ (seed ((perm d).symm a)).isLt hc

/-- A single shared Boolean circuit returns exact occupancy, source, destination and width
for every reserved hook/retained slot on every histogram branch. -/
theorem exists_physical_oldRows {σ : Type*} [Fintype σ] (e : PaidIdentity K D m) (nSites nEdges w : ℕ)
    (source : Frame σ (Row nEdges D × DirectoryInput w)) :
    ∃ f : Frame σ (Row nEdges D × Output w),
      f.size ≤ source.size + 1 + nEdges * (2*D+1) * 3 *
        (2 * nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] {nSeeds : ℕ}
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
        (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
        (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
        (x : σ → Bool) (r : Row nEdges D),
        siteCapacity e nSites nSeeds ≤ 2^w →
        DirectoryRepresents e p bin perm positive oldSite old seed dummy r
          (fun t => source.eval x (r,.inl t))
          (fun t => value (fun j => source.eval x (r,.inr (t,j)))) →
        ∀ (first : Fin D × Bool) (q : Counts e p bin perm),
          (f.eval x (r,.inl ()) = true ↔ bandCandidate e nSeeds r.2.2 r.1 r.2.1 ∈
            Set.range (outputRows e p bin perm positive first q old seed)) ∧
          ∀ c, value (fun j => f.eval x (r,.inr (c,j))) =
            paddedField e p bin perm positive oldSite old seed dummy r.2.2 r.1 r.2.1 first q c := by
  obtain ⟨f,hsize,hf⟩ := exists_oldBandFrame e nSites nEdges w source
  refine ⟨f,hsize,?_⟩
  intro P bits A _ nSeeds p bin perm positive oldSite old seed dummy x r hc hr first q
  have he := hf x r (hr.usedAddressFits hc)
  have hs := hr.expanded.correct first q
  exact ⟨he.1 ▸ hs.1,fun c => (he.2 c).trans (hs.2 c)⟩

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end
