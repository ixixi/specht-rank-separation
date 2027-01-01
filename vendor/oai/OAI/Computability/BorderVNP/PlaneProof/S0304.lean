module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0289
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0261
public import OAI.Computability.BorderVNP.PlaneProof.S0185
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0294
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0277

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBottomReportCursors

/-! # The weighted-source cursor across a cell's ordered bottom bundles

The cursor advances only by a bundle's actual weighted count times its copy
count. The native equality-row scan and the private evaluator consequently
use the same report bit for every source occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- Exactly one equality for each element of the private weighted list. -/
@[simp] theorem links_length (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    (links base stride copies cursor ps).length = ps.length := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨p,r⟩; simp [links,ih]

/-- Address of the actual use flag at a row's implicit sidecar rank. -/
theorem links_at (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) (i : Fin ps.length) :
    (links base stride copies cursor ps)[i.val]'(by simp) =
      .equal copies 1 (stagedPort base stride ps[i.val].2) (usePort (cursor+i.val*copies)) := by
  induction ps generalizing cursor with
  | nil => exact i.elim0
  | cons p ps ih =>
    rcases p with ⟨p,r⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [links]
    · simp only [links,Fin.val_succ,List.getElem_cons_succ,ih (cursor+copies) j,Nat.succ_mul]
      congr 2
      omega

private theorem rows_range (f : Writer.Frame) (rel : ℕ → ℕ) (n : ℕ) :
    f.rows rel n = (List.range n).map (fun i => f.equalRow i (rel i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Writer.Frame.rows,List.range_succ,ih]

/-- Native scalar packet rows are exactly the typed constraints, with the
third field of each decoded immutable sidecar row used as a relative lane. -/
theorem writer_reportRows (f : Writer.Frame) (fs : List Factor) (rel : ℕ → ℕ)
    (hs : f.stride = bottomStride f.orig f.cap)
    (hrel : ∀ i : Fin (positions f.orig fs).length, rel i.val = (positions f.orig fs)[i.val].stagedReportRel) :
    f.rows rel (count fs) ++ [f.zeroRow (count fs)] = reportRows f.base f.orig f.cap f.copies f.useStart fs := by
  unfold reportRows
  congr 1
  · rw [rows_range]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i < (sidecar f.orig fs).length := by simpa using hj
      have hk : i < (positions f.orig fs).length := by simpa using hi'
      rw [links_at f.base (bottomStride f.orig f.cap) f.copies f.useStart (sidecar f.orig fs) ⟨i,hi'⟩]
      simp only [List.getElem_map,List.getElem_range,Writer.Frame.equalRow,hs,hrel ⟨i,hk⟩,
        positions,List.getElem_map]
  · simp only [Writer.Frame.zeroRow,padding,hs]

/-- One owned bundle, with its true private immutable source factor list. -/
structure Bundle where
  /-- Public geometry operands read from the six-word array. -/
  header : BundleHeader
  /-- Real one-copy fine factors before staging. -/
  factors : List Factor

/-- The actual report section consumes one bit per expanded weighted source. -/
def Bundle.useBits (s : Bundle) := count s.factors * s.header.copies

/-- Advance past the weighted positions of all preceding bundles in this cell. -/
def nextCursor (start : ℕ) (ss : List Bundle) : ℕ := start+(ss.map Bundle.useBits).sum

/-- Successive stable sublists use adjacent intervals in the use-guess suffix. -/
theorem nextCursor_append (start : ℕ) (xs ys : List Bundle) :
    nextCursor start (xs++ys) = nextCursor (nextCursor start xs) ys := by
  simp [nextCursor,Nat.add_assoc]

/-- A single box consumes precisely its true sidecar count times its multiplicity. -/
theorem nextCursor_cons (start : ℕ) (x : Bundle) (xs : List Bundle) :
    nextCursor start (x::xs) = nextCursor (start+x.useBits) xs := by simp [nextCursor,Nat.add_assoc]

/-- Supplemental records accumulated in the order of the cell's actual bottom sites. -/
def supplements : ℕ → List Bundle → List Record
  | _, [] => []
  | start, x :: xs =>
    reportRows x.header.boxBase x.header.orig x.header.cap x.header.copies start x.factors ++
      supplements (start+x.useBits) xs

/-- Every later bundle begins precisely after all previous expanded weighted uses. -/
theorem supplements_append (start : ℕ) (xs ys : List Bundle) :
    supplements start (xs++ys) = supplements start xs ++ supplements (nextCursor start xs) ys := by
  induction xs generalizing start with
  | nil => simp [supplements,nextCursor]
  | cons x xs ih => simp only [List.cons_append,supplements,ih,nextCursor_cons,List.append_assoc]

/-- The native row count charges one equality per weighted source and one zero suffix
per bottom description; the copy count stays inside a strided record. -/
theorem supplements_length (start : ℕ) (xs : List Bundle) :
    (supplements start xs).length = (xs.map (fun x => count x.factors)).sum+xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [supplements,reportRows,List.length_append,links_length,sidecar_length,
      List.length_cons,List.length_nil,List.map_cons,List.sum_cons,ih]
    omega

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionEarlyWorkspace

/-! # The actual demand directory before the geometry output and cell-placement tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing.Directory
open GeometryAdviceRate (packetWords)

/-- A private site contributes two slice records. The initial site block width `g`
satisfies `r*t₀ ≤ V*g` since the initial slot sequence contains the literal field of
every processor. This bounds all live slices by their actual site count. -/
theorem demand_reserve_le {D : Packing.Directory.Layout} {packs V r : ℕ}
    (procs : D.processors = r) (count : D.entries = packs*V)
    (fields : D.fields = 2) (block : 0 < D.block) (slots : r*D.literal ≤ V*D.block) :
    7*D.candidates ≤ 14*(packs*V+D.teams*(V+2*r)) := by
  have h : r*(D.literal/D.block) ≤ V := by
    apply Nat.le_of_mul_le_mul_right (c := D.block) _ block
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans slots
  calc
    _ = 14*(packs*V+D.teams*(r*(D.literal/D.block)+2*r)) := by
      rw [Layout.candidates,procs,count,fields]; ring
    _ ≤ _ := by gcongr

/-- The initial site count and the pack growth from (7.1) give sublinear space per
processor for all seven words of every unfiltered demand candidate. -/
theorem eventually_raw_demand {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) (A : ℝ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V : ℕ) (D : Packing.Directory.Layout),
      D.teams = teams α τ K n → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      0 < D.block → r*D.literal ≤ V*D.block → (V:ℝ) ≤ A*r*(n:ℝ)^(9/10:ℝ) →
      factor*(7*D.candidates) ≤ r*n := by
  have gap := eventually_rpow_gap (by linarith : 2*α+(9/10:ℝ) < 1) ((factor:ℝ)*14*(2*(abs A)+2))
  filter_upwards [gap,eventually_ge_atTop 1] with n large hn
  intro r V D ts ps cnt fs bk slots cap
  let low : ℝ := (n:ℝ)^(9/10:ℝ)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have one : 1 ≤ low := Real.one_le_rpow hn' (by norm_num)
  have small : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have room : (D.teams:ℝ) ≤ (n:ℝ)^(2*α) := ts ▸ teams_le hK hn ht growth
  have packs : K^epochs τ n ≤ D.teams := ts ▸ Nat.le_mul_of_pos_left _ small
  have copies : (↑(K^epochs τ n):ℝ) ≤ (n:ℝ)^(2*α) := (show (↑(K^epochs τ n):ℝ) ≤ D.teams by exact_mod_cast packs).trans room
  have hv : (V:ℝ) ≤ (abs A)*r*low := cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg r)) (by positivity : 0 ≤ (n:ℝ)^(9/10:ℝ)))
  have vr : (V:ℝ)+2*r ≤ ((abs A)+2)*r*low := by
    calc
      _ ≤ (abs A)*r*low+2*r*low := add_le_add hv (le_mul_of_one_le_right (by positivity) one)
      _ = _ := by ring
  have raw := demand_reserve_le ps cnt fs bk slots
  have hraw : (7*D.candidates : ℝ) ≤ 14*((K^epochs τ n:ℕ)*(V:ℝ)+D.teams*(V+2*(r:ℝ))) := by exact_mod_cast raw
  rw [Real.rpow_one] at large
  have target : (factor:ℝ)*(7*D.candidates) ≤ (r:ℝ)*n := by
    calc
      _ ≤ (factor:ℝ)*(14*((K^epochs τ n:ℕ)*(V:ℝ)+D.teams*(V+2*(r:ℝ)))) := mul_le_mul_of_nonneg_left hraw (Nat.cast_nonneg factor)
      _ ≤ (factor:ℝ)*(14*((n:ℝ)^(2*α)*((abs A)*r*low)+(n:ℝ)^(2*α)*(((abs A)+2)*r*low))) := by gcongr
      _ = (r:ℝ)*(((factor:ℝ)*14*(2*(abs A)+2))*(n:ℝ)^(2*α+(9/10:ℝ))) := by
        dsimp only [low]; rw [Real.rpow_add hnpos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left large (Nat.cast_nonneg r)
  exact_mod_cast target

/-- The end of the real packed-word geometry allocation consumes at most six times
its serialized bit count after the unfiltered demand reserve. -/
theorem geometry_stop_le (base rows u k o b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    GeometryAdvice.Allocation.stop (base+7*rows) u k o b w ≤
      base+7*rows+6*(packetWords k u o b*w) := by
  have ho : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have n : 8+4*k+2*u+o*(b+1) ≤ 2*packetWords k u o b := by
    rw [Nat.mul_add,Nat.mul_one]; unfold packetWords; omega
  apply (GeometryAdvice.Allocation.stop_le ..).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (2*packetWords k u o b)*(3*w) := by gcongr; omega
    _ = _ := by ring

/-- With the directory at the first free address and geometry placed immediately
after its maximum capacity, their combined end and all intervening writes fit below
the machine word modulus. The remaining interval beyond this end can be made any
fixed fraction of the reserved `r*n` words. -/
theorem eventually_geometry_stop {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) (A : ℝ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V base u k o b w : ℕ) (D : Packing.Directory.Layout),
      D.teams = teams α τ K n → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      0 < D.block → r*D.literal ≤ V*D.block → (V:ℝ) ≤ A*r*(n:ℝ)^(9/10:ℝ) →
      1 ≤ b → 1 ≤ w → packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let stop := GeometryAdvice.Allocation.stop (base+7*D.candidates) u k o b w
      factor*(stop-base) ≤ r*n ∧ (0 < factor → base+r*n < 2^w → stop < 2^w) := by
  have geom := eventually_rpow_gap (by norm_num : (95/100:ℝ) < 1) ((factor:ℝ)*12)
  filter_upwards [eventually_raw_demand ha ha' ht hK growth A (2*factor),geom] with n raw room
  intro r V base u k o b w D ts ps cnt fs bk lit cap hb hw serialized stop
  have rc := raw r V D ts ps cnt fs bk lit cap
  rw [Real.rpow_one] at room
  have half : 12*factor*width n (95/100:ℝ) ≤ n := by
    have round : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(95/100:ℝ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Nat.mul_comm 12 factor]
    exact_mod_cast (mul_le_mul_of_nonneg_left round (show 0 ≤ (factor:ℝ)*12 by positivity)).trans room
  have gc : 2*factor*(6*(packetWords k u o b*w)) ≤ r*n := by
    calc
      _ ≤ 2*factor*(6*(r*width n (95/100:ℝ))) := by gcongr
      _ = r*(12*factor*width n (95/100:ℝ)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ half
  have endRoom := geometry_stop_le base D.candidates u k o b w hb hw
  change stop ≤ base+7*D.candidates+6*(packetWords k u o b*w) at endRoom
  have scale : 2*factor*(stop-base) ≤ 2*(r*n) := by
    calc
      _ ≤ 2*factor*(7*D.candidates+6*(packetWords k u o b*w)) := by gcongr; omega
      _ = 2*factor*(7*D.candidates)+2*factor*(6*(packetWords k u o b*w)) := Nat.mul_add ..
      _ ≤ _ := by omega
  have bound : factor*(stop-base) ≤ r*n := by rw [Nat.mul_assoc] at scale; omega
  exact ⟨bound,fun pos fit => by have h := (Nat.le_mul_of_pos_left (stop-base) pos).trans bound; omega⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingTraffic

/-! # Traffic of the native geometry, private-prefix, and demand-table stages

The private pass touches only its counters and slots. The directory pass then
publishes the exact positive rows. The sparse chooser on this memory therefore
uses the loads of the genuine crossed cables and grouped literal/pin deliveries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open BorderVNP.Cube Cube.LabelIndex Cube.Physical DiagonalResidueRAM ParseBatchSort
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- Every cable word emitted by geometry survives the native private prefix pass. -/
theorem Image.cable_after_private {W : ℕ} (hk : k ≤ w) (wFit : w ≤ W) (old : Fin J → Fin s)
    (ports : Fin A → Fin n) (head origin desc gap : ℕ) (before : ℕ → ℕ) (mz : Memory W)
    (h : Image F old ports x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings mz))
    (a : Fin (m*3)) : mz (origin+a.val) = word W (value fun j => (CableTriples.frame F hk le_rfl).eval x (a,j)) := by
  let u := finProdFinEquiv.symm a
  have ord : CableTriples.index u.1 u.2 = a := finProdFinEquiv.apply_symm_apply a
  have addr : a.val = u.1.val*3+u.2.val := (congrArg Fin.val ord).symm.trans (CableTriples.index_val ..)
  have preserve : readings mz (origin+a.val) = before (origin+a.val) := by
    apply run.outside
    · intro i hi
      dsimp [privateLayout,bases]
      have := a.isLt
      omega
    · left
      dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
      have := a.isLt
      omega
  apply Fin.ext
  rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) wFit))]
  calc
    _ = before (origin+a.val) := preserve
    _ = CableTriples.get (CableTriples.row F x u.1) u.2 := by simpa only [addr,Nat.add_assoc] using h.cable u.1 u.2
    _ = _ := by rw [←ord,CableTriples.frame_value]

/-- The real prefix and demand writers preserve the cable array and produce precisely
the incoming rows at their actual physical cells. -/
theorem after_private_placement {W : ℕ} (l : LabelIndex.Layout) (N : Network D P bits)
    (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    (F : Fields s l.cableCount n l.cells d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (hk : k ≤ w) (wFit : w ≤ W) (cells : 0 < l.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ k, bits (live k) = dir.block) (bound : dir.DestinationBounds)
    (head gap : ℕ) (before : ℕ → ℕ) (mz : Memory W) :
    let q := privateLayout head l.cables l.cableCount l.cells dir.entries dir.description gap
    let pairs := bases l.cables l.cableCount l.cells dir.entries
    let pp := Directory.ISA.placement (readings mz) q.raw
    let lp := Directory.ISA.placement (readings mz) pairs.livePairs
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x l.cables before →
    q.Image before dir.entries (readings mz) → q.Fits W before →
    rows.length = l.deliveryCount → head+9 < l.cables → head+9 < l.deliveries →
    (l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables) →
    (∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2^W) →
    ∃ recv : Fin rows.length → Fin l.cells, (∀ i, (recv i).val = rows[i.val].cell) ∧
      ∃ ep : Endpoints l mem, ∃ dataOrd : Fin rows.length ≃ Fin l.deliveryCount,
        MeanChoice.RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l mem ep)
          (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding) := by
  intro q pairs pp lp rows mem h run room count headC headD sep rawFit
  let place := h.networkPlacement N cell aux siteID edgeID portID F net code fit dir original live width
    head l.cables gap before (readings mz) run room
  have legal (key : dir.DestinationKey) : (dir.keyPlacement pp lp key).1 < l.cells := by
    have eq := congrArg Prod.fst (place.entry key)
    exact eq ▸ Fin.isLt _
  have cable := h.cable_after_private F hk wFit _ _ head l.cables dir.description gap before mz run
  obtain ⟨ep,chosen⟩ := CableTriples.published_placement N l cell aux siteID edgeID portID F hk le_rfl wFit
    net code cells mz head cable dir pp lp bound legal count headC headD sep rawFit
  exact ⟨_,fun _ => rfl,ep,finCongr count,chosen⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDeliveryReturns

/-! # Reading the placed directory using the common public scheduler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open Packing.Directory (Row)
open CellSparse.Packet.Source (Receipt)

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The actual team returns on one common native scheduling table. Scalar room for
the processor and substitution regions locates every source before the receiver
banks, independently of data values. -/
structure ReturnedDelivery (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1))
    (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w) (pins : Fin (R+1) → Pins.Layout) where
  /-- Positive native word width. -/
  word : 0 < w
  /-- The common public table layout. -/
  table : TableLayout
  /-- Physical entry snapshots of the actual transfer program. -/
  bank : ∀ u, HistoryBank G pin ext L.width L.header u (H u) (table.readExtent (pins u))
  /-- Actual destination assignments and source words from the installed tables. -/
  placed : ∀ u, PlacedImage (H u) D pp lp (fun c => (owner c).val) origin stride (pins u) (table.readExtent (pins u))
  /-- The RAM snapshots at the true native relay comparisons. -/
  relay : ∀ v, TransferBank G pin ext L.width w L.header v
  /-- All relay comparisons hold, obtained by `TransferBank.checked_of_return`. -/
  checked : ∀ u v, ∀ p : Hop L.three L.width u v, RelayWordAgrees (readings (relay v).pub)
    (readings (relay v).mem) u v p.1 (p.2.val/(R+1-2))
  /-- Its four public columns, identical at every team. -/
  row : ℕ → TableRow
  /-- Actual before-scheduling RAM at each team. -/
  before : Fin (R+1) → ℕ → ℕ
  /-- The integer team dimension agrees with the chosen cluster. -/
  teams : R+1 = table.teams
  /-- The physical wire schedule uses the widths computed by the row loop. -/
  widths : L.width = tableWidth table row teams
  /-- The true scheduler arrays fit the RAM. -/
  allocated : table.Allocated w
  /-- Endpoint numbers and interval-width arithmetic fit their native words. -/
  rowsFit : table.RowsFit w row
  /-- The four public input columns are stored at their descriptor addresses. -/
  records : ∀ u, table.recordsMatch row (before u)
  /-- The actual scheduler memory image survives to transmission. -/
  image : ∀ u, table.Image row (before u) (readings (H u).initial)
  /-- Each history parses the real two-cursor table from this RAM. -/
  ranges : ∀ u, (H u).rows = tableRange table (H u).initial
  /-- Each native return scanned the complete common directory. -/
  fullCount : ∀ u, (H u).count = table.count
  /-- The placed data prefix lies within the scheduler's public row count. -/
  prefixCount : (D.directory pp lp).length ≤ table.count
  /-- Nonempty physical processor population. -/
  positive : 0 < D.processors
  /-- Actual processor count and literal width at the compiled data writer. -/
  dimensions : ∀ u, D.processors = (pins u).processors ∧ D.literal = (pins u).literal
  /-- The processor input region and substituted source array end before the receiver banks. -/
  sourceRoom : ∀ u, (pins u).processors*(pins u).stride ≤ origin ∧ (pins u).ibase+(pins u).count ≤ origin

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- A true populated raw row, at any source lane, is delivered to the consumer's
absolute slot by the returned native programs. Common ordinals and demand bounds
follow from each real scheduler image. -/
theorem ReturnedDelivery.receipt (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (r : Row) (hr : r ∈ D.directory pp lp) (e : ℕ) (he : e < r.width)
    (u : Fin (R+1)) (sourceTeam : r.team = u.val) :
    Receipt (H u) (H (owner r.cell)) (r.sourceBase (pins u)+e) (origin+r.cell*stride+r.slot+e) := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hr
  let i : Fin (D.directory pp lp).length := ⟨k,hk⟩
  let j : Fin (D.directory pp lp)[i.val].width := ⟨e,he⟩
  apply receipt_of_placed f.word f.bank f.placed f.relay f.checked (f.table.ordinal f.row) _ _ i j u _ sourceTeam rfl
  · exact D.source_below pp lp (List.getElem_mem hk) f.positive he (pins u) (f.dimensions u).1 (f.dimensions u).2
      (f.table.readExtent (pins u)) (f.table.readExtent_bounds _).2.1 (f.table.readExtent_bounds _).2.2
  · intro v p
    rw [f.ranges]
    exact (tableRange_fields (f.image v) f.allocated (f.records v) (p.isLt.trans_le f.prefixCount)).2.2.2.2
  · intro v p
    generalize (f.bank v).initial.dst = dst
    rw [f.ranges,f.widths]
    exact ScheduledRange.of_table (f.image v) f.allocated f.rowsFit (f.records v) _ f.teams (p.isLt.trans_le f.prefixCount)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCubeRawTapes

/-! # Actual selector-dependent routed payloads and flat private cell work bits

The flat private vector of each cell starts with its internal cables and
then carries all inherited work slabs. These slabs include every underlying
bottom choice and every value tested by the stored sparse directory. Reading
them at their numbered site intervals is inverse to constructing the raw
private vector, before any field value or sign has been discarded.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Packing.CellAddresses BorderVNP.Cube BorderVNP.Cube.Physical Physical.NativeAssignments
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {D m teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin m)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)

/-- The true size of each inherited work slab. -/
abbrev workWidth (v : N.Site) := (S.site v).work

/-- Every bit of the actual flat private region of each cell. -/
abbrev FlatWork := ∀ c : L.Cell, Fin (externalBase N L.cell c S.workWidth) → Bool

/-- Read the unique inherited work word at its real local site interval. -/
noncomputable def workOfFlat (raw : S.FlatWork L) : S.Work := fun v =>
  siteWords N L.cell (L.cell v) siteID S.workWidth
    (privateStaging N L.cell S.workWidth (L.cell v) (raw (L.cell v))) ⟨v,rfl⟩

/-- In each cell the private suffix of the real tape recovers all its
sites' private work vectors at their physical slab offsets. -/
theorem workOfFlat_cell (raw : S.FlatWork L) (c : L.Cell) (v : {v : N.Site // L.cell v = c}) :
    S.workOfFlat L siteID raw v.val =
    siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c (raw c)) v := by
  rcases v with ⟨v,hv⟩
  subst c
  rfl

/-- One assignment of the actual shared and co-located payload lanes and
one independent physical work vector per cell. -/
abbrev RoutedRaw :=
  Routed (b := L.bitWidth) (s := L.supply) owners × S.FlatWork L

/-- The entire raw field evaluator choice space is the product of the
original site work vectors and all independently assigned post-cube bits. -/
noncomputable def routedRawEquiv : S.RoutedRaw L owners ≃ (S.Work × L.Path) := by
  let expected (work : S.Work) (_ : Routed (b := L.bitWidth) (s := L.supply) owners) :
      Expected N L.cell S.workWidth := fun _ _ v => work v.val
  let extract (_ : Routed (b := L.bitWidth) (s := L.supply) owners) (raw : S.FlatWork L) :=
    S.workOfFlat L siteID raw
  let checked : S.RoutedRaw L owners ≃ CheckedCells N L.cell siteID S.workWidth owners expected extract :=
    { toFun := fun ⟨q,raw⟩ => ⟨q,raw,fun c => funext (fun v => (S.workOfFlat_cell L siteID raw c v).symm)⟩
      invFun := fun ⟨q,raw⟩ => ⟨q,raw.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply checked.trans
  apply NativeAssignments.checkedPathEquiv N L.cell S.edgeID siteID S.workWidth owners expected extract
  intro q work raw
  funext v
  exact congrFun (raw.property (L.cell v)) ⟨v,rfl⟩

private theorem sum_prod_explicit {A B K : Type*} [AddCommMonoid K]
    (a : Fintype A) (b : Fintype B) (c : Fintype (A × B)) (f : A × B → K) :
    (∑ i ∈ @Finset.univ A a, ∑ j ∈ @Finset.univ B b, f (i,j)) =
      ∑ v ∈ @Finset.univ (A × B) c, f v := by
  let := a
  let := b
  refine (Fintype.sum_prod_type f).symm.trans ?_
  exact congrArg (fun inst : Fintype (A × B) => ∑ v ∈ @Finset.univ _ inst, f v)
    (Subsingleton.elim _ c)

/-- The sum over actual flat local private vectors and selector-dependent
payloads equals the field tensor on all independently supplied port values. -/
theorem value_eq_raw_sum (x : Ports bits) :
    N.value T x = ∑ raw : S.RoutedRaw L owners,
      let a := S.routedRawEquiv L siteID owners raw
      S.pathValue L x a.2 a.1 := by
  rw [L.value_eq_sum T x]
  calc
    (∑ a : L.Path, L.weight T x a) =
        ∑ a : L.Path, ∑ work : S.Work, S.pathValue L x a work :=
      Finset.sum_congr rfl (fun a _ => S.weight_eq_sum L x a)
    _ = ∑ work : S.Work, ∑ a : L.Path, S.pathValue L x a work := Finset.sum_comm
    _ = ∑ p : S.Work × L.Path, S.pathValue L x p.2 p.1 := sum_prod_explicit _ _ _ (fun p : S.Work × L.Path => S.pathValue L x p.2 p.1)
    _ = _ := ((S.routedRawEquiv L siteID owners).sum_comp (fun p => S.pathValue L x p.2 p.1)).symm

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCubeGrid

/-! # Fully assigned cube terms of the prewired finite-field grid

Within-team physical wires are contracted when the batch is prewired. The
independent indices left after packet substitution are the exterior links,
the actual adaptive history, and a private, singleton, and cube assignment
for that history's real network and slot directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
  {F : Type*} [Field F] [Fintype F]
  (T : Wiring R r t d link inner n Edge)
  (e : PackPorts Unit b K h ≃ Fin (R+1))
  (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h)))
  (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)

/-- One complete term after the section 8.2 replacement, with the copied
input bits supplied by its own shared exterior assignment. -/
abbrev GridCubeTerm (R r link : ℕ) {P : Type} {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F) :=
  (Exterior R r link → Bool) × (i : H.Index) × (plans i).Path

/-- Actual host and selected cube factors of a term with its true public input. -/
noncomputable def gridCubeWeight (pin : Fin d → Bool) (a : GridCubeTerm R r link H plans) : F :=
  (plans a.2.1).weight (H.term a.2.1).2 (historyPorts T e pin a.1) a.2.2

omit [Fintype Edge] [Fintype F] in
/-- Section 8.2 gives an equality of sums between the independent packet
assignments and the original wires of all selected histories. -/
theorem sum_gridCubeWeight (pin : Fin d → Bool) :
    (∑ a : GridCubeTerm R r link H plans, gridCubeWeight T e H plans pin a) =
      ∑ a : GridAssignedTerm R r link H, gridAssignedWeight T e H pin a := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ext _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun i _ => ?_
  exact ((plans i).value_eq_sum (H.term i).2 (historyPorts T e pin ext)).symm

/-- The field contraction equals the sum of the *post*-cube terms, each with
its real choices of selector and its own private and cube wire assignments. -/
theorem field_contraction_eq_grid_cube_terms
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth T) => 1))
    (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits T team pin ext p) = fieldValue T F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction T F pin = ∑ a : GridCubeTerm R r link H plans, gridCubeWeight T e H plans pin a :=
  (field_contraction_eq_grid_assignments T e H B pin computes expand).trans
    (sum_gridCubeWeight T e H plans pin).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsPass

/-! # Iterating one stable pass of the native sparse fragment row writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.BottomReports.Writer (write write_append write_outside)

/-- Source rows accepted by the first `i` iterations of a single pass. -/
def Pass.rows (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) : List Quad :=
  (List.range i).filterMap (p.row l before)

@[simp] theorem Pass.rows_zero (l : Layout) (before : ℕ → ℕ) (p : Pass) : p.rows l before 0 = [] := rfl

theorem Pass.rows_succ (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) :
    p.rows l before (i+1) = p.rows l before i ++ (p.row l before i).toList := by
  simp [rows,List.range_succ]
  cases h : p.row l before i <;> simp [h]

theorem Pass.rows_length (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) :
    (p.rows l before i).length ≤ i := by simpa [rows] using
      (List.length_filterMap_le (f := p.row l before) (l := List.range i))

/-- Each accepted row occupies exactly four consecutive scalar words. -/
theorem quadWords_length (qs : List Quad) : (qs.flatMap Quad.words).length=4*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [Quad.words,ih,Nat.mul_succ]

/-- Exact cumulative register and memory state after any prefix of the three scans. -/
def Layout.Emitted (l : Layout) (before : ℕ → ℕ) (qs : List Quad) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 14=qs.length ∧ z.mem=write before l.quads (qs.flatMap Quad.words)

private theorem frozen_of_emitted {l : Layout} {before : ℕ → ℕ} {qs : List Quad} {z : NatState}
    {w : ℕ} (fit : l.Fits w before) (cap : qs.length ≤ 2*l.host.count+l.count)
    (h : l.Emitted before qs z) : l.Frozen before z.mem := by
  intro a ha
  rw [h.2.2]
  apply write_outside
  rw [quadWords_length]
  rcases fit.outside a ha with h | h <;> omega

/-- Run the actual finite loop from an already emitted prefix. At each iteration the
complete memory image protects the original input rows and supplies the next free slot. -/
theorem pass_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (p : Pass) (prior : List Quad)
    (fit : l.Fits w before) (start : l.Emitted before prior (.ofWords r m))
    (room : prior.length+p.count l ≤ 2*l.host.count+l.count)
    (one : ∀ (t : Bank w) (mt : Memory w) (i used : ℕ), l.Ready (.ofWords t mt) →
      l.Frozen before (readings mt) → readings t 15=i → readings t 14=used → i<p.count l →
      used<2*l.host.count+l.count → BoundedRun pub mac p.step t mt p.step.slots
        (StepResult l (readings mt) i used (p.row l before i))) :
    BoundedRun pub mac (FragmentBucket.forEach 15 p.boundReg p.step) r m (2+p.count l*(p.step.slots+1))
      (l.Emitted before (prior++p.rows l before (p.count l))) := by
  let Q := fun i => prior++p.rows l before i
  let I := fun i (z : NatState) => l.Emitted before (Q i) z ∧ z.reg 15=i
  apply (FragmentBucket.forEach_run pub mac 15 p.boundReg p.step (p.count l) p.step.slots I r m ?_ ?_ ?_).mono
    le_rfl (fun _ h => h.1)
  · obtain ⟨ready,used,mem⟩ := start
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro j hj
      have ne : j≠15 := by intro eq; subst j; norm_num at hj
      simpa [Code.fixedEval,Code.evalNat,Function.update,ne] using ready j hj
    · simpa [Q,Code.fixedEval,Code.evalNat,Function.update] using used
    · simpa [Q,Code.fixedEval] using mem
    · simp [Code.fixedEval,Code.evalNat]
  · rintro i z ⟨⟨ready,_,_⟩,idx⟩
    exact ⟨idx,by cases p with
      | cable _ => exact ready 7 (by decide)
      | data => exact ready 9 (by decide)⟩
  · rintro i t mt ⟨old,idx⟩
    have hl := p.rows_length l before i.val
    have hi := i.isLt
    have count : (Q i.val).length<2*l.host.count+l.count := by simp only [Q,List.length_append]; omega
    have frozen := frozen_of_emitted fit count.le old
    have step := one t mt i.val _ old.1 frozen idx old.2.1 hi count
    apply step.mono le_rfl
    rintro z ⟨ready,next,used,mem⟩
    have qs : Q (i.val+1) = Q i.val ++ (p.row l before i.val).toList := by
      simp [Q,Pass.rows_succ,List.append_assoc]
    refine ⟨⟨ready,by rwa [qs,List.length_append],?_⟩,next⟩
    have old_mem : readings mt = write before l.quads ((Q i.val).flatMap Quad.words) := old.2.2
    rw [mem,old_mem,qs]
    conv_rhs => rw [List.flatMap_append,write_append,quadWords_length]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsCable

/-! # Actual native transition for a sparse cable end -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments Cube.HostScatter VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem keeps_ready (p : Pass) (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : p.step.keeps j = true := by
  revert j
  cases p with
  | cable side => cases side <;> decide
  | data => decide

/-- Preserve the fixed source registers and install the three verified scalar
and memory outputs of a straight-line step. -/
theorem run_step_of_eval {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (p : Pass) (i used : ℕ) (o : Option Quad)
    (ready : l.Ready (.ofWords r m))
    (safe : p.step.fixedSafe w (readings pub) (.ofWords r m))
    (ok : let z := p.step.fixedEval (readings pub) (.ofWords r m)
          z.reg 15 = i+1 ∧ z.reg 14 = used+o.toList.length ∧
          z.mem = Packing.BottomReports.Writer.write (readings m) (l.quads+4*used) (o.toList.flatMap Quad.words)) :
    BoundedRun pub mac p.step r m p.step.slots (StepResult l (readings m) i used o) := by
  obtain ⟨es,t,mt,run,ticks,eq⟩ := p.step.runFixed pub mac r m safe
  exact ⟨es,t,mt,run,ticks,fun j h => (congrArg Fin.val (run.keepsReg (keeps_ready p j h))).trans (ready j h),eq ▸ ok⟩

set_option maxHeartbeats 3000000 in
/-- Scan the actual three-word cable, skip padding and same-cell ends, and
append the addressed crossing interval for the selected endpoint. -/
theorem cable_step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (side : Bool) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < l.host.count)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac (cableStep side) r m (cableStep side).slots
      (StepResult l (readings m) i used (cable l.host before side i)) := by
  have hreg (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : readings r j = l.regValue j.val := ready j hj
  have tri (j : ℕ) (hj : j < 3) : readings m (l.host.cables+3*i+j) = before (l.host.cables+3*i+j) :=
    freeze _ (Or.inl ⟨by omega,by omega⟩)
  have t0 := tri 0 (by decide)
  have t1 := tri 1 (by decide)
  have t2 := tri 2 (by decide)
  simp only [Nat.add_zero] at t0
  have ends := fit.cableEnd
  have capacity := fit.quadEnd
  by_cases same : before (l.host.cables+3*i) = before (l.host.cables+3*i+1)
  · apply run_step_of_eval pub mac r m l (.cable side) i used _ ready
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t0,t1,same]
      omega
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,same,cable,Cube.HostScatter.Layout.cell,
        Packing.BottomReports.Writer.write]
  by_cases zero : before (l.host.cables+3*i+2) = 0
  · apply run_step_of_eval pub mac r m l (.cable side) i used _ ready
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t0,t1,t2,same,zero]
      omega
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,cable,
        Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.width,Packing.BottomReports.Writer.write]
  have cFit := fit.cableCell i hi side zero (by simpa [Cube.HostScatter.Layout.cell] using same)
  have sFit := fit.cableSource i hi side zero (by simpa [Cube.HostScatter.Layout.cell] using same)
  have relFit := fit.relativeEnd
  have bankFit := fit.cellEnd
  have offs := freeze (l.host.relative+2*i+side.toNat) (Or.inr (Or.inr (Or.inl ⟨by omega,by
    dsimp [Layout.supplied]; cases side <;> simp <;> omega⟩)))
  let cell := l.host.cell before i side
  have absBase := freeze (l.host.cells+2*cell+1) (Or.inr (Or.inr (Or.inr ⟨by omega,by change cell < l.cells at cFit; omega⟩)))
  dsimp only [cell] at absBase
  dsimp only [Layout.supplied] at relFit
  cases side <;> simp [Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.dest] at cFit sFit offs absBase <;>
    apply run_step_of_eval pub mac r m l (.cable _) i used _ ready
  all_goals first
    | simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,
        offs,absBase,appendQuad]
      omega
    | simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,offs,absBase,appendQuad,cable,
        Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.width,Cube.HostScatter.Layout.dest,
        Quad.words,Packing.BottomReports.Writer.write]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnTileSources

/-! # Affine terminal reads on a genuine finite candidate's tile runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site) (a : Attached N v) (i : Fin copies)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "u" => Equiv.symm tm (Prod.fst (Subtype.val a),i)
local notation "slots" => TileRuns.Slot R r literalWidth link g

/-- A copy-local port lane as seen at the old site's actual physical ordinal. -/
noncomputable def copyRead (k : Fin g) : Option (Fin (incoming out v)) :=
  read₀ (ord (.inr ⟨a,finProdFinEquiv (i,k)⟩))

local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i

private theorem live (k : Fin g) (s : slots) (hs : TileRuns.lookup u a.val.2.val k = some s) :
    ∃ ht : (FineView.layout N groupLane).attach (h.bundle.ports s) = v,
      readAt k = some (sourceOrder out edge port v
        (bundleLane N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room) v s ht)) := by
  have lane : groupLane (h.bundle.ports s) = ⟨a.val,finProdFinEquiv (i,k)⟩ :=
    (lookup_grouped_iff G hV count hg a.val i k s).mp hs
  let ht := (congrArg (fun j : Σ _ : Fin groups × Fin V, Fin (copies*g) => N.attach j.1) lane).trans a.property
  refine ⟨ht,?_⟩
  have ex : ∃ p, groupLane p = ⟨a.val,finProdFinEquiv (i,k)⟩ := ⟨h.bundle.ports s,lane⟩
  have unique : ex.choose = h.bundle.ports s := (groupLane).injective (ex.choose_spec.trans lane.symm)
  simp only [copyRead,sewnRead,Equiv.symm_apply_apply,sewnLane,dite_eq_left ex,unique,Equiv.symm_apply_apply,
    Option.map_some]

/-- Unoccupied old lanes are precisely zero clamps. -/
theorem copyRead_zero (k : Fin g) (hs : TileRuns.lookup (r:=r) (w:=literalWidth) (link:=link) u a.val.2.val k = none) :
    readAt k = none := by
  have no : ¬ ∃ p, groupLane p = ⟨a.val,finProdFinEquiv (i,k)⟩ := by
    rintro ⟨p,hp⟩
    let s := (TileRuns.port R r literalWidth link g).symm p
    have eqn : TileRuns.lookup u a.val.2.val k = some s :=
      (lookup_grouped_iff G hV count hg a.val i k s).mpr (by simpa [s] using hp)
    simp [hs] at eqn
  simp [copyRead,sewnRead,sewnLane,no]

/-- A live free slot reads its old tile offset inside the actual named
free-port word of the retained host. -/
theorem copyRead_free (k : Fin g) (f : FreePort R r literalWidth) (hs : TileRuns.lookup (link:=link) u a.val.2.val k = some (.inl f)) :
    ∃ p : Attached out v, p.val = (u,a.val.2) ∧
      (readAt k).map Fin.val = some (portStart out edge port v p+k.val) := by
  obtain ⟨ht,yes⟩ := live G hV count N h hg oldEdge oldPort edge port v a i k (.inl f) hs
  let p : Attached out v := ⟨(free f).1,(h.groupAligned hg room f).trans ht⟩
  have coord := TileRuns.lookup_free_lane hg room u a.val.2 k f hs
  have lane : (free f).2 = k := congrArg (fun z : Σ _ : FreeBlock R V, Fin g => z.2) coord
  refine ⟨p,congrArg Sigma.fst coord,?_⟩
  rw [yes,Option.map_some]
  apply congrArg some
  exact (portOrdinal out edge port v p (free f).2).trans (congrArg (portStart out edge port v p+·) (congrArg Fin.val lane))

/-- A linked bit reads the given lane of its real interval cable, at the
physical named source or target incidence (including a shared loop). -/
theorem copyRead_cable (k : Fin g) (side : Bool) (c : Cables R r literalWidth link g) (j : Fin (cableWidth c))
    (hs : TileRuns.lookup u a.val.2.val k = some (.inr (side,⟨c,j⟩))) :
    ∃ e : Incident out v, e.val = .inr c ∧
      (readAt k).map Fin.val = some (wireStart out edge port v e+j.val) := by
  obtain ⟨ht,yes⟩ := live G hV count N h hg oldEdge oldPort edge port v a i k (.inr (side,⟨c,j⟩)) hs
  cases side
  · let e : Incident out v := ⟨.inr c,Or.inl ((h.bundle.atEnd c false j).symm.trans ht)⟩
    refine ⟨e,rfl,?_⟩
    rw [yes,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v e j)
  · let e : Incident out v := ⟨.inr c,Or.inr ((h.bundle.atEnd c true j).symm.trans ht)⟩
    refine ⟨e,rfl,?_⟩
    rw [yes,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v e j)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover

/-! # Concatenating the per-copy exterior intervals within a grouped port -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped BigOperators Classical

/-- The actual copy-major intervals of a grouped word retain their new
source ordinals and shift the old offset by the copy's physical width. -/
noncomputable def copyIntervals (copies width : ℕ) (chunks : Fin copies → List Interval) : List Interval :=
  Finset.univ.toList.flatMap fun i => (chunks i).map (atOffset (i.val*width))

private theorem copyOrdinal {n m : ℕ} (i : Fin n) (j : Fin m) : (finProdFinEquiv (i,j)).val = i.val*m+j.val := by
  change j.val+m*i.val = _
  ac_rfl

/-- Repeated copying preserves the exact source classification of every old
bit, including zero clamps and empty grouped words. -/
theorem copies_cover {copies width next : ℕ} (read : Fin (copies*width) → Option (Fin next))
    (chunks : Fin copies → List Interval) (cover : ∀ i, Covers (chunks i) (fun j => read (finProdFinEquiv (i,j)))) :
    Covers (copyIntervals copies width chunks) read := by
  have mem (p : Interval) (hp : p ∈ copyIntervals copies width chunks) :
      ∃ i q, q ∈ chunks i ∧ atOffset (i.val*width) q = p := by
    simpa [copyIntervals,List.mem_flatMap,List.mem_map] using hp
  constructor
  · intro p hp
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    calc
      (i.val*width+q.oldStart)+q.width = i.val*width+(q.oldStart+q.width) := Nat.add_assoc ..
      _ ≤ i.val*width+width := Nat.add_le_add_left ((cover i).oldFit q hq) _
      _ = (i.val+1)*width := (Nat.succ_mul ..).symm
      _ ≤ copies*width := Nat.mul_le_mul_right width i.isLt
  · intro p hp j hj
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    exact (cover i).newFit q hq j hj
  · intro p hp j hj k hk
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    let l : Fin width := ⟨q.oldStart+j,(Nat.add_lt_add_left hj _).trans_le ((cover i).oldFit q hq)⟩
    have eqn : k = finProdFinEquiv (i,l) := Fin.ext (hk.trans ((Nat.add_assoc ..).trans (copyOrdinal i l).symm))
    rw [eqn]
    exact (cover i).agrees q hq j hj l rfl
  · intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨q,hq,l,hl,eqn⟩ := (cover i).covers j
    refine ⟨atOffset (i.val*width) q,List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,l,hl,?_⟩
    exact (copyOrdinal i j).trans ((congrArg (i.val*width+·) eqn).trans (Nat.add_assoc ..).symm)

/-- One physical width interval per copy of each genuine per-copy descriptor. -/
theorem copyIntervals_length {copies width : ℕ} (chunks : Fin copies → List Interval) :
    (copyIntervals copies width chunks).length = ∑ i, (chunks i).length := by
  simp [copyIntervals,List.length_flatMap]

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end
