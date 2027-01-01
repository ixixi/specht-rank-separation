module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0491
public import OAI.Computability.BorderVNP.PlaneProof.S0465B
public import OAI.Computability.BorderVNP.PlaneProof.S0408B
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0334
public import OAI.Computability.BorderVNP.PlaneProof.S0209

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeSeed

/-! # The actual grouped verifier grid and its complete chronological history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- One calibrated seed processor performs the full sparse immutable-record
computation, the two work scans, geometry, and all guesses within the strict
public exponent. Its cutoffs precede the arity, wiring and private witnesses. -/
theorem eventually_native_seed (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{1,0} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs scales.τ n
      let copies := TeamScales.width n scales.α
      ∃ plan : SeedPlan S n r d T copies headerFactor Q, ∃ wr : WidthRanges S (d+1) T (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine ∧ plan.TapeWithin S wr hm := by
  obtain ⟨A,a₀,B,b,J,j,u,hu,plans⟩ := eventually_measured_seed S hm scales physical headerFactor Q
  obtain ⟨v,hv,work⟩ := Compiled.eventually_native_budget S hm scales A a₀ B b J j 2 (5+64000*66^3) 3 Q
  refine ⟨A,a₀,B,b,J,j,min u v,lt_min hu hv,?_⟩
  filter_upwards [plans,work,eventually_native_bottom_range S scales,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n chosen all rows range hn
  intro r hr room d T copies
  let start := CoverScale.initialDepth (Cube D) r n
  let L := logWidth r n
  have depth : d+1=start := by
    have pos : 1 ≤ start := Nat.succ_pos _
    change start-1+1=start
    omega
  have stretch (z : ℝ) (le : min u v ≤ z) : (r:ℝ)≤2^((n:ℝ)^z) := room.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) le))
  obtain ⟨plan,sizes⟩ := chosen r hr (stretch u (min_le_left ..))
  have wr : WidthRanges S (d+1) T (60*L) := by rw [depth]; exact WidthRanges.of_ranges S (range r hr).2
  refine ⟨plan,wr,sizes,?_⟩
  intro teams time pins link inner Edge G order position σ fs f small fmt source
  have init := rows r hr
  dsimp only at init
  rw [←show d+1 = CoverScale.initialDepth (Cube D) r n from depth] at init
  have bound := all r hr (stretch v (min_le_right ..))
  dsimp only at bound
  rw [←show d+1 = CoverScale.initialDepth (Cube D) r n from depth] at bound
  exact bound plan.deep plan.compiled sizes fmt (Boundary.seedFormat_rows G order position copies) _ _ wr source
    (Boundary.seedTapeFrame_rowWork S plan G order position f small init.2 init.1)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSignedSelectedRange

/-! # The signed packet's actual two schemas and all its native word fits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.Normalized.EnrichedOuter Diagonal Diagonal.ExternalSew TeamScales Filter
open Cover.AddressCircuit CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- Fixed terminal tag capacity, independent of the length, chart and every
profile of the chronology. It includes the two sewn interval row shapes. -/
noncomputable def signedTagCapacity : ℕ := max 9 (birthTagBound e (0,false))

/-- Both word widths on the selected native signed tape. Its chronological
records retain their short scalar fields; the binding and report tables use
the actual hardware word. The same native capacity fits both anchor sorts
and every level of the ordered packet. -/
theorem eventually_signed_directory_bounds {a x : ℕ} (scale : EpochScales S a x)
    (holesCap g E : ℕ) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let log := logWidth r n
      let w := 60*log
      let native := log^(E+2)
      let tiles := CoverScale.sites (Cube D) start
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S start T)
      let live := teams scale.α scale.τ (fan S) n*tiles
      let shape := boundaryShape S start T
      let cap := signedTagCapacity (e := e)
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount axes depth) ≃ (Fin axes → Deck (depth+2)))
        (position : (Fin axes → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin axes → Deck (depth+2)) × Direction axes) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount axes depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ holesCap*GridHosts.tileCount axes depth →
        ∀ (dir : Directory.Layout) (_sites : dir.sites=tiles) (count : dir.entries=(fan S)^T*dir.sites)
          (number : e.Entry → ℕ) (positive : 0<shape.sites),
          let G := epoch S start w (Format.bottom (Seed.rows n r order position channels groups copies) holes w) T
          let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
          let L := FinalTies.tieSchema (shape.edges+4*live) live native
          let boxes := scheduledBoxes dir count number positive
          let rep := FinalReports.Spare.reports (C:=cells) (g:=g) (digits:=native) (E:=Fin dir.entries)
          let priv := FinalReports.Spare.priv (C:=cells) (g:=g) (digits:=native) (E:=Fin dir.entries)
          let rows := routingRows shape cells dir.entries live
          sourceVolume F L boxes rep ≤ A*rows*log^(max 2 (E+2)) ∧
          (256*sourceVolume F L boxes rep+2*rows+1 < 2^native ∧
            keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native ∧ Nat.clog 2 rows ≤ native ∧
            w ≤ native ∧ cells+1 < 2^w ∧ shape.sites ≤ 2^w) ∧
          (∀ z, F.width z ≤ native) ∧ (∀ z, L.width z ≤ native) ∧
          ∃ sh : ∀ z, (F.tags z).length ≤ cap, ∃ th : ∀ z, (L.tags z).length ≤ cap,
          let tpl := template F L boxes sh th priv rep
          let len := (roster shape.sites F L).length
          shape.sites < 2^native ∧ cells < 2^native ∧ len < 2^native ∧
          tpl.publicDepth ≤ native ∧ tpl.chunkDepth ≤ native ∧ tpl.recordDepth ≤ native ∧
          Nat.clog 2 (len+(cells+1)) ≤ native ∧ Nat.clog 2 ((shape.sites+1)+len) ≤ native := by
  obtain ⟨A,source⟩ := eventually_scheduled_sourceVolume S scale holesCap g 1 (E+2)
  refine ⟨A,?_⟩
  filter_upwards [source,eventually_signed_packet_room A (max 2 (E+2)) E,
    eventually_compiled_dimensions S scale,eventually_ge_atTop (2^(360*axes+60))] with n numerator capacity dim hn
  intro r hr start depth T log w native tiles cells live shape cap qe qa order position channels groups copies holes holesBound
    dir siteCount count number positive G F L boxes rep priv rows
  let seed := Seed.rows n r order position channels groups copies
  let base := Format.bottom seed holes w
  have dims := dim r hr
  have rowFit : rows≤r*n := by
    change routingRows shape cells dir.entries live ≤ r*n
    rw [count,siteCount]
    exact dims.2.2.1
  have num := numerator r hr order position channels groups copies holes holesBound cells live dir count number positive
    native (by change native≤1*native; omega)
  have volume : sourceVolume F L boxes rep ≤ A*rows*log^(max 2 (E+2)) := by
    rw [signedSource_width_irrel F boxes rep native w]
    exact num
  have range := capacity r hr rows (sourceVolume F L boxes rep) rowFit volume
  have low : 360*axes+60 ≤ log := by
    change 360*axes+60 ≤ logWidth r n
    rw [public_logWidth,← Nat.clog_pow 2 (360*axes+60) (by decide)]
    exact Nat.clog_mono_right 2 (hn.trans ((Nat.le_mul_of_pos_left n (by decide : 0<2)).trans (Nat.le_mul_of_pos_right _ hr)))
  have maxWidth : (360*axes+60)*log ≤ native :=
    (Nat.mul_le_mul_right log low).trans ((sq log).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have large : w ≤ native := (Nat.mul_le_mul_right log (Nat.le_add_left 60 (360*axes))).trans maxWidth
  have keySize : keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native := dims.2.2.2.1.trans maxWidth
  have logs : Nat.clog 2 rows ≤ native := by
    change Nat.clog 2 (routingRows shape cells dir.entries live) ≤ native
    rw [count,siteCount]
    exact dims.2.2.2.2.2.1.trans maxWidth
  have rowWords : rows+1 < 2^w := by
    have npos : 0 < n := (Nat.two_pow_pos _).trans_le hn
    have rn : r*n+1 ≤ 2*n*r := by nlinarith only [Nat.mul_pos npos hr]
    have boxed : 2*n*r ≤ 2^log := by
      change 2*n*r ≤ 2^logWidth r n
      rw [public_logWidth]
      exact Nat.le_pow_clog (by decide) _
    exact ((Nat.succ_le_succ rowFit).trans (rn.trans boxed)).trans_lt (Nat.pow_lt_pow_right (by decide) (by
      change log < 60*log
      omega))
  have cellsSmall : cells+1 < 2^w := (Nat.succ_le_succ (show cells ≤ rows by
    dsimp only [rows,routingRows,CellAddressCircuit.count]; omega)).trans_lt rowWords
  have sitesSmall : shape.sites ≤ 2^w := (show shape.sites ≤ rows by
    dsimp only [rows,routingRows,CellAddressCircuit.count]; omega).trans (by omega)
  have h9 : 9 ≤ cap := le_max_left ..
  have initial : base.Bounded cap native := Format.bounded_bottom seed holes w
    (fun v u hu => (Seed.row_fields n r order position channels groups copies v u hu).elim
      (fun h => h.le.trans ((by decide : 5≤9).trans h9)) (fun h => h.le.trans h9)) large
  have prior := (all_bounded S start w h9 (le_max_right ..) large base initial).1 T
  have full := prior.append (Sewn.schema_bounded (2*shape.edges+6*live) w h9 large)
  have fixar (z : FinalTies.Row (shape.edges+4*live) live) : (L.tags z).length ≤ cap := by
    change (List.ofFn Layer.kind).length ≤ cap
    simpa only [List.length_ofFn] using h9
  exact ⟨volume,⟨range,keySize,logs,large,cellsSmall,sitesSmall⟩,full.width,fun _ => le_rfl,full.fields,fixar,
    signedPacket_depths F L boxes full.fields fixar priv rep
      ((Nat.le_add_right (256*sourceVolume F L boxes rep) (2*rows)).trans_lt ((Nat.le_succ _).trans_lt range))⟩

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeGeometryWindow

/-! # The physical word clock available to the selected public output frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Epoch Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open SelectedSchedule EnrichedOuter VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

/-- The outcome of lowering, ceiling-padding, evaluating and writing one
specific geometry frame. The word width is the width used by the native
interpreter, including both sorted original-bundle banks when present. -/
def NativeGeometryReceipt {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P]
    {o active field : ℕ} (U degree n r w teams tiles origins : ℕ)
    (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (output : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ P) (Fin o × Fin field)) (x : X → Bool) : Prop :=
  let reserve := SeedPlan.profileReserve r n
  let table := geometryTable history order fit output x
  let ceiling := geometryGateCeiling U degree r n
  let bits := packetWords ceiling reserve o field*w
  table.size ≤ ceiling ∧ (table.reserve ceiling).size=ceiling ∧
    (GeometryAdviceRate.ticks ceiling reserve o field w+bits+reserve+deliveryScanTicks origins teams tiles:ℕ) <
      (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
    GeometryAdviceRate.ticks ceiling reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ)

/-- The schedule supplies this numerical bound for every finite DAG on this
particular length, teams, original sites, and physical word width. -/
def NativeGeometryWindow (U degree n r w teams tiles origins rows : ℕ) : Prop :=
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o mult : ℕ}
    (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (output : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ P) (Fin o × Fin w)) (x : X → Bool),
    1 ≤ w → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
    history.size+output.size+o*w ≤ mult*history.size+U*rows*(logWidth r n)^degree →
    NativeGeometryReceipt U degree n r w teams tiles origins history order fit output x

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a x E dlog Q A B j : ℕ} {scale : EpochScales S a x}

/-- The numerical window for the *chosen* physical sites and actual number
of original bundles. Its constant precedes all geometry runs and field data. -/
theorem JointSchedule.eventually_native_geometry_window (b : JointSchedule scale (E+1) dlog Q A B j)
    (U degree : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) d
      let T := epochs scale.τ n
      let C := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let R := b.physical.teamsPred n+1
      let J := (fan S)^T*tiles
      let rows := routingRows (boundaryShape S (d+1) T) C J (R*tiles)
      NativeGeometryWindow U degree n r (b.physical.word n) R tiles J rows := by
  filter_upwards [b.eventually_reserved_geometry_charge degree U power] with n clock
  intro r d tiles T C R J rows
  let start := CoverScale.initialDepth (Cube D) r n
  have level : d+1=start := Nat.sub_add_cancel (by change 1 ≤ start; exact Nat.succ_pos _)
  have card : tiles=CoverScale.sites (Cube D) start := (seedPortCount (D:=D) d).trans (congrArg _ level)
  change NativeGeometryWindow U degree n r (b.physical.word n) R tiles ((fan S)^T*tiles)
    (routingRows (boundaryShape S (d+1) T) (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((fan S)^T*tiles) (R*tiles))
  rw [card,level]
  intro X Y P _ _ _ active o mult history order fit output x hw paid bound
  exact clock history order fit output x hw paid bound

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsBucketProgram

/-! # The native sparse emitter and stable bucketer on one physical memory image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Diagonal.ExternalSew.Fragments

/-- Consecutive linked stages of the physical cell-input preparation. -/
def emitBucket : Code := program.seq FragmentBucket.program

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
variable (a : SignedTaskArena.Layout) (ctl u v k : ℕ)
local notation "mem" => readings m
local notation "head" => readings pub 0
local notation "f" => Layout.fromFrame head mem
local notation "b" => FragmentArena.Layout.bucket (SignedTaskArena.Layout.fragments a) (List.length (Layout.stream f mem))

/-- All genuine quadruples are collected and scattered on the same physical memory.
The proof exposes the actual intermediate trace and the image it produced. Its
dynamic occupied row count and the six bucketer operands come from that image. -/
theorem emitBucket_run (fit : (f).Fits w mem) (ptr : mem (head+92) = ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val) = a.controls i.val) (low : head+112 ≤ ctl)
    (below : ctl+37 ≤ a.fragments.quads) (cables : (f).host.count = a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11) = a.cube.cells)
    (high : a.endAddress w u v k < 2^w) :
    BoundedRun pub mac emitBucket s m (287+19*a.cube.cells+294*(2*a.cube.cables+a.cube.maxRows))
      (fun z => ∃ es r mr, Runs pub mac program s m es r mr ∧ readings mr=(f).image mem ∧
        traceCost es ≤ 256*(2*(f).host.count+(f).count+1) ∧
        FragmentBucket.Result b (Layout.bucketTag fit b rfl cellCount.symm)
          (fun i => fieldValue (Layout.bucketRow f mem b rfl i)) (.ofWords r mr) z) := by
  have cells : (b).cells=(f).cells := cellCount.symm
  have base : (b).quads=(f).quads := by
    change a.fragments.quads = mem (mem (head+92)+28)
    rw [ptr]
    exact (words ⟨28,by decide⟩).symm
  obtain ⟨es,r,mr,emit,et,read⟩ := program_run pub mac s m f rfl fit
  change readings mr = (f).image mem at read
  obtain ⟨bounds,header,fr,cr⟩ := FragmentArena.bucket_after_emitter a mem ptr words low below cables raw high
  have inp := Layout.bucket_input fit b base rfl cells
  obtain ⟨fs,t,mt,sc,st,result⟩ := FragmentBucket.program_runs pub mac r mr b _ _ head ctl bounds
    (read ▸ inp) rfl (read ▸ header) fr cr
  refine ⟨es++fs,t,mt,.seq emit sc,?_,es,r,mr,emit,read,et,result⟩
  have occupied : ((f).stream mem).length ≤ 2*(f).host.count+(f).count := by
    simpa only [Layout.stream,List.length_map,List.length_range] using
      stream_length (f).host mem (fun c => mem ((f).supplied+c)) ((List.range (f).count).map ((f).row mem))
  change (f).count ≤ a.cube.maxRows at raw
  change traceCost fs ≤ 31+19*a.cube.cells+38*((f).stream mem).length at st
  rw [Transmission.cost_append]
  omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
