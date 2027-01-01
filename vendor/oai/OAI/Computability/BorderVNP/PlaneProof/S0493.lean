module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0459
public import OAI.Computability.BorderVNP.PlaneProof.S0488
public import OAI.Computability.BorderVNP.PlaneProof.S0274
public import OAI.Computability.BorderVNP.PlaneProof.S0489
public import OAI.Computability.BorderVNP.PlaneProof.S0489B
public import OAI.Computability.BorderVNP.PlaneProof.S0472
public import OAI.Computability.BorderVNP.PlaneProof.S0449
public import OAI.Computability.BorderVNP.PlaneProof.S0449B
public import OAI.Computability.BorderVNP.PlaneProof.S0486B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeTerminalCell

/-! # Restoring the true owned cell from the native terminal geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs DiagonalTallyCellReports RoutingISA.SparseExterior RoutingISA.CompactMachine

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 "L₀" => FinalTies.tieSchema s.edges n w
local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 "y₀" => Retained.branch aug ord fit x word
local notation3 "z₀" => src.eval y₀
local notation3 "h₀" => keep.eval y₀
local notation3 "read₀" => Sum.elim z₀ h₀
local notation3 "c₀" => TerminalTable.cell F cp z₀
local notation3 "off₀" => TerminalTable.bitStart F z₀
local notation3 "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- A single genuine geometry return fixes both the public routing image and the
private packet directory for every real cell. After the sparse byte decoder, that
cell's input comprises its original private wires, full restored supply, and the
actual count-and-use tail of its owning team's report. -/
theorem returned_owned_cell (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) es after result)
    (places : Fin (C+1) → CellPacket.Placed Orig) (shape : TypedBatch.SourceShape places G₀)
    (c : Fin C) (originalTables : (places c.castSucc).factors=fs)
    (l : ReportLayout) (r : ReportCell l) (cursor : LocalReportCursor)
    (reportFields : (G₀).privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      (G₀).reports c.castSucc=countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) l.gadgets l.countWidth)
    (field : SparseExterior.Field) (supply : List Bool) (restored : field.values=supply++r.bits) :
    logicalCell (places c.castSucc) (bindingRows r.bundles cursor) field =
      FinalCell.withWiring
        (FinalCell.cellInput N (fun v => (cell v).val) rows.site rows.edge ports (fun i => (c₀ i).val) state c.val
          l.gadgets l.countWidth (supply++r.bits)) (bindingRows r.bundles cursor) := by
  obtain ⟨_,_,actual⟩ := returned F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr hk original livePorts controls src keep aug ord fit x word cp N rows ports cell state fs
    hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit
    limitRoom bounds sourceRoom descRoom header width run
  let p := places c.castSucc
  have canonical := actual c (fun _ => 0) 0 0 0 0 0 []
  have placed : p.directory=((G₀).placed c.castSucc hdr (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (p.boxes.map (Source.factors p.factors)) p.rows p.reports =
      CellSparse.Directory.mk (((G₀).cellBoxes c.castSucc).map (Source.factors fs)) ((G₀).cellRecords c.castSucc)
        ((G₀).reports c.castSucc)
    simp only [p,shape.boxes,shape.records,shape.reports,originalTables]
  have target := placed.trans canonical
  rw [reportFields.2] at target
  have privateBits := (shape.privateWires c.castSucc).trans reportFields.1
  change CellInput.mk (BottomReports.appendRows p.directory _) (places c.castSucc).privateWires field.values = _
  rw [target,privateBits,restored]
  rfl

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterPreparedColumns

/-! # Recovering the host's source columns from the native interval and pair-directory images -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA RoutingISA.Evaluator RoutingISA.CubeArena RoutingISA.LocalRow VPVNP.BurstRAM Physical Physical.Owned Tally
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0489 (array_word)

variable {ar : CubeArena.Layout} {il : NativeIntervals.Layout} {w frame controls R broadcast : ℕ}
variable {axis : Fin (ar.n+1)} {before dir orig after mem : ℕ → ℕ}

/-- Geometry of the genuine processed cable and chooser arrays. Every cable row is
stored below the secondary header, and its labels and ordinal belong to the public arena. -/
structure CableColumns (ar : CubeArena.Layout) (frame : ℕ) (il : NativeIntervals.Layout) (before : ℕ → ℕ) : Prop where
  labels : il.labels = ar.publicBase
  ordinals : il.ordinals = ar.ordinalBase
  cables : frame+112 ≤ il.cables ∧ il.cables+3*il.count ≤ ar.header.header
  count : il.count ≤ ar.cables
  endpoints : ∀ i < il.count, il.src before i < ar.cells ∧ il.dst before i < ar.cells

/-- Actual pre-transmission directory construction and the returned interval image
supply all host columns, including unused rows and diagonal or antipodal label pairs.
Only memory words outside the evaluator's mutating arrays are transported. -/
theorem residentRows_of_columns (l : Layout) (space : CableColumns ar frame il before)
    (fit : NativeIntervals.Layout.Fits il w before) (interval : il.Image before il.count dir)
    (low : ∀ x < ar.publicBase, dir x = orig x)
    (entry : NativeEntry ar frame controls axis R (powerHeaderImage ar broadcast dir) orig after)
    (primary : frame+112 ≤ ar.header.header)
    (transfer : ∀ x, x < ar.records → (x < ar.header.header+13 ∨ ar.publicBase ≤ x) →
      x ≠ frame+13 → x ≠ frame+46 → mem x = after x)
    (shape : l.count = il.count ∧ l.alphabet = il.alphabet ∧ l.cables = il.cables ∧ l.labels = il.labels ∧
      l.ordinals = il.ordinals ∧ l.pairs = ar.pairDirectory)
    (banks : l.blocks = ar.header.blocks ∧ l.bc = ar.h*ar.b ∧ l.bankWidth = bankWidth ar.n ar.b ar.h ar.K ar.s ∧
      l.selectorWidth = selectorWidth ar.n ar.K ar.h) :
    ResidentRows l il before dir mem ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  obtain ⟨num,alpha,cables,labels,ordinals,pairs⟩ := shape
  obtain ⟨scheduled,result,written⟩ := entry.image
  obtain ⟨hdr,labHi,group,owners,pairEnd,hostEnd,_,_⟩ := ar.writer_order
  have groupLow : ar.publicBase ≤ ar.groupWeights := (Nat.le_add_right ..).trans labHi
  have power : ar.powerBase ≤ ar.groupWeights := (Nat.le_add_right ..).trans ar.group_order.2.2.2.2.2.2.2.1
  have above (x : ℕ) (lo : ar.publicBase ≤ x) (hi : x < ar.records) : mem x = after x :=
    transfer x hi (.inr lo) (by omega) (by omega)
  have selected (x : ℕ) (lo : ar.publicBase ≤ x) (hi : x < ar.powerBase) : mem x = dir x :=
    (above x lo (by omega)).trans ((scheduled_before ar result written.pairRows ⟨rfl,rfl,rfl,rfl,rfl⟩ (by omega)).trans
      (array_word ar dir broadcast lo hi))
  have cable (r : Fin il.count) (off : ℕ) (lim : off < 3)
      (word : il.cables+3*r.val+off ∈ [il.cables+3*r.val,il.cables+3*r.val+1,il.cables+3*r.val+2,
        il.labels+il.src before r.val,il.labels+il.dst before r.val]) :
      mem (il.cables+3*r.val+off) = before (il.cables+3*r.val+off) := by
    have bounds := space.cables
    have valid := r.isLt
    have preserve := fit.input r.val valid _ word
    exact (transfer _ (by omega) (.inl (by omega)) (by omega) (by omega)).trans
      ((entry.low _ (by omega)).trans ((low _ (by omega)).symm.trans (interval.outside _ preserve.1 preserve.2)))
  have endpoints (r : Fin il.count) : l.cell mem r.val false = il.src before r.val ∧
      l.cell mem r.val true = il.dst before r.val ∧ l.width mem r.val = il.width before r.val := by
    simp only [Layout.cell,Layout.width,NativeIntervals.Layout.src,NativeIntervals.Layout.dst,NativeIntervals.Layout.width,
      cables,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
    exact ⟨cable r 0 (by decide) (by simp),cable r 1 (by decide) (by simp),cable r 2 (by decide) (by simp)⟩
  have labelHi := (arena_label_arrays ar).2.1
  have ordinalLo := ar.group_order.2.2.2.2.2.1
  have ordinalEnd : ar.ordinalBase+ar.cables = ar.powerBase := rfl
  refine ⟨num,alpha,endpoints,?_,?_,?_,banks⟩
  · intro r side
    rw [labels]
    have valid := space.endpoints r.val r.isLt
    have cell : l.cell mem r.val side < ar.cells := by cases side <;> first
      | exact (endpoints r).1 ▸ valid.1
      | exact (endpoints r).2.1 ▸ valid.2
    have atLabel : il.labels+l.cell mem r.val side ∈
        [il.cables+3*r.val,il.cables+3*r.val+1,il.cables+3*r.val+2,il.labels+il.src before r.val,il.labels+il.dst before r.val] := by
      cases side
      · simp [(endpoints r).1]
      · simp [(endpoints r).2.1]
    have preserve := fit.input r.val r.isLt _ atLabel
    exact (selected _ (space.labels ▸ Nat.le_add_right ..) (by rw [space.labels]; omega)).trans (interval.outside _ preserve.1 preserve.2)
  · intro r
    rw [ordinals]
    have bound := r.isLt.trans_le space.count
    exact selected _ (space.ordinals ▸ ordinalLo.trans (Nat.le_add_right ..)) (by rw [space.ordinals]; omega)
  · have result := Padding.tripleWords_of_image (n := ar.n) written.pairRows rfl
    intro u v
    let x := ar.pairDirectory+3*(HostAddress.code u*ar.header.d^(ar.n+1)+HostAddress.code v)
    have pos : ar.publicBase ≤ x := by dsimp only [x]; omega
    have upper : x+2 < ar.records := by
      have key := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
      change HostAddress.code v+ar.header.d^(ar.n+1)*HostAddress.code u < ar.header.d^(ar.n+1)*ar.header.d^(ar.n+1) at key
      have small : HostAddress.code u*ar.header.d^(ar.n+1)+HostAddress.code v < ar.alphabet^2 := by
        simpa only [CubeArena.Layout.alphabet,pow_two,Nat.add_comm,Nat.mul_comm] using key
      dsimp only [x]; omega
    rw [pairs]
    exact ⟨(above x pos (by omega)).trans (result u v).1,(above _ (by omega) (by omega)).trans (result u v).2.1,
      (above _ (by omega) upper).trans (result u v).2.2⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeRead

/-! # The complete saved state of the native geometry, work and record-tape node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "result" => node r i S header leaf rect edgeRect fits hm
local notation3 (prettyPrint := false) "format₁" => ProgramSchemas.innerRound path last high k E np w i S
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim words (NamedReceipt.word (st) (r.fits i c) q)) ∘ Sum.inl
local notation3 (prettyPrint := false) "factor" => (path.pattern i).record
local notation3 (prettyPrint := false) "T" => bound i.val
local notation3 (prettyPrint := false) "M" => InheritedBank.loadMultiplier e*factor*k*T
local notation3 (prettyPrint := false) "U" => (measured_population_cap (I := Cube D) (B := (path.pattern i).bins.Bin) e H).choose*(factor*k*T)

include previous in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Every attained histogram receives the actual geometry, both physical width
columns, and every ordered row of each true saved private program. -/
theorem node_read (base : (PortTable.mk np leaf header).Widths bits w)
    (positive : ∀ j : Fin b,0<bound j.val)
    (growth : ∀ j : Fin b, InheritedBank.loadMultiplier e*(path.pattern j).record*k*bound j.val ≤ bound (j.val+1))
    (word : ∀ j : Fin b,2*bound (j.val+1)<2^w)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    Read header leaf bound (i.val+1) format₁ current pr ((result).eval a₀ ∘ Sum.inl) := by
  let prior := fun j : Fin k => y j ∘ Sum.inl
  have hw := r.widthNode_read header leaf rect fits names position bound base positive growth word i c q old prior
    (fun j => (previous j).widths)
  let select : ((Fin k × ww i.val) ⊕ Words (A i) e.count w) → input :=
    Sum.map (fun z => (z.1,Sum.inl z.2)) id
  let oldWords := Sum.elim (fun z : Fin k × ww i.val => prior z.1 z.2) (NamedReceipt.word (st) (r.fits i c) q)
  have assigned : (Frame.initial select).eval a₀ = oldWords := by
    funext z
    cases z <;> exact Frame.initial_eval select a₀ _
  have equal : (widthStep r i S header rect fits).eval a₀ ∘ Sum.inl = (r.widthNode header rect fits i).eval oldWords ∘ Sum.inl := by
    funext z
    exact (Frame.subst_eval _ _ _ _).trans (congrArg (fun y => (r.widthNode header rect fits i).eval y (.inl z)) assigned)
  apply readWith r i S header leaf rect edgeRect fits hm c q old y (widthStep r i S header rect fits)
    names position bound previous base (positive i) room
  rw [equal]
  exact hw

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalStagedSewnImage

/-! # Chronological site readback on the same staged bus as the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork PackedHistoryCircuit.TerminalCells
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies=R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "lane" => groupedLane G V hV groups copies count
local notation "params" => (⟨R,r,G.program.length+t,link,g,V⟩ : FieldExport.Params)
local notation "room" => gridRoom G hV
local notation "out" => FieldExport.finalLayout params h
local notation "rowPort" => (finProdFinEquiv : Fin groups × Fin V ≃ Fin (groups*V)).toEmbedding
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ Geo : Type} [Fintype σ] [Fintype Geo] {s C k w : ℕ}
    (F : Fields s old (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
    (S : Format) (siteID : N.Site ↪ Fin s) (oldEdge : N.Edge ↪ Fin old)
    {a : ℕ} (oldPort : (Fin groups × Fin V) ↪ Fin a) (progs : Site.Programs N)
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "B" => FieldExport.fields F params name
local notation "raw" => physicalOperands G hV count hg small F name present
local notation "key" => (siteID.trans F.sites).trans Fin.valEmbedding
local notation "restored" => sewnPrograms N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port progs

/-- The final signed emitter reads its genuine post-sewing chronological tape on
the bus with the new per-site extents. The public fragment compiler still reads
the old geometry columns and their real occupation bits on this bus. -/
theorem staged_terminal_joint_image {Γ : Type} [Fintype Γ] (src : Frame Γ (σ ⊕ Bool)) (input : Γ → Bool) (y : S.Output Geo s w w → Bool)
    (zero : src.eval input (.inr false)=false) (capacity : groups*V=a) (same : ∀ p, (finProdFinEquiv p).val=(oldPort p).val)
    (previous : Views.EndpointData N F siteID oldEdge rowPort (src.eval input ∘ Sum.inl))
    (post : Views.EndpointData out B siteID edge port (src.eval input))
    (occupied : ∀ i, src.eval input (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (history : S.schema.Image (fun z => y (.inr z)) key (fun v => (progs v).program))
    (widths : ∀ v b, value (fun j => y (.inl (.inr (siteID v,b,j)))) =
      if b then (progs v).program.size else (progs v).program.work)
    (fit : ∀ v, (progs v).program.size + incoming out v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (Sewn.schema (2*old+6*(R+1)*V) w)).Image
      ((stagedHistory (Sewn.terminalHistory S F.sites raw)).eval (Sum.elim ((stagedSource B src).eval input) y)) key (fun v => ((restored) v).program) := by
  rw [stagedHistory_eval (Sewn.terminalHistory S F.sites raw) B src input y]
  exact terminal_joint_image G hV count N h hg small F name present S siteID oldEdge oldPort progs
    (src.eval input) y zero capacity same previous post occupied history widths fit one

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end
