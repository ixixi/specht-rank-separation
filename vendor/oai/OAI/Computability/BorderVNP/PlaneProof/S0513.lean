module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0507
public import OAI.Computability.BorderVNP.PlaneProof.S0482
public import OAI.Computability.BorderVNP.PlaneProof.S0482B
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0461B
public import OAI.Computability.BorderVNP.PlaneProof.S0502
public import OAI.Computability.BorderVNP.PlaneProof.S0507B
public import OAI.Computability.BorderVNP.PlaneProof.S0488B
public import OAI.Computability.BorderVNP.PlaneProof.S0156

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedCubeDictionary

/-! # Complete signed field cube histories from the actual returned transmission

Fix the exterior transmission and its decoded common rows. The signed
initializer and native team traversal run from the actual routing endpoint.
Their full return tuples are in bijection with the remaining private choices.
The task and lookup addresses include the genuine sparse fragment allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "sa" => signedPlanArena L R header profile cells cables maxRows stride table params
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ group
local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "fresh" => CubeArena.Layout.stop ar
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "single" => CubeArena.Layout.singleBank ar

variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
local notation "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local notation "mac" => fun u : Fin (R+1) => TeamHistory.macros (H u)
local notation "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "original" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))

set_option maxHeartbeats 1600000 in
/-- All physical installer and owned-group paths on the observed exterior
and true signed allocation are represented exactly once. Their final lookup
operands and entire field product correspond to their recovered raw term. -/
theorem signed_route_dictionary
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) ((mac) u) ((regs) u) ((original) u)),
      ∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            (∀ x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth), group (x.row axis).1=u →
              (V.bankData R next packet single).Holds out.val.2.2 x) ∧
            (∃ mid : Memory w, CubeTriple.Readback
              (l:=(ar).scanner (readings ((pub) u) 0) u.val (axis).val (ar).rowSelectorBits)
              (V.bankData R next packet single) number (ar).powerBase (ar).vertexBase (ar).publicBase mid out.val.2.2 ∧
              ∀ a < fresh, mid a=(original) u a)) ∧
          (∏ u, ∏ i, (Y u).scalar i) = cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2 := by
  let fr (u : Fin (R+1)) := (sa).lookupFrame (V.teamPairs R raw u).length
  let A := V.bankData R raw packet single
  have space (u : Fin (R+1)) : readings ((pub) u) 0+112 ≤ fresh ∧ CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w := by
    have cap := (congrArg List.length (V.numbered_pairs R raw u)).symm ▸ CubeAllocation.team_count ar axis number u.val
    obtain ⟨lo,ds,_,_,rf,ids,top⟩ := (sa).lookup_rooms A rfl cap (reportCap u) digits (room u).primary word
    exact ⟨lo,ds.trans_lt (by omega)⟩
  have loadedFields u := writer.returned_constant_fields ar (readings ((pub) u) 0) count (tab u) (room u).primary
    (frame u) _ ptr u (fields u)
  have one (u : Fin (R+1)) : ∃ x : Evaluator.Returns (CubeDeck.install table) ((pub) u) ((mac) u) ((regs) u) ((original) u),
      DiagonalResidueRAM.TraceOK x.val.1 [] x.val.1.length ∧ traceCost x.val.1 ≤ (CubeDeck.install table).slots ∧
        CubeDeck.At table (fr u) fresh (readings x.val.2.2) ∧ ∀ a < fresh, x.val.2.2 a=(original) u a := by
    obtain ⟨es,z,mz,run,cost,deck,keep,clean⟩ := CubeDeck.install_run table (fr u) fresh ((pub) u) ((mac) u) ((regs) u)
      ((original) u) (space u).1 (space u).2 wide (loadedFields u)
    exact ⟨⟨(es,z,mz),run⟩,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,cost,deck,keep⟩
  choose init ok cost deck kept using one
  let loaded (u : Fin (R+1)) := (init u).val.2.2
  let scan (u : Fin (R+1)) := (ar).scanner (readings ((pub) u) 0) u.val (axis).val (ar).rowSelectorBits
  let actual := (ar).header.header+13
  let claim := (ar).header.header+13+(ar).header.entries
  have setup (u : Fin (R+1)) : PhysicalSetup (l:=scan u) A number (ar).powerBase (ar).vertexBase (ar).publicBase actual claim
      (decl).2 ((pub) u) (loaded u) := by
    have fit := CubeDeck.fits table (fr u) fresh (readings ((pub) u) 0) (space u).1 (space u).2 wide
    obtain ⟨metadata,received⟩ := writer.replayInputs_after_install ar decl group symbols u (fr u) (CubeDeck.entry table) count
      banks spacing (room u) (tab u) (frame u) (scanner u) fit (loadedFields u) (init u).property
    exact (ar).replaySetup (V.owners R) Fin.valEmbedding raw.1 u ((pub) u) (loaded u) decl (delivery.receivedRows g group)
      rfl emits (room u) metadata received
  have primary (u : Fin (R+1)) (j : ℕ) (low : j<112) (other : j≠13) :
      readings (loaded u) (readings ((pub) u) 0+j)=src u (readings ((pub) u) 0+j) := by
    have a := (Nat.add_lt_add_left low (readings ((pub) u) 0)).trans_le (room u).primary
    have keep := congrArg Fin.val (kept u _ ((Nat.add_lt_add_left low (readings ((pub) u) 0)).trans_le (space u).1))
    exact keep.trans (writer.returned_static ar (readings ((pub) u) 0) count (tab u) u _
      (a.trans_le (Evaluator.secondary_le_records ar)) (by rw [frame u]; exact Nat.add_left_cancel.mt other))
  have originalFrame (u : Fin (R+1)) : Frame.resident {(fr u) with count:=readings (loaded u) (readings ((pub) u) 0+46)}
      (readings ((pub) u)) (readings (loaded u)) := by
    obtain ⟨ds,_,rf,wd,vt⟩ := pointers u
    obtain ⟨z,o,rec,_⟩ := fields u
    exact ⟨rfl,(primary u 78 (by decide) (by decide)).trans (scanner u).triples,(primary u 79 (by decide) (by decide)).trans rec,
      (primary u 80 (by decide) (by decide)).trans rf,(primary u 45 (by decide) (by decide)).trans ds,
      (primary u 81 (by decide) (by decide)).trans z,(primary u 82 (by decide) (by decide)).trans o,
      (primary u 83 (by decide) (by decide)).trans wd,(primary u 84 (by decide) (by decide)).trans vt⟩
  obtain ⟨E,cert⟩ := V.native_owned_dictionary R raw scan (fun _ => packet) (fun _ => single) (fun _ => (ar).powerBase)
    (fun _ => (ar).vertexBase) (fun _ => (ar).publicBase) (fun _ => actual) (fun _ => claim) (decl).2 pub mac
    (fun u => (init u).val.2.1) loaded setup
  let c := ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply
  let J := Equiv.piCongrRight (fun u => CubeDeck.prepend table c (init u))
  refine ⟨E.trans J,fun f => ?_⟩
  let next := V.withPrivate R raw f
  obtain ⟨teams,product⟩ := cert f
  constructor
  · intro u
    obtain ⟨bits,charge,read,_⟩ := teams u
    have ready := V.signed_cube_of_readback R next u header profile cells cables maxRows stride table params ((pub) u)
      (loaded u) (E f u).val.2.2 (offsets u) (control u) read (deck u) (originalFrame u)
      ((primary u 47 (by decide) (by decide)).trans (fields u).2.2.2)
      ((primary u 71 (by decide) (by decide)).trans (pointers u).destination) (room u).primary word (reportCap u) digits
    change DiagonalResidueRAM.TraceOK ((init u).val.1++(E f u).val.1) _ ((init u).val.1++(E f u).val.1).length ∧
      traceCost ((init u).val.1++(E f u).val.1) ≤ _ ∧ _
    exact ⟨by simpa only [List.nil_append,List.length_append] using (ok u).append bits,
      (RAMBuckets.cost_append ..).trans_le (Nat.add_le_add (cost u) charge),ready.1,ready.2,
      fun x own => read.views x (congrArg Fin.val own),loaded u,read,kept u⟩
  · refine (Finset.prod_congr rfl fun u _ => ?_).trans product
    exact V.cubeInputs_product R next u packet _ rfl table fresh _ fixed

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPreparedTeam

/-! # Checked public values after an actual physical task preparation

The supplied preparation can include stable fragment bucketing and sparse
exterior emission. The numerical proof uses the frame, call owners, logical
cell inputs and field reports of the RAM actually returned by that program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (routed : V.Raw R) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
  (codec : Cells.Codec) (prep : Code) (pub : Arg → Word w) (regs : Bank w) (mem : Memory w)
  (length ticks burst clock : ℕ)

local notation "Y" => V.signedInputs R routed u header profile cells cables maxRows stride entry params
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel

/-- Physical report chronology and the decoded operands at a team's actual
returned preparation, including its separate private, burst and outer clocks. -/
structure PreparedTeam where
  /-- The physical pin tests, cell copies and bundle-control writer. -/
  stage : OpenSuffix.Inputs
  ready : OpenSuffix.Ready stage (pub 0).val (readings mem) w
  /-- Owned report rows in native visit order. -/
  rows : List Reports.Row
  /-- Number of binary digits in each reported field-element count. -/
  digits : ℕ
  /-- Physical ordinal of each host cell assigned to this team. -/
  order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u}
  localSites : ∀ v, (S.site v).Local
  schemas : ∀ v, (S.site v).Schema
  relative : ∀ v, (S.site v).RelativeBoxes
  fieldCodes : S.values=FieldPowers.entry (Fintype.equivFin F).symm
  locality : ∀ i, (Merged.rowSite V R z u rows order i).Local
  range : ∀ i, let site := Merged.rowSite V R z u rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u rows order i))=some obs →
      ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F
  fit : ∀ i, let site := Merged.rowSite V R z u rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u rows order i))=some obs →
      (obs.filterMap Prod.snd).length < 2^digits
  openingTime : stage.cost (pub 0).val (readings mem) ≤ ticks
  native : prep.nativeOnly=true
  wide : 2*Fintype.card F<w
  privateRoom : 2*Fintype.card F<fuel
  oneWord : 1 ≤ TeamScales.width length (1/2)
  wordCap : TeamScales.width length (1/2) ≤ burst
  choiceCap : length^25 ≤ clock
  reports : ∀ opened : Evaluator.Returns OpenSuffix.code pub mac regs mem,
    readings opened.val.2.2=stage.image (pub 0).val (readings mem) → CubePacket.Prepared Y pub mem →
    ∃ E : TaskReadback.Matrices F digits rows ≃ Evaluator.Returns prep pub mac opened.val.2.1 opened.val.2.2,
    ∀ c, let out := E c
      (∀ i : Fin rows.length, ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits =
        FiniteScalarRounds.stream F (c i)) ∧
      ∃ (X : Cells.Inputs F) (fields : ℕ → SparseExterior.Field), Cells.Prepared X pub out.val.2.2 length (codec.withFields fields) ∧ CubePacket.Prepared Y pub out.val.2.2 ∧
        CubePacket.Sources Y X.layout ∧ Merged.RowInputs V R bank z u digits rows order X c ∧
        CellDispatch.Frame.ofMemory pub out.val.2.2=⟨X.layout.team,X.layout.calls,X.layout.cells⟩ ∧
        (∀ i < X.layout.cells, (out.val.2.2 (X.layout.call i)).val=X.layout.owner X.publicMem i) ∧
        traceCost opened.val.1+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+(Y).cost ≤ ticks

variable {V R routed bank z u header profile cells cables maxRows stride entry params codec prep pub regs mem length ticks burst clock}

/-- The field contribution of the actual preparation and both native private
routines at a passing routed team equals its checked public factor. -/
theorem PreparedTeam.passing_public
    (H : PreparedTeam V R routed bank z u header profile cells cables maxRows stride entry params codec prep pub regs mem length ticks burst clock)
    (fixed : ∀ p, L.table p=entry) (decoded : V.readPublic R z=routed.1) (original : CubePacket.Prepared Y pub mem)
    (pad : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem)) :
    boundedWeight pub lib ret fuel (codeFor prep) regs mem ticks burst clock=V.ownedPublicValue R entry bank z u := by
  obtain ⟨opened,image,_,after⟩ := passing_stage (F:=F) pub length regs mem codec prep H.stage H.ready ticks burst clock pad H.openingTime
  obtain ⟨E,receipt⟩ := H.reports opened image original
  choose X fields prepared held loc rowInputs frame owner costs using fun c => (receipt c).2
  let Bnd := Evaluator.BoundedReturns prep pub mac opened.val.2.1 opened.val.2.2 (ticks-traceCost opened.val.1) burst clock
  let := Fintype.ofFinite Bnd
  have clockOne : 1 ≤ clock := by
    have nonzero : length≠0 := by
      intro h
      have one := H.oneWord
      rw [h] at one
      norm_num [TeamScales.width,Real.zero_rpow] at one
    exact (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero nonzero)).trans H.choiceCap
  have within c : Within (ticks-traceCost opened.val.1) burst clock (E c).val.1 :=
    ((E c).property.nativeOnly_limits H.native).mono (by have := costs c; omega) (Nat.zero_le _) clockOne
  let real : TaskReadback.Matrices F H.digits H.rows ≃ Bnd := E.trans
    ⟨fun out => ⟨out,by simpa only [Equiv.apply_symm_apply] using within (E.symm out)⟩,
      Subtype.val,fun _ => rfl,fun _ => rfl⟩
  have scored (c) := Merged.hostFactor_rowScore_memory V R bank z u H.digits H.rows H.order (X c) c (rowInputs c)
    pub (E c).val.2.2 (frame c) (owner c)
  have native c : weight pub lib ret fuel prep opened.val.2.1 (E c).val.1 *
      boundedWeight pub lib ret fuel privateReturns (E c).val.2.1 (E c).val.2.2
        (ticks-traceCost opened.val.1-traceCost (E c).val.1) burst clock =
        (∏ i, Merged.rowScore V R bank z u H.digits H.rows H.order i (c i)) * ∏ i,(Y).scalar i := by
    rw [weight_native pub lib ret fuel (E c).property H.native,one_mul,← scored c]
    refine (codec.bounded_withFields (F:=F) (fields c) pub fuel privateReturns (E c).val.2.1 (E c).val.2.2
      (ticks-traceCost opened.val.1-traceCost (E c).val.1) burst clock).symm.trans ?_
    exact CellsCube.bounded_prepared_for (X c) Y pub (codec.withFields (fields c)) (E c).val.2.1 (E c).val.2.2 length _ _ _ (prepared c)
      (CubePacket.Prepared.post (X c) (prepared c) Y (held c) (loc c)) H.wide H.privateRoom H.oneWord
      (by have := costs c; omega) H.wordCap H.choiceCap
  have host := Merged.owned_validators V R bank z u H.digits H.rows H.order H.localSites H.schemas H.relative H.fieldCodes
    H.locality H.range H.fit
  let hostValue (q : Cube.Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    ∏ c : {c : L.Cell // V.cellOwner R z c=u}, ∑ g, S.rawCell L V.siteID (V.owners R) bank q c.val g
  have counted : (∑ c : TaskReadback.Matrices F H.digits H.rows,
    ∏ i, Merged.rowScore V R bank z u H.digits H.rows H.order i (c i))=hostValue routed.1 :=
    host.trans (congrArg hostValue decoded)
  refine Eq.trans ?_ (V.ownedPublicValue_signed R routed u header profile cells cables maxRows stride entry params fixed bank z decoded).symm
  refine Eq.trans ?_ (congrArg (· * ∏ i,(Y).scalar i) counted)
  rw [after,boundedWeight_seq,← real.sum_comp,Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => native c

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveFinishReports

/-! # The joint native fiber of report choices and the common subtotal field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse FiniteDiagonal.CellTrace

variable {l : ReportLayout} {w order : ℕ}

/-- A successful signed private call on the physically delivered report has
unit integer weight. The proof uses the actual count-and-use checker on the
original private/core wire assignment. -/
theorem AssignedCell.return_weight_one (s : AssignedCell l) (h : s.Passing w order)
    (stream : ℕ → Bool) (offset : ℕ) (t : List Bool × Bool)
    (ret : s.Returns w order (s.report.withTape stream offset) t) :
    s.augmented.weight (lookup (s.pre++(s.report.withTape stream offset).bits)) = 1 := by
  let r := s.report.withTape stream offset
  obtain ⟨_,outcome⟩ := s.native w order h
  have spell := ((outcome stream offset t).mp ret).1
  have len : s.pre.length=s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
  have weights := checked_report_weight r s.initial s.pre s.bundles s.observations h.unsigned (len ▸ h.layout)
    (h.seen r.bits) h.core (by simpa only [r,ReportCell.withTape,tapeBundles_useCount] using h.uses) h.range h.fit
  dsimp only at weights
  rw [len] at weights
  exact weights.trans (ite_eq_left spell)

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.PositiveClaimCandidate

open VPVNP.BurstRAM TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports CellSparse
open scoped Classical

variable {axes box lanes selectors symbols w T n reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}
    (X : PositiveClaimCandidate id gen n w p)

/-- Source-level identification of one canonical prepared cell with its native
checker. The original private digits, delivered data and report bits are all
compared with the genuine positive prefix's bank. -/
structure CellSource (X : PositiveClaimCandidate id gen n w p)
    (c : (X.joined X.canonical (X.candidate X.canonical).1).Cell) where
  /-- Public dimensions and addresses of the original cell report. -/
  layout : ReportLayout
  /-- The directory and original core assignment before reports. -/
  assigned : AssignedCell layout
  /-- The native count-and-use choice stream. -/
  stream : ℕ → Bool
  /-- The cursor at this cell in its team’s report stream. -/
  offset : ℕ
  /-- The native auxiliary choice tape and terminal sign. -/
  residual : List Bool × Bool
  passing : assigned.Passing w n
  returned : assigned.Returns w n (assigned.report.withTape stream offset) residual
  directory : ((X.joined X.canonical (X.candidate X.canonical).1).cells c).directory=assigned.augmented
  privateBits : List.ofFn ((X.candidate X.canonical).2 c)=List.ofFn assigned.assignment
  external : ((X.joined X.canonical (X.candidate X.canonical).1).cells c).external=
    assigned.boundary++(assigned.report.withTape stream offset).bits

/-- The canonical private weight follows from the actual passing cell packets.
Neither a nonzero subtotal result nor any field value is assumed. -/
theorem canonicalCellWeight_one (sources : ∀ c, CellSource X c) : X.canonicalCellWeight = 1 := by
  apply Finset.prod_eq_one
  intro c _
  let H := sources c
  rw [H.directory,H.privateBits,H.external,← List.append_assoc]
  exact H.assigned.return_weight_one H.passing H.stream H.offset H.residual H.returned

variable {Source : Type*} (layout : Source → Fin T → ReportLayout)
    (ss : ∀ a u, List (AssignedCell (layout a u)))
    (pass : ∀ a u v, v ∈ ss a u → v.Passing w n)
    (candidate : ∀ a, ((u : Fin T) → ReportChoice w n (ss a u)) → PositiveClaimCandidate id gen n w p)
    (source : ∀ a z c, CellSource (candidate a z) c)

/-- At fixed routed, original private data, eliminate the actual report
assignments and residual choices of every team together with the shared claim.
The inverse reconstructs the one canonical family of true positive histories. -/
noncomputable def reportClaimEquiv :
    (Σ a : Source, Σ z : (u : Fin T) → ReportChoice w n (ss a u),
      {raw : Fin (T*dim*width) → Bool // let X := candidate a z
        positivePass (X.team raw) (X.joined raw) (X.candidate raw)}) ≃ Source := by
  let reports (a : Source) := fun u : Fin T => (reportChoice_unique (ss a u) (pass a u)).choose
  have ok (a : Source) (z : (u : Fin T) → ReportChoice w n (ss a u)) : (candidate a z).canonicalCellWeight ≠ 0 := by
    rw [(candidate a z).canonicalCellWeight_one (source a z)]
    decide
  refine { toFun := Sigma.fst
           invFun := fun a => ⟨a,reports a,(candidate a (reports a)).canonical,
             ((candidate a (reports a)).pass_iff (ok a _) _).mpr rfl⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨a,z,raw,h⟩
  have same : z=reports a := funext fun u => (reportChoice_unique (ss a u) (pass a u)).choose_spec.2.2 (z u)
  subst z
  apply congrArg (Sigma.mk a)
  apply congrArg (Sigma.mk (reports a))
  exact Subtype.ext (((candidate a (reports a)).pass_iff (ok a _) _).mp h).symm

end RoutingISA.Evaluator.PositiveClaimCandidate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderKeepActual

/-! # Recovering reader words from actual returns and length-only allocation bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation DiagonalTallyRAM

/-- Any real pin return initiates the four-region preservation theorem, including
when the team has no guesses. The guess is recovered from the physical run. -/
theorem of_pin_return {w : ℕ} (A : StartupArena) (l : Pins.Layout) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (boot : Memory w) (bank : Bank w) (p : Pins.Return pub mac bank boot)
    (frame : Pins.Frame l (readings pub) (readings boot)) (frameFit : readings pub 0+24 < 2^w)
    (teams : 0 < l.teams) (stride : l.stride < 2^w) (count : l.count < 2^w)
    (width : l.width ≤ l.count) (fit : Pins.LoopFits w l)
    (entries pins : ℕ) (packet : entries*w ≤ A.copied) (row : l.ibase=A.ibase) (col : l.hbase=A.hbase) :
    ReaderKept A entries pins boot p.val.2.2 p.val.2.2 := by
  obtain ⟨E,eff⟩ := Pins.preparePins_exact l pub mac boot bank frame frameFit teams stride count width fit
  obtain ⟨bits,rfl⟩ := E.surjective p
  rw [(eff bits).2.2.2.2]
  exact of_prepared A l (Pins.extendGuess bits) boot entries pins packet row col

/-- The actual length-only fragment arena is placed above the reader's full pin
arrays, and the only low indirect store uses the geometric controls. Thus every
return of the linked row emitter and stable bucketer retains the reader image. -/
theorem after_fragment_return {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (l : SignedTaskArena.Layout) (ctl u v k : ℕ) :
    let f := FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
    f.Fits w (readings m) → readings m (readings pub 0+92)=ctl →
    (∀ i : Fin 37, readings m (ctl+i.val)=l.controls i.val) → readings pub 0+112 ≤ ctl →
    ctl+37 ≤ l.fragments.quads → f.host.count=l.cube.cables →
    readings m (readings pub 0+9) ≤ l.cube.maxRows → readings m (readings pub 0+11)=l.cube.cells →
    l.endAddress w u v k < 2^w → A.next ≤ l.cube.header.header → A.next ≤ ctl →
    entries*w ≤ A.copied → pins ≤ A.count →
    ∀ {boot pinMem es t mt}, ReaderKept A entries pins boot pinMem m →
      Runs pub mac FragmentRows.emitBucket r m es t mt → ReaderKept A entries pins boot pinMem mt := by
  intro f fit ptr words low below cables raw cells hi placed ctrl packet index boot pinMem es t mt kept run
  obtain ⟨_,_,_,rr,_,_,s,middle,_,first,_,result⟩ := FragmentRows.emitBucket_run pub mac r m l ctl u v k fit ptr words
    low below cables raw cells hi
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) rr
  have all := l.reader_bounds A 0 (pub 0).val 0 ctl placed
  have control : f.control=ctl := ptr
  have quads : f.quads=l.fragments.quads := by
    change readings m (readings m (readings pub 0+92)+28)=l.fragments.quads
    rw [ptr]
    exact words ⟨28,by decide⟩
  apply afterFragments f _ first result kept packet index
  exact ⟨control ▸ ctrl,quads ▸ all.2.2.1,all.2.2.2.1,all.2.2.2.2.1,all.2.2.2.2.2.1⟩

/-- All returns of the complete sparse external compression code preserve the
original reader words, with no condition on their values. -/
theorem after_sparse_return {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {boot pinMem : Memory w} (r : Bank w) (m : Memory w)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (frame : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frameFit : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (old : ReaderKept A entries pins boot pinMem m) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts)
    {es t mt} (path : Runs pub mac SparseExterior.prepare r m es t mt) :
    ReaderKept A entries pins boot pinMem mt := by
  obtain ⟨_,_,_,canonical,_,image,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) r m l owned frame loaded
    frameFit header initial safe
  obtain ⟨_,_,rfl⟩ := path.unique_of_deterministic (by decide) canonical
  exact afterSparse l owned image old packet index room

/-- The genuine signed subtotal suffix uses a reached, count-dependent record
interval, while the reader's original fields lie below the entire reservation
for all legal counts. This uses only the public geometry floor and the occupied
count bound to discharge the two lower-address requirements. -/
theorem after_finish {w : ℕ} (A : StartupArena) (entries pins : ℕ) (l : SignedTaskArena.Layout)
    (raw dim teams team width : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (boot pinMem m mu : Memory w) (earlier : List (TeamRAM.Event w))
    (os : List DiagonalTallyMaterialize.Operand) (xs : List (List Bool))
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (selected : ∀ x < l.after.start, x ≠ (pub 0).val+35 → mu x=m x)
    (input : AlignedAllocationInput (l.after.arenaFor os.length raw dim teams team width) pub mu os xs l.after.descriptors)
    {es t mt} (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (placement : A.next ≤ l.cube.header.header) (capacity : os.length ≤ l.after.bound.operands)
    (before : ReaderKept A entries pins boot pinMem m) : ReaderKept A entries pins boot pinMem mt := by
  have bounds := l.reader_bounds A team (pub 0).val 0 0 placement
  have reserve : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
  have fit := l.after.arena_lower capacity raw dim teams team width
  exact signedFinish_readerKept A entries pins pub mac _ s u boot pinMem m mu earlier os xs _ l.after.start
    prepared selected input run frame packet index ⟨by omega,by omega⟩ before

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI

end
