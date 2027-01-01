module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0434B
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0412
public import OAI.Computability.BorderVNP.PlaneProof.S0361
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0420
public import OAI.Computability.BorderVNP.PlaneProof.S0435
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0433B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedArenaSetup

/-! # Constructing the owned traversal input from actual native arena words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter CubeHeaderInstall

/-- All physically read metadata at a particular team, after scheduling and
delivery. The mutable row scratch has no prescribed contents. -/
structure Layout.ScannerWords (a : Layout) (frame team axis : ℕ)
    (owner : Fin a.header.d → ℕ) (pub : Arg → ℕ) (m : ℕ → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) : Prop where
  frameBase : pub 0 = frame
  setup : (LocalRow.rowLayout a.header a.b a.h a.powerBase).Loaded a.n pub m
  actual : m a.header.header = a.header.header+13
  claimed : m (a.header.header+1) = a.header.header+13+a.header.entries
  table : CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows
  teamID : m frame = team
  labelCount : m (frame+56) = a.alphabet
  ownersBase : m (frame+77) = a.ownerBase
  triples : m (frame+78) = a.vertexBase
  views : m (frame+85) = a.pairBase
  spacing : m (frame+86) = a.pairStride
  singleBase : m (frame+88) = a.singleBank
  chosen : m (a.header.header+5) = axis
  selectorCount : m (a.header.header+6) = a.rowSelectorBits
  owners : ∀ g : Fin a.header.d, m (a.ownerBase+g.val) = owner g

/-- The two oriented receiving intervals needed by a fixed team. Their bits
are the received selector and crossing parts of the honest physical row. -/
def Layout.HasViews (a : Layout) {w : ℕ} (frame team : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (owner : Fin a.header.d → ℕ) (m : Memory w) : Prop :=
  let l := a.scanner frame team A.axis.val a.rowSelectorBits
  ∀ p : Symbols a.header.d, ∀ high : Bool, owner (oriented p high).1 = team →
    let q := key (oriented p high)
    let sel := commonSelectors A.select A.axis p
    let banks := Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))
    Resident banks m (l.view q) sel ∧
      Resident banks m (l.view q+sel.length) (commonCrossings a.b A.axis p A.select A.supply (fun q => A.value q.1.val q.2))

/-- Genuine machine word readbacks and delivered views furnish the whole native
owned traversal input at once. Its resource, scratch, directory-capacity, local
row and protected-address requirements follow from the one concrete arena. -/
theorem Layout.physicalSetup_of_words (a : Layout) {w : ℕ} (frame team : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (owner : Fin a.header.d → ℕ)
    (pub : Arg → Word w) (m : Memory w)
    (packet : A.packetBase = a.header.packetBase) (single : A.singleBase = a.singleBank)
    (axis : A.axis = Physical.chosen a.b a.s A.select)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    (payload : 0 < a.header.blocks*(a.h*a.b)) (positive : 0 < bankWidth a.n a.b a.h a.K a.s)
    (primary : frame+112 ≤ a.header.header) (stopFit : a.stop < 2^w)
    (fixedFit : LocalRow.templateLimit a.n a.b a.h a.K a.s < 2^w)
    (capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w)
    (words : a.ScannerWords frame team A.axis.val owner (readings pub) (readings m) (subtotals itemRow (crossCount a.b a.s A.select) A.axis))
    (streams : a.HasViews frame team A owner m) :
    let l := a.scanner frame team A.axis.val a.rowSelectorBits
    PhysicalSetup (l := l) A owner a.powerBase a.vertexBase a.publicBase
      (a.header.header+13) (a.header.header+13+a.header.entries)
      (subtotals itemRow (crossCount a.b a.s A.select) A.axis) pub m := by
  intro l
  let row := TeamRowSources.rowLayout A l a.powerBase
  have eqLayout : row = LocalRow.rowLayout a.header a.b a.h a.powerBase :=
    a.rowLayout_eq frame team A.axis.val a.rowSelectorBits A packet
  have hblocks : 0 < a.header.blocks := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at payload
  have sp := LocalRow.space_of_arena a w frame axes alphabet hblocks (by omega) stopFit fixedFit positive
  have hdr : LocalRow.head row a.n a.b a.h a.K a.s = a.packetEnd := by
    rw [eqLayout,LocalRow.head_eq]
    rfl
  have sc := sp.1
  have finiteCube : max (Fintype.card (Selector a.n a.K a.h)) (2^(a.n+1)) < 2^w := by
    have edges : Fintype.card (Edge (a.n+1)) < 2^w := sc.edges
    simp [Edge,Vertex] at edges
    have lv : 2^(a.n+1) ≤ 2^(a.n+1)*(a.n+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact max_lt sc.count (lv.trans_lt edges)
  have seed : Seed A l a.powerBase pub m :=
    ⟨words.frameBase,rfl,rfl,a.rowSelectorBits_eq,(by change row.Loaded a.n _ _; rw [eqLayout]; exact words.setup),words.labelCount,single ▸ words.singleBase⟩
  have ff : l.Fields (readings m) := by
    have fr := words.frameBase
    have sd := words.setup.d
    have sh := words.setup.header
    change readings m (readings pub 0+59) = a.header.d at sd
    change readings m (readings pub 0+63) = a.header.header at sh
    rw [fr] at sd sh
    exact ⟨words.teamID,sd,sh,words.ownersBase,words.views,words.spacing,words.chosen,words.selectorCount⟩
  have auth : passesLengths a.b a.s A.select (A.axis,subtotals itemRow (crossCount a.b a.s A.select) A.axis) := by
    apply (passesLengths_iff ..).mpr
    rw [axis]
  refine ⟨seed,a.scanner_allocation frame team A.axis.val a.rowSelectorBits w A packet single primary axes
    alphabet payload positive stopFit finiteCube,a.scanner_fits w frame team A.axis.val primary stopFit sc.frameFit.square,
    ff,words.triples,words.owners,a.scanner_capacity frame team A.axis.val a.rowSelectorBits (wordOwner owner),
    a.checkImage frame team A.axis.val a.rowSelectorBits A m _ axes words.actual words.claimed words.table,
    auth,?_,sp.2.1.le,sp.2.2,capFit,?_,?_,fun p high own => (streams p high own).1,
    fun p high own => (streams p high own).2⟩
  · change LocalRow.Space row w a.n a.b a.h a.K a.s (readings pub 0) _ _
    rw [words.frameBase,eqLayout]
    exact sc
  · change LocalRow.head row a.n a.b a.h a.K a.s+8+a.h ≤ A.singleBase
    rw [hdr,single]
    rfl
  · intro x hx
    change LocalRow.Protected a.n a.h (a.header.header+13) (LocalRow.head row a.n a.b a.h a.K a.s) x
    rw [hdr]
    exact a.scanner_checker_protected frame team A.axis.val a.rowSelectorBits primary axes alphabet hx

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksAllocation

/-! # Joint physical allocation for the finite-field cube lookup

The immutable cube deck follows the routed input arena. Report controls follow
that deck, then the signed task windows and the three cube lookup arrays.
All reservations use the original public length capacities. Only the owned
vertex prefix is written and read by the team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open RoutingISA BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks DiagonalTallyAllocation DiagonalTallyPacketEmit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0390 (packet_end_le)

variable {F : Type*} [Fintype F] (a : CubeArena.Layout)
variable (table : TableEntry a.n a.b a.h a.K a.s → F) (B : Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)

local notation "stop" => CubeConstants.arenaEnd a.stop (CubeDeck.entry table)
local notation "width" => argumentWidth a.n a.b a.h a.K a.s
local notation "bank" => bankWidth a.n a.b a.h a.K a.s

/-- Use the true cube shape and the maximal public vertex count in the report allocation. -/
noncomputable def sizes : Bounds := {B with vertices := a.vertexCap, cubeWidth := width}

/-- The report controls and supplemental row source banks begin after the fixed field deck. -/
noncomputable def before : BeforeTasks := ⟨stop,sizes a B⟩

/-- All writable cell call, task, scratch and burst words follow the public inputs. -/
noncomputable def tasks : TypedTaskBuilder.Layout := l.windows (before a table B).limit sw bw

/-- Lookup rows, bit references and selected scalar words follow all signed task windows. -/
noncomputable def after : AfterTasks := ⟨l.windowsEnd (before a table B).limit sw bw,sizes a B⟩

/-- Frame supplied to the scalar cube lookup. The dynamic count is exactly the
published number of owned triples. -/
noncomputable def frame (count : ℕ) : Frame :=
  ⟨count,a.vertexBase,a.stop+2,(after a table B l sw bw).lookupRefs,(after a table B l sw bw).lookupRows,
    a.stop,a.stop+1,width,Fintype.card (Vertex (a.n+1))⟩

/-- Native counts of the real ordered roles fit the preallocated triple column. -/
theorem team_count (axis : Fin (a.n+1)) (owner : Fin a.header.d → ℕ) (t : ℕ) :
    (CubeVisits.teamList axis a.header.blocks owner t).length ≤ a.vertexCap := by
  let scan := a.scanner 0 t axis.val 0
  let total := scan.d*scan.d
  have c := CubeTriple.prefix_length (l:=scan) axis a.header.blocks owner total le_rfl
  have full : CubeTriple.visited axis a.header.blocks owner t total = CubeVisits.teamList axis a.header.blocks owner t := by
    simp only [CubeTriple.visited,CubeVisits.teamList,total,scan,CubeArena.Layout.scanner,
      List.take_of_length_le (show (List.finRange (a.header.d*a.header.d)).length ≤ a.header.d*a.header.d by simp)]
  have published := (congrArg List.length full).symm.trans c
  have cap := a.scanner_capacity 0 t axis.val 0 (TeamRows.wordOwner owner)
  change a.vertexBase+3*TeamRows.vertexPrefix scan (TeamRows.wordOwner owner) a.n a.header.blocks total ≤ a.vertexBase+3*a.vertexCap at cap
  exact published.le.trans (show TeamRows.vertexPrefix scan (TeamRows.wordOwner owner) a.n a.header.blocks total ≤ a.vertexCap by omega)

private theorem order : a.header.header ≤ a.header.packetBase ∧ a.header.packetBase ≤ a.packetEnd ∧
    a.packetEnd ≤ a.singleBank ∧ a.singleBank ≤ a.vertexBase ∧ a.publicBase ≤ a.stop ∧
    a.stop ≤ stop ∧ stop ≤ (before a table B).limit ∧ (before a table B).limit ≤ (after a table B l sw bw).start := by
  have sep := a.separated
  have pair : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
  refine ⟨?_,Nat.le_add_right ..,?_,sep.2.1,sep.2.2.2.1.trans (pair.trans sep.2.2.2.2.2),?_,?_,?_⟩
  · unfold CubeHeaderInstall.Inputs.packetBase; omega
  · unfold CubeArena.Layout.singleBank; omega
  · unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  · rw [BeforeTasks.footprint]; dsimp only [before]; omega
  · dsimp only [after,TypedTaskBuilder.Layout.windowsEnd]; omega

/-- The deck, triple directory and every true packet-bank interval all precede
the cell call table and scratch arena, for this one fixed allocation. -/
theorem sources (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase = a.header.packetBase) {count : ℕ} (cap : count ≤ a.vertexCap) :
    let C := tasks a table B l sw bw
    C.SourceRange a.stop (stop-a.stop) ∧ C.SourceRange a.vertexBase (3*count) ∧
      ∀ p, C.SourceRange (A.packetAddr p) bank := by
  intro C
  obtain ⟨_,_,packetHi,singleHi,publicHi,deckStart,limit,_⟩ := order a table B l sw bw
  have vertexHi : a.vertexBase+3*count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have vertexLo : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have keep (base len : ℕ) (h : base+len ≤ (before a table B).limit) : C.SourceRange base len :=
    ⟨h.trans (by dsimp [C,tasks,TypedTaskBuilder.Layout.windows]; omega),.inl h⟩
  refine ⟨keep _ _ (by omega),keep _ _ (by omega),fun p => keep _ _ ?_⟩
  have row := packet_end_le A p
  rw [placed] at row
  change A.packetAddr p+bank ≤ a.packetEnd at row
  omega

/-- Every bound used by the native field lookup holds on the allocated addresses.
Only the top word needs to fit in the actual machine width. -/
theorem rooms (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase = a.header.packetBase) {w count origin : ℕ} (cap : count ≤ a.vertexCap)
    (frameRoom : origin+112 ≤ a.header.header) (space : (after a table B l sw bw).packed ≤ 2^w) :
    let f := frame a table B l sw bw count
    let dst := (after a table B l sw bw).ids
    origin+112 ≤ a.stop ∧ stop ≤ f.descriptors ∧ f.triples+3*f.count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bank ≤ f.descriptors) ∧
      f.descriptors+2*f.count ≤ f.refs ∧ f.refs+f.count*width ≤ dst ∧ dst+f.count < 2^w := by
  intro f dst
  obtain ⟨head,packetLo,packetHi,singleHi,publicHi,deckStart,limit,afterStart⟩ := order a table B l sw bw
  have vertexHi : a.vertexBase+3*count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have vertexLo : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have start : stop ≤ f.descriptors := limit.trans afterStart
  have ref : f.refs = f.descriptors+2*a.vertexCap := rfl
  have pos : dst = f.refs+a.vertexCap*width := rfl
  have words : dst+a.vertexCap+1 ≤ 2^w := space
  change origin+112 ≤ a.stop ∧ stop ≤ f.descriptors ∧ a.vertexBase+3*count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bank ≤ f.descriptors) ∧
      f.descriptors+2*count ≤ f.refs ∧ f.refs+count*width ≤ dst ∧ dst+count < 2^w
  refine ⟨by omega,start,by omega,fun p => ?_,by omega,?_,by omega⟩
  · have row := packet_end_le A p
    rw [placed] at row
    change A.packetAddr p+bank ≤ a.packetEnd at row
    omega
  · rw [pos]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus

/-! # Reading the emitted packet source fields from genuine retained site programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork ParseBatchSort CellSparse LiveWords

variable {a C cap k w d t q : ℕ} {R B U V E σ A : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (siteID : A ↪ Fin a) (state : A → Site) (binding : A → List Record)
variable (historic : S.Image (F.history.eval x) (siteID.trans Fin.valEmbedding) state)
variable (final : L.Section (F.binding.eval x) (siteID.trans Fin.valEmbedding) binding)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)
local notation3 "A₀" => (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
local notation3 "up₀" => source (cap := cap) S L A₀ hd ht room croom hs hl
local notation3 "site₀" => anchor S L (F.history.eval x) (F.binding.eval x)
local notation3 "cells₀" => cellOf S L (F.history.eval x) (F.binding.eval x) cells

/-- Public operand numerals from the genuine source-field producer. -/
noncomputable def Feeds.arguments (e : E) : ℕ := value (fun j => F.field.eval x (e,j))

include historic final in
/-- All raw numerical pins required by the native ordered geometry come from
the four actual feed frames, with the two historical owner-range guarantees
derived from the installed per-site programs. -/
theorem Feeds.bus (tc : ∀ i, value (fun j => F.table.eval x (i,.inl j))=(cells i).val)
    (ts : ∀ i b, value (fun j => F.table.eval x (i,.inr (b,j)))=(if b then box else off) i) :
    (∀ i, value (fun j => (anchors S L A₀ hd ht room).eval (F.frame.eval x) (i,j)) = (site₀ i).val) ∧
    (∀ i, value (fun j => (up₀).eval (F.frame.eval x) (.inl (.inl (i,j)))) = (cells₀ i).val) ∧
    (fun (e : E) => value (fun j => (up₀).eval (F.frame.eval x) (.inl (.inr (.inl (e,j)))))) = F.arguments x ∧
    (fun (i : Fin (roster a S L).length) (g : Field cap) => value (fun j => (up₀).eval (F.frame.eval x) (.inr (i,g,j)))) =
      fun i => scalarArgs S L (F.history.eval x) (F.binding.eval x) off box ((roster a S L).get i) := by
  have old (r : R) (hr : r∈S.rows) (active : F.frame.eval x ((A₀).history (.inl (r,.inl ()))) = true) :
      owner (F.frame.eval x ∘ (A₀).history) r < a := by
    rw [F.history_read]
    have yes := (congrFun (F.history_read x) (.inl (r,.inl ()))).symm.trans active
    obtain ⟨v,hit⟩ := historic.owners r hr yes
    rw [hit]
    exact (siteID v).isLt
  have last (r : U) (hr : r∈L.rows) (active : F.frame.eval x ((A₀).binding (.inl (r,.inl ()))) = true) :
      owner (F.frame.eval x ∘ (A₀).binding) r < a := by
    rw [F.binding_read]
    have yes := (congrFun (F.binding_read x) (.inl (r,.inl ()))).symm.trans active
    obtain ⟨v,hit⟩ := final.owners r hr yes
    rw [hit]
    exact (siteID v).isLt
  refine ⟨fun i => ?_,fun i => ?_,?_,?_⟩
  · simpa only [F.history_read,F.binding_read] using
      anchors_value S L A₀ hd ht room (F.frame.eval x) old last i
  · have cellsRead s : value (fun j => F.frame.eval x ((A₀).table s (.inl j))) = (cells s).val := by
      simpa only [F.table_read] using tc s
    simpa only [F.history_read,F.binding_read] using source_cell (cap := cap) S L A₀ hd ht room croom hs hl
      (F.frame.eval x) cells old last cellsRead i
  · funext e
    simp only [source_field,F.field_read,Feeds.arguments]
  · funext i g
    have starts s b : value (fun j => F.frame.eval x ((A₀).table s (.inr (b,j)))) = (if b then box else off) s := by
      simpa only [F.table_read] using ts s b
    simpa only [F.history_read,F.binding_read] using source_scalar S L A₀ hd ht room croom hs hl (F.frame.eval x)
      off box old last (F.zero_read x) starts i g

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTerminalHistory

/-! # Sewing the final site tapes on the shared routed and saved history inputs

The current public endpoint fields and the saved selected-program output
occupy separate input banks. The old width columns and chronological rows
come directly from that saved output. No history replay is used by this stage.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option quotPrecheck false

variable {Z Geo : Type} [Fintype Z] [Fintype Geo] {s n w : ℕ} (S : Format)
    (code : Fin s ↪ Fin (2^w)) (raw : Frame Z (Fragment.Pin n w))

private abbrev Joined (Z Geo : Type) (s w : ℕ) (S : Format) := Z ⊕ S.Output Geo s w w

private noncomputable def rawFrame : Frame (Joined Z Geo s w S) (Fragment.Pin n w) :=
  raw.subst (Frame.initial Sum.inl)

private def oldAmount (z : Amounts s w) : Joined Z Geo s w S := .inr (.inl (.inr z))

private noncomputable def earlier : Frame (Joined Z Geo s w S) (Pins S.Rows S.Payload w) :=
  Frame.initial fun z => .inr (.inr z)

/-- Append the sewn record bytes at the native terminal on its shared current and saved banks. -/
noncomputable def terminalHistory : Frame (Z ⊕ S.Output Geo s w w) (Pins (S.Rows ⊕ Row n) (S.Payload ⊕ Payload n w) w) :=
  complete code (rawFrame S raw) (oldAmount S) (earlier S)

private theorem raw_eval (z : Z → Bool) (y : S.Output Geo s w w → Bool) :
    (rawFrame S raw).eval (Sum.elim z y) = raw.eval z := by
  funext i
  rw [rawFrame,Frame.subst_eval]
  congr 1
  funext j
  simp

/-- The saved width bits and earlier rows introduce no gates. The real raw operand
emitter, sorting, two owner lookups and local record arithmetic are charged once. -/
theorem terminalHistory_size :
    (terminalHistory (Geo:=Geo) S code raw).size ≤ raw.size + 3000*(n+1)*(w+Nat.clog 2 n+1)^3 +
      2*lookupCost s n w w + (2*n*(1+w)+9*n*w)*(16*w+22) := by
  simp only [terminalHistory,complete_size,earlier,Frame.initial_size,zero_add]
  simpa only [rawFrame,Frame.subst_size,Frame.initial_size,zero_add] using
    tape_size code (rawFrame (Geo:=Geo) S raw) (oldAmount S)

variable {V : Type} (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
local notation "key" => (site.trans code).trans Fin.valEmbedding

/-- The shared terminal input computes the full post-sewing tape on the very same
native history used for the old geometry, work widths and extent words. -/
theorem terminalHistory_image (z : Z → Bool) (y : S.Output Geo s w w → Bool)
    (before : S.schema.Image (fun b => y (.inr b)) key prior)
    (owned : ∀ p ∈ Fragment.list (raw.eval z), ∃ v : V, p.site=(code (site v)).val)
    (cover : ∀ v, SewnField.Covers (Fragment.siteRuns (code (site v)).val (Fragment.list (raw.eval z))) (source v))
    (unique : ∀ v, Fragment.UniqueCover (prior v).incoming (Fragment.siteRuns (code (site v)).val (Fragment.list (raw.eval z))))
    (amounts : ∀ v b, value (fun j => y (.inl (.inr (site v,b,j)))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size+size v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (schema n w)).Image ((terminalHistory S code raw).eval (Sum.elim z y)) key
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have e := raw_eval S raw z y
  have old : (earlier S).eval (Sum.elim z y) = (fun b => y (.inr b)) := by funext b; simp [earlier]
  exact complete_image code (rawFrame S raw) (oldAmount S) (Sum.elim z y) site prior size source
    (by rw [e]; exact owned) (by rw [e]; exact cover) (by rw [e]; exact unique)
    amounts fit one S.schema (earlier S) (old.symm ▸ before)

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end
