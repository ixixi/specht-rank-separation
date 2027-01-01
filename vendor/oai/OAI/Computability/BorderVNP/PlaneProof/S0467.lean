module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0459
public import OAI.Computability.BorderVNP.PlaneProof.S0452B
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0353
public import OAI.Computability.BorderVNP.PlaneProof.S0423

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSeedExecute

/-! # The augmented initializer of the actual accepted grouped-grid execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ]

local notation "axes" => Fintype.card (Cube D)
local notation "w" => 60*logWidth r n
local notation "B" => boundary S (d+1)
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "geometric" => (plan.execute G order position σ).choose

omit [NeZero D] in
/-- Every scalar printed in the literal seed rows fits the same initial mass
used by the actual execution, including copies when a work range is empty. -/
theorem seedScalar_le_mass :
    FrozenTape.Seed.scalarCap n r axes d copies ≤ mass := by
  have body : 0 < BottomGridBank.bodyBudget cap := by unfold BottomGridBank.bodyBudget; positivity
  have desc : 0 < dB := by unfold seedDescriptionWidth; omega
  let H := seedChannelWidth n r axes d
  let degree := Fintype.card (Direction axes)
  have one : 1 ≤ 2*cap+dB+(2*degree+1)*H := by omega
  have b := Nat.mul_le_mul_left copies one
  rw [Nat.mul_one] at b
  have twos := Nat.mul_le_mul_left copies (show 2*cap ≤ 2*cap+dB+(2*degree+1)*H by omega)
  unfold FrozenTape.Seed.scalarCap initialMass baseMass
  change max 2 (max copies (max cap (2*copies*cap))) ≤
    seedPublicBase degree+12+810487*cap+copies*(2*cap+dB+(2*degree+1)*H)
  rw [show 2*copies*cap = copies*(2*cap) by ring]
  omega

/-- One public augmented leaf, selected from the same geometry witness used
by the accepted history machine and shared by all private factor tables. -/
noncomputable def frozenStart : Frame σ (ProgramSchemas.outerPins S (d+1) w fmt 0) :=
  Boundary.seedTapeFrame S plan G order position geometric

/-- Its gate charge includes the initial true work, extent and row records. -/
theorem frozenStart_cost (edgeFit : (B 0).edges ≤ 2^w) (hL : 1 ≤ logWidth r n) :
    (plan.frozenStart G order position σ).size+1 ≤ rowWork (5+64000*66^3) (CoverScale.sites (Cube D) (d+1))
      (logWidth r n) 3 (bottom (D:=D) (d+1)) :=
  Boundary.seedTapeFrame_rowWork S plan G order position geometric
    (plan.execute G order position σ).choose_spec.1 edgeFit hL

/-- Simultaneous readback for every private verifier on this single public
leaf. The seed budget already pays for every scalar and every work bit. -/
theorem frozenStart_reads (room : mass < 2^w) {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state) (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (x : σ → Bool) :
    let a := Boundary.seedState S G d order position copies table ((geometric).eval x)
    let programs := Boundary.seedBirthPrograms S order position W tag sites edges ports table ((geometric).eval x)
    let words := (plan.frozenStart G order position σ).eval x
    Boundary.Good (boundaryBudget S mass) 0 a ∧ Boundary.WidthReads a programs (words ∘ Sum.inl) ∧
      (fmt).schema.Image (words ∘ Sum.inr) (a.rows.site.trans Fin.valEmbedding) (fun v => (programs v).program) := by
  intro a programs words
  obtain ⟨good,_⟩ := (plan.execute G order position σ).choose_spec.2.2 W tag sites edges ports table x
  refine ⟨good,?_⟩
  exact Boundary.seedTapeFrame_reads S plan G order position geometric W tag sites edges ports table x
    (boundaryBudget S mass) good (Boundary.seedBirth_room_of_mass room) ((seedScalar_le_mass (D:=D)).trans_lt room)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalDirectStagedCost

/-! # Gate cost of the bare frozen route used by the original-bundle sorter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Diagonal.ExternalSew FieldExport
open Packing.Inherited.FrozenTape VPVNP.VerifierNetwork

private theorem select_id {X Y : Type} [Fintype X] [Fintype Y] (f : Frame X Y) : f.select id = f := by
  rcases f with ⟨⟨frag,wire⟩⟩
  unfold Frame.select
  congr 2
  funext i
  simp [Function.comp_apply]

variable {I X Move : Type} [Fintype I] [Fintype X] [Fintype Move]
    {q d V E C b w n reserve : ℕ} (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (fmt : Format) (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)

local notation "RoutePins" => RouteRows.Pins Move q (d+1) V E w
local notation3 (prettyPrint := false) "route" => Retained.Terminal.route (X:=X) (Geo:=RoutePins) (reserve:=reserve) (a:=V) (w:=w) (d:=w) fmt
local notation3 (prettyPrint := false) "extent" => Retained.Terminal.width (X:=X) (Geo:=RoutePins) (reserve:=reserve) (a:=V) (w:=w) (d:=w) fmt true
local notation3 (prettyPrint := false) "fields" => FieldExport.fields (TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width) p name

omit [Fintype I] in
/-- Use the raw route and extent outputs directly. Selection by identity
has no effect on wire references, including the two enumerations of the
finite route-pin rectangle. -/
theorem direct_staged_cost {R L : ℕ} (rows : 1+count V (E+p.slots) ((p.R+1)*p.sites) C ≤ R)
    (key : keyWidth q (d+1) ≤ L) (bits : b ≤ L) (word : w ≤ L) (depth : Nat.clog 2 R ≤ L) :
    (stagedSource fields (withSewnFields (boundFrame enum number cf route extent))).size ≤ 433004*R*(L+1)^3 := by
  have total := frozen_staged_cost (Move:=Move) (X:=X) (Geo:=RoutePins) (reserve:=reserve) enum number cf fmt id
    p vf host width name rows key bits word depth
  rw [Retained.Terminal.saved_size,Nat.add_zero] at total
  unfold frozenPrimary at total
  rw [select_id] at total
  exact total

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryProfileReturn

/-! # Cell packets and all control words on a complete native profile return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator

/-- The actual output memory of any returning pin-and-geometry path contains
the declared packet words. The proof also covers words on which acceptance is
discovered only by observing a return. -/
theorem ProfilePaths.words_of_return {w k o time dest : ℕ} {body : Code} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin k → Bool) → Memory w → Prop}
    (paths : ProfilePaths body k pub mac bank mem ok time dest words resident)
    (run : Returns body pub mac bank mem) :
    ∀ i, readings run.val.2.2 (dest+i.val) = words i := by
  obtain ⟨p,h⟩ := paths.outputs (paths.passes.mp ⟨run⟩)
  obtain ⟨g,rfl⟩ := p.surjective run
  exact (h g).2.2.2

end PackedHistoryCircuit

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs VPVNP RoutingISA.Evaluator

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
/-- Full positive preparations, including any fresh pin choices, expose the
cell assignments, routing arrays, declared control operands, every public
packet word and every opaque descriptor reference at their actual RAM
addresses. This applies before subsequent private cells are evaluated. -/
theorem prepared_packet (fs : Orig → List Factor)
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
    (width : w≤W) (constants : ∀ bit, src.eval y₀ (.inr bit) = bit)
    {body : Code} {guess time : ℕ} {ok : Prop} {resident : (Fin guess → Bool) → Memory W → Prop}
    (paths : ProfilePaths body guess pub mac bank mem ok time dest
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) resident)
    (run : Returns body pub mac bank mem) :
    let out := readings run.val.2.2
    Image F original livePorts z₀ dest out ∧
    (∀ i : Fin (C+(J+C)), out (dest+s.edges*3+RoutingOutputs.count s.edges C J P+i.val) =
      value (fun j => (privateViews F original).eval z₀ (i,j))) ∧
    (∀ i, out (controlsBase dest s.edges C J P+i.val) = (controls i).val) ∧
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      out ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  intro out
  have wordImage := paths.words_of_return run
  obtain ⟨routing,owners,ctl,bytes⟩ := Retained.packet_image_of_words F hk width original livePorts controls emit₀ src keep
    y₀ constants dest run.val.2.2 wordImage
  refine ⟨routing,owners,ctl,?_⟩
  exact published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state fs hist physical
    resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
    bounds sourceRoom descRoom header bytes

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSignedProducerCost

/-! # Gate counts of the genuine signed terminal packet producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit VPVNP.VerifierNetwork PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t entries : ℕ} {Z H R₀ B : Type}
  [Fintype Z] [Fintype H] [Fintype R₀] [Fintype B]
  (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
  (boxes : Fin s.sites → List (Source.Box (Fin entries))) (entry : Fin entries → Fin s.sites)
  (old : Frame (Z ⊕ H) (Pins R₀ B t)) (valid : Z) (S : Schema R₀ B)
  (arena stride gap desc g digits : ℕ)

/-- Uniform size estimate for the cell addresses, scalar report words and
pointers in a terminal report frame. Both physical scalar field orders use
the same bound. -/
def ReportFieldBound (shape : Shape) (n C entries d k w g digits size : ℕ) : Prop :=
  ∀ R W, 1+CellAddressCircuit.count shape.sites shape.edges n C ≤ R → C+entries+1 ≤ R →
    d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W →
      size ≤ 8000*R*(W+1)^3+(C+C*g*digits)*w*(100*(w+1))+2

variable (fieldSource : Frame (Z ⊕ H) (FinalReports.Spare.Field C g digits (Fin entries) × Fin w))

local notation3 (prettyPrint := false) "feedAny" => feeds (s:=s) F occupied portUsed boxes old fieldSource valid
local notation3 (prettyPrint := false) "feed₀" => feeds (s:=s) F occupied portUsed boxes old
  (SignedFields.liveFrame F boxes entry arena stride gap desc g digits) valid
local notation3 "R₀₀" => 1+CellAddressCircuit.count s.sites s.edges n C+entries+n
local notation3 "report₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin entries)
local notation3 (prettyPrint := false) "volume₀" => sourceVolume S (FinalTies.tieSchema s.edges n w) boxes report₀

/-- Aggregate gate count for a physical terminal tape with either scalar field order. -/
theorem reportFeeds_size (bound : ReportFieldBound s n C entries d k w g digits fieldSource.size) (W : ℕ) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R₀₀≤W) :
    (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size ≤
      old.size+(10000000*R₀₀+100*volume₀)*(W+1)^3 := by
  let R := R₀₀
  have base : 1+CellAddressCircuit.count s.sites s.edges n C ≤ R := by dsimp only [R]; omega
  have orig : C+entries+1 ≤ R := by dsimp only [R,CellAddressCircuit.count]; omega
  have second : 1+CellAddressCircuit.count s.sites s.edges n C+CellAddressCircuit.count s.sites s.edges n s.sites ≤ 8*R := by
    dsimp only [R,CellAddressCircuit.count]; omega
  have log : Nat.clog 2 (8*R) ≤ W+3 := by
    apply Nat.clog_le_of_le_pow
    have h := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) widths.2.2.2)
    simpa only [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm 8] using Nat.mul_le_mul_left 8 h
  have b := FinalTies.terminalTape_cubic (shape:=s) F occupied portUsed second
    (W:=W+3) ⟨by omega,by omega,by omega,log⟩
  have cube : (W+3+1)^3 ≤ 64*(W+1)^3 := (Nat.pow_le_pow_left (by omega : W+3+1≤4*(W+1)) 3).trans_eq (by ring)
  have b' : (FinalTies.terminalTape (s:=s) F occupied portUsed).size ≤ 9472000*R*(W+1)^3 :=
    b.trans ((Nat.mul_le_mul_left (18500*(8*R)) cube).trans_eq (by ring))
  have tb := TerminalTable.bank_cubic F boxes R W base widths
  have fs := bound R W base orig widths
  have words : C+C*g*digits ≤ volume₀ := by rw [FinalReports.Spare.sourceVolume_eq]; omega
  have per : w*(100*(w+1))≤100*(W+1)^3 := by
    calc
      _ ≤ (W+1)*(100*(W+1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have fields : (C+C*g*digits)*w*(100*(w+1))≤100*volume₀*(W+1)^3 := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm 100] using Nat.mul_le_mul words per
  have rowPositive : 0 < R := by dsimp only [R]; omega
  have pos : 1 ≤ R*(W+1)^3 := Nat.mul_pos rowPositive (pow_pos (Nat.succ_pos W) 3)
  simp only [feeds,lift_size,Frame.select_size]
  change _ ≤ old.size+(10000000*R+100*volume₀)*(W+1)^3
  simp only [Nat.add_mul,Nat.mul_assoc] at b' tb fs fields ⊢
  omega

/-- Signed subtotal frame on the actual live inputs satisfies the packet field bound. -/
theorem signedReportFieldBound : ReportFieldBound s n C entries d k w g digits
    (SignedFields.liveFrame (H:=H) F boxes entry arena stride gap desc g digits).size := by
  intro R L base orig sizes
  simpa only [SignedFields.liveFrame_size] using
    SignedFields.frame_cubic F boxes entry arena stride gap desc g digits R L base orig sizes

/-- Cost of the actual site-key binding table, absolute-address and stable
box prefix scans, original pointers, and real signed subtotal fields. The
shared chronological frame enters exactly once. -/
theorem signedFeeds_size (W : ℕ) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R₀₀≤W) :
    (feed₀).history.size+(feed₀).binding.size+(feed₀).table.size+(feed₀).field.size ≤
      old.size+(10000000*R₀₀+100*volume₀)*(W+1)^3 := by
  exact reportFeeds_size (s:=s) F occupied portUsed boxes old valid S g digits _
    (signedReportFieldBound F boxes entry arena stride gap desc g digits) W widths

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end
