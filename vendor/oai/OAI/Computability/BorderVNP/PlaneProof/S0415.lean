module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0408
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0408B
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0406
public import Mathlib.Data.Nat.Choose.Bounds

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFinalReportSpare

/-! # Real count fields and the skipped owner in the native history template

The physical address frame ranges over the real cells. The history sorter
also has one last, skipped owner for unused rows. That owner's private-size
word uses one shared false pin and its empty report list contributes one
encoded length word. Other public fields include the original slot offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports.Spare

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
  VPVNP.VerifierNetwork CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
  Inherited Inherited.FrozenTape CellSparse.Packet DiagonalTallyCellReports
open Diagonal.ExternalSew.FieldExport (constants constants_eval constants_size)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0050 (zero_value)
open scoped Classical

/-- Shared report pins, the spare's literal zero, and the independent public
fields used elsewhere by the chronological packet emitter. -/
abbrev Field (C g digits : ℕ) (E : Type) := Option (Pin C g digits) ⊕ E

variable {a s m n C g digits w : ℕ} {E I Orig : Type}

/-- Source of the true private-wire word for each owner of the history table. -/
def priv : Fin (C+1) → Field C g digits E :=
  Fin.lastCases (.inl none) (fun c => .inl (some (.inl c)))

/-- Real rows have the complete gadget-major field list. The skipped owner
has an empty report list, including when there are no real cells. -/
def reports : Fin (C+1) → List (List (Field C g digits E)) :=
  Fin.lastCases [] (fun c => (countPins c).map (List.map (fun p => .inl (some p))))

/-- Install the spare-aware public report metadata on the full history roster. -/
def install (T : Template E I Orig s (C+1)) (g digits : ℕ) : Template (Field C g digits E) I Orig s (C+1) where
  boxes := T.boxes
  format := T.format
  privateWires := priv
  reports := reports

/-- Select a report wire, the shared literal-zero wire, or an independent
public operand at its original bit position. -/
def fieldPin {σ : Type*} (live : (Pin C g digits ⊕ E) × Fin w → σ) (zero : σ) :
    Field C g digits E × Fin w → σ
  | (.inl none,_) => zero
  | (.inl (some p),j) => live (.inl p,j)
  | (.inr p,j) => live (.inr p,j)

variable {σ : Type*} [Fintype σ] [Fintype E]

/-- Actual word frame for all real cells, plus the single constant wire
used for every bit of the skipped cell's private size. -/
noncomputable def fields (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    Frame σ (Field C g digits E × Fin w) :=
  ((constants _).subst (joinFields base rest)).select (fieldPin Sum.inl (.inr false))

/-- The optional field costs at most two shared constant gates in addition
to the real physical address frame and the independent public operand frame. -/
theorem fields_size (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    (fields (g := g) (digits := digits) base rest).size ≤
      base.size+(C+C*g*digits)*w*(100*(w+1))+rest.size+2 := by
  rw [fields,Frame.select_size,Frame.subst_size]
  have h := joinFields_size (g := g) (digits := digits) base rest
  have hc := constants_size ((Pin C g digits ⊕ E) × Fin w)
  omega

/-- Evaluation exposes the same physical report and public operands for
every real cell, and a genuine false Boolean at the spare. -/
theorem fields_eval (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w))
    (x : σ → Bool) (p : Field C g digits E) (j : Fin w) :
    (fields base rest).eval x (p,j) =
      p.elim (fun o => o.elim false (fun r => (FinalReports.frame base).eval x (r,j))) (fun z => rest.eval x (z,j)) := by
  rcases p with (_|r) | z <;>
    simp [fields,fieldPin,Frame.select_eval,Frame.subst_eval,constants_eval,joinFields]

variable {cap d t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

omit [Fintype E] in
/-- Numeric directory fields at a real physical owner of the chronological
roster, after the stable site regrouping. -/
theorem directory_real (args : Field C g digits E → ℕ) (c : Fin C) :
    let D := History.directory S L boxes sh lh priv reports args x y cells off box
    D.privateWires c.castSucc = args (.inl (some (.inl c))) ∧
      D.reports c.castSucc = (countPins c).map (List.map (fun p => args (.inl (some p)))) := by
  simp only [History.directory,Directory.regroup,Template.directory,History.template,priv,reports,
    Fin.lastCases_castSucc,List.map_map,Function.comp_def,and_self]

omit [Fintype E] in
/-- The actual skipped directory entry reads the designated zero operand
and contains exactly the empty report list. -/
theorem directory_spare (args : Field C g digits E → ℕ) :
    let D := History.directory S L boxes sh lh priv reports args x y cells off box
    D.privateWires (Fin.last C) = args (.inl none) ∧ D.reports (Fin.last C) = [] := by
  simp only [History.directory,Directory.regroup,Template.directory,History.template,priv,reports,
    Fin.lastCases_last,List.map_nil,and_self]

omit [Fintype E] in
/-- Each real native packet has one count-list prefix and the fixed
row length and digit addresses of each gadget field. -/
theorem reportWordCount_real (c : Fin C) :
    (History.template S L boxes sh lh (priv (g := g) (digits := digits) (E := E)) reports).reportWordCount c.castSucc =
      1+g*(1+digits) := by
  change 1+((reports (g := g) (digits := digits) (E := E) c.castSucc).map (fun r => 1+r.length)).sum = _
  simp [reports,countPins,List.map_ofFn,Function.comp_def]

omit [Fintype E] in
/-- The skipped native packet still encodes the zero length of its empty
count-list directory. -/
theorem reportWordCount_spare :
    (History.template S L boxes sh lh (priv (C := C) (g := g) (digits := digits) (E := E)) reports).reportWordCount
      (Fin.last C) = 1 := by
  change 1+((reports (g := g) (digits := digits) (E := E) (Fin.last C)).map (fun r => 1+r.length)).sum = _
  simp [reports]

omit [Fintype E] in
/-- Total report words, with each actual row prefix, every real cell prefix,
and the one empty skipped-cell prefix. -/
theorem reportWords_sum :
    (∑ c : Fin (C+1), (1+((reports (g := g) (digits := digits) (E := E) c).map (fun r => 1+r.length)).sum)) =
      C*(1+g*(1+digits))+1 := by
  rw [Fin.sum_univ_castSucc]
  simp [reports,countPins,List.map_ofFn,Function.comp_def]

/-- Exact static source volume for the full native template, including the
extra operand and the skipped owner's one report word. -/
theorem sourceVolume_eq :
    History.sourceVolume S L boxes (reports (C := C) (g := g) (digits := digits) (E := E)) =
      1+a+C+S.rows.length+History.tagWords S+L.rows.length+History.tagWords L+
      (C+C*g*digits+1+Fintype.card E)+(∑ i, (boxes i).length)+
      (∑ i, (CellPacketGeometry.SiteWords.boxWords (boxes i)).length)+(C*(1+g*(1+digits))+1) := by
  rw [History.sourceVolume,reportWords_sum]
  simp only [Field,Pin,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  ring

variable {D d₀ k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d₀ k w σ) (z : σ → Bool) (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F z)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
  (rest : Frame σ (E × Fin w))
local notation3 "args₀" => fun p => value fun j => (fields (g := g) (digits := digits) (CellAddressViews.frame F) rest).eval z (p,j)

include h fit in
/-- The real owners of the native history directory contain the physical
private-bit size and canonical report addresses computed from the terminal network. -/
theorem emitted_real (c : Fin C)
    (room : guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c + g*digits ≤ 2^w) :
    let G := History.directory S L boxes sh lh priv reports args₀ x y cells off box
    G.privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c.castSucc = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  obtain ⟨hp,hr⟩ := directory_real S L boxes sh lh x y cells off box args₀ c
  obtain ⟨h₁,h₂,h₃⟩ := bank_sizes N cell state c
  dsimp only
  rw [hp,hr]
  simp only [fields_eval,Sum.elim_inl,Option.elim_some,FinalCell.privateBits,FinalCell.countBase,h₁,h₂,h₃]
  exact ⟨private_value N cell _ siteID edgeID portID F h fit c,
    countPins_value N cell _ siteID edgeID portID F h fit c room⟩

include h in
/-- The measured terminal tile load and external report length supply
the required word capacity for a real owner. -/
theorem emitted_real_of_load (c : Fin C) (M E₀ : ℕ)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hexp : ∀ u : Fin C, Shortening.localRecords N true (fun v => (state v).staticNodes)
      (fun v => (state v).expandedLoad) (fun v => cell v=u) ≤ M)
    (hext : suppliedSize N cell c + g*digits ≤ E₀) (width : 3*M+E₀ < 2^w) :
    let G := History.directory S L boxes sh lh priv reports args₀ x y cells off box
    G.privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c.castSucc = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  have cap (u : Fin C) := (merged_bank_capacity N state cell u hin).trans (Nat.mul_le_mul_left 3 (hexp u))
  apply emitted_real S L boxes sh lh x y cells off box N cell state siteID edgeID portID F z h
    (fun u => (cap u).trans_lt (by omega)) rest c
  have hp := (Nat.le_add_right _ (suppliedSize N cell c)).trans (cap c)
  omega

/-- The spare entry of this actual Boolean frame emits numerical zero even
at width zero and never emits a subtotal field. -/
theorem emitted_spare (base : Frame σ (View s m n C × Fin w)) (z : σ → Bool) :
    let args := fun p => value fun j => (fields (g := g) (digits := digits) base rest).eval z (p,j)
    let G := History.directory S L boxes sh lh priv reports args x y cells off box
    G.privateWires (Fin.last C) = 0 ∧ G.reports (Fin.last C) = [] := by
  intro args G
  obtain ⟨hp,hr⟩ := directory_spare S L boxes sh lh x y cells off box args
  refine ⟨hp.trans ?_,hr⟩
  simpa only [args,fields_eval,Sum.elim_inl,Option.elim_none] using zero_value w

end Packing.FinalReports.Spare

namespace CellPacketGeometry.History.Native

open Packing.FinalReports

/-- Route the single additional emitter operand to the already shared zero
pin of the native access frame. -/
def Access.withSpareReports {a d t k w C g digits : ℕ} {R B U V E σ : Type}
    (A : Access R B U V (Pin C g digits ⊕ E) σ a d t k w) :
    Access R B U V (Spare.Field C g digits E) σ a d t k w where
  history := A.history
  binding := A.binding
  table := A.table
  field := Spare.fieldPin A.field A.zero
  valid := A.valid
  zero := A.zero

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalPacketRate

/-! # Physical time of the shared terminal packet and routing emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Packing Shortening Shortening.PublicCapacity Diagonal TeamScales Filter
open VPVNP.VerifierNetwork GeometryAdviceRate CellPacketGeometry CellPacketGeometry.LiveWords
open TerminalCells Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube

/-- A sparse scalar volume bounded per routing rectangle converts the complete
one-table terminal emitter's cubic cost into a single power of the physical
logarithmic word width. -/
theorem packet_cost_polynomial {R volume controls L h A K d : ℕ}
    (positive : 1≤h) (width : L ≤ K*h) (shape : volume+controls ≤ A*R*h^d) :
    (20000*R+250050*volume+controls)*(L+1)^3 ≤
      ((20000+250050*A)*(K+1)^3)*R*h^(d+3) := by
  have power : 1≤h^d := Nat.succ_le_of_lt (pow_pos positive d)
  have hr : R ≤ R*h^d := Nat.le_mul_of_pos_right _ power
  have linear : 20000*R+250050*volume+controls ≤ (20000+250050*A)*R*h^d := by
    calc
      _ ≤ 20000*(R*h^d)+250050*(volume+controls) := by
        have bound := Nat.mul_le_mul_left 20000 hr
        omega
      _ ≤ 20000*(R*h^d)+250050*(A*R*h^d) := Nat.add_le_add_left (Nat.mul_le_mul_left _ shape) _
      _ = _ := by ring
  have len : L+1 ≤ (K+1)*h := by rw [Nat.add_mul]; omega
  exact (Nat.mul_le_mul linear (Nat.pow_le_pow_left len 3)).trans_eq (by rw [pow_add]; ring)

/-- The three sort depths and the input-owner histogram fit the same physical
word once the actual public scalar volume fits. -/
theorem packet_depths {EPin IPin Orig : Type} [Fintype EPin] {s C L : ℕ}
    (T : Template EPin IPin Orig s C) (room : 4*T.publicVolume ≤ 2^L) :
    T.publicDepth≤L ∧ T.chunkDepth≤L ∧ T.recordDepth≤L ∧ Nat.clog 2 (s+C)≤L := by
  dsimp only [Template.publicDepth,Template.chunkDepth,Template.recordDepth]
  dsimp only [Template.publicVolume] at room
  exact ⟨Nat.clog_le_of_le_pow (by omega),Nat.clog_le_of_le_pow (by omega),
    Nat.clog_le_of_le_pow (by omega),Nat.clog_le_of_le_pow (by omega)⟩

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
  (S : SiteSchedule e) {alpha xx : ℕ} (scale : EpochScales S alpha xx)

/-- The native geometry clock and its entire serialized table at the true
terminal grid shape. The remaining numerical inputs are the source-pin DAG
charge and the sparse packet scalar volume; the joint emitter's size, all row
references and the number of output bits are derived from the constructed frame. -/
theorem eventually_terminal_packet_program (degree : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ H : ℝ, 0≤H → ∀ A : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
    let start := CoverScale.initialDepth (Cube D) r n
    let tiles := CoverScale.sites (Cube D) start
    let epochsN := epochs scale.τ n
    let depth := EnrichedOuter.depth S start epochsN
    let shape := boundary S start epochsN
    let cells := CoverScale.sites (Cube D) depth
    let live := teams scale.α scale.τ (S.fanIn^S.rounds) n*tiles
    let originals := (S.fanIn^S.rounds)^epochsN*tiles
    let rows := routingRows shape cells originals live
    let L := (360*Fintype.card (Cube D)+60)*logWidth r n
    ∀ {X G Y Move EPin IPin Orig HistoryPins : Type} [Fintype HistoryPins] [Fintype X] [Fintype G] [Fintype Y] [Fintype Move] [Fintype EPin] [Fintype IPin]
      {reserve active b w ports v s k a pcells : ℕ}
      (hist : Frame (X ⊕ G) (Y ⊕ Unit)) (ord : G ≃ Fin active) (fits : active≤reserve) (input : X → Bool)
      (enum : Fin (Fintype.card (Cube D)) ≃ Cube D) (number : (Cube D → Deck (depth+1)) ≃ Fin cells)
      (cf : cells≤2^b) (p : Params) (_liveEq : (p.R+1)*p.sites = live) (vf : shape.sites≤2^w) (host width : Fin ports → ℕ)
      (name : ℕ → ℕ → ℕ) (hb : b≤w) (old : Fin originals → Fin shape.sites)
      (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin shape.sites × Fin w))
      (read : RouteRows.Pins Move (Fintype.card (Cube D)) (depth+1) shape.sites shape.edges w → Y)
      (controls : Fin v → Fin (2^w)) (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) HistoryPins) (T : Template EPin IPin Orig s pcells)
      (up : Frame ((Wires Move (Fintype.card (Cube D)) depth shape.sites shape.edges w b ⊕ Bool) ⊕ HistoryPins) (Base s k w EPin IPin))
      (anchors : Frame ((Wires Move (Fintype.card (Cube D)) depth shape.sites shape.edges w b ⊕ Bool) ⊕ HistoryPins) (Fin s × Fin a))
      (owner : Fin s → Fin pcells) (pin : Orig → T.Fields) (pad : s<2^a) (dest head : ℕ),
      1≤w → w≤60*logWidth r n → k≤L → a≤L →
      T.publicVolume+v ≤ A*rows*(logWidth r n)^degree →
      let shared := aux.size+keep.size+up.size+anchors.size
      ((hist.size+3*(reserve-active)+3+reserve+shared:ℕ):ℝ) ≤ H*r*(n:ℝ)^(92/100:ℝ) →
      let em := packetEmitter enum number cf p vf host width name hb old aux read controls keep T up anchors owner pin pad dest head
      let table := geometryTable hist ord fits em input
      let o := (shape.edges+p.slots)*3+
        (Packing.RoutingOutputs.count (shape.edges+p.slots) cells originals live+
          ((cells+(originals+cells))+(v+Total T.publicDepth T.chunkDepth)))
      ((ticks table.size reserve o w (60*logWidth r n)+GeometryAdviceRate.packetWords table.size reserve o w*(60*logWidth r n):ℕ):ℝ) <
        r*(n:ℝ)^(93/100:ℝ) := by
  let coeff := 360*Fintype.card (Cube D)+60
  obtain ⟨ω₁,hω₁,rate⟩ := eventually_terminal_program S scale (degree+3) 1
  obtain ⟨ω₂,hω₂,logSmall⟩ := exists_polylog_budget degree (by norm_num : (0:ℝ)<1)
  refine ⟨min ω₁ ω₂,lt_min hω₁ hω₂,fun H hH A => ?_⟩
  let B := (20000+250050*A)*(coeff+1)^3
  filter_upwards [rate H (B:ℝ) 60 hH (Nat.cast_nonneg _) (by norm_num),eventually_compiled_dimensions S scale,
    logSmall,eventually_ge_atTop 1,eventually_ge_atTop (4*A)] with n clock dims logs hn coefficient
  intro r hr bound start tiles epochsN depth shape cells live originals rows L X G Y Move EPin IPin Orig HistoryPins _ _ _ _ _ _ _
    reserve active b w ports v s k a pcells hist ord fits input enum number cf p liveEq vf host width name hb old aux read controls keep
    T up anchors owner pin pad dest head positive words wk wa mass shared sharedBound em table o
  obtain ⟨cfit,_,rowCap,key,sixty,logR,_⟩ := dims r hr
  have narrow (v : ℝ) (hv : min ω₁ ω₂ ≤ v) : (r:ℝ) ≤ 2^((n:ℝ)^v) :=
    bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hv))
  have logN : (logWidth r n)^degree ≤ n := by
    have logR := logs r hr (narrow ω₂ (min_le_right ..))
    rw [Real.rpow_one] at logR
    exact_mod_cast logR
  have nle : n≤r*n := Nat.le_mul_of_pos_left _ hr
  have polynomial := Nat.mul_le_mul (Nat.mul_le_mul (coefficient.trans nle) rowCap) (logN.trans nle)
  have limit : 4*T.publicVolume ≤ (r*n)^3 := by
    calc
      _ ≤ 4*(A*rows*(logWidth r n)^degree) := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans mass)
      _ = ((4*A)*rows)*(logWidth r n)^degree := by ring
      _ ≤ (r*n)*(r*n)*(r*n) := polynomial
      _ = _ := by ring
  have baseRoom : r*n≤2^(logWidth r n) := by
    rw [public_logWidth]
    exact (show r*n≤2*n*r by nlinarith only [Nat.zero_le (n*r)]).trans (Nat.le_pow_clog (by decide) _)
  have paddedRoom : 4*T.publicVolume ≤ 2^L := by
    have h₃ : (2^(logWidth r n))^3 = 2^(3*logWidth r n) := by rw [← pow_mul,Nat.mul_comm]
    exact limit.trans ((Nat.pow_le_pow_left baseRoom 3).trans (h₃.le.trans
      (Nat.pow_le_pow_right (by decide) (show 3*logWidth r n ≤ L by omega))))
  obtain ⟨wp,wd,wb,wh⟩ := packet_depths T paddedRoom
  have wr : w≤L := words.trans sixty
  have allocation : 1+Packing.CellAddressCircuit.count shape.sites (shape.edges+p.slots) ((p.R+1)*p.sites) cells+
      originals+(p.R+1)*p.sites ≤ rows := by
    have slot : p.slots = 4*live := by unfold Params.slots; rw [←liveEq]; ring
    rw [slot,liveEq]; rfl
  have actual := packetEmitter_size enum number cf p vf host width name hb old aux read controls keep T up anchors owner pin
    pad dest head allocation key ⟨hb.trans wr,wr,logR⟩ wk wa wp wd wb wh
  have charge := packet_cost_polynomial (GeometryAdviceRate.indexWidths hr hn).1
    (le_rfl : L≤coeff*logWidth r n) mass
  have total := actual.trans (Nat.add_le_add_left charge _)
  have boundEm : ((em.size+o*w:ℕ):ℝ) ≤ shared+(B:ℝ)*rows*(logWidth r n:ℝ)^(degree+3) := by
    have numerals : em.size+o*w ≤ shared+B*rows*(logWidth r n)^(degree+3) := by
      dsimp only [o]
      rw [←liveEq]
      exact total
    exact_mod_cast numerals
  have program := clock r hr (narrow ω₁ (min_le_left ..)) cells cfit (60*logWidth r n) shared hist ord fits em input positive
    (by norm_num) sharedBound
  specialize program (by
    simpa only [o,liveEq] using boundEm)
  simpa only [o,liveEq] using program

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeArenaRate

/-! # Word width for the length-only cube and routing allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

variable {ι : Type*} {scale : ι → ℕ}

/-- A single exponent bounds the scalar on every length in the specified family. -/
def Poly (scale f : ι → ℕ) := ∃ e : ℕ, ∀ i, f i ≤ (scale i+2)^e

/-- Domination preserves a uniform polynomial bound. -/
theorem Poly.mono {f g : ι → ℕ} (h : Poly scale g) (hg : ∀ i, f i ≤ g i) : Poly scale f := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun i ↦ (hg i).trans (he i)⟩

/-- Fixed integers are uniformly representable. -/
theorem Poly.const (k : ℕ) : Poly scale (fun _ ↦ k) :=
  ⟨k,fun i ↦ (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

/-- Adding two address spans gives another uniformly polynomial span. -/
theorem Poly.add {f g : ι → ℕ} (hf : Poly scale f) (hg : Poly scale g) : Poly scale (fun i ↦ f i+g i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨max e d+1,fun i ↦ ?_⟩
  let B := scale i+2
  have bp : 0 < B := by dsimp [B]; omega
  have a : f i ≤ B^(max e d) := (he i).trans (Nat.pow_le_pow_right bp (le_max_left _ _))
  have b : g i ≤ B^(max e d) := (hd i).trans (Nat.pow_le_pow_right bp (le_max_right _ _))
  change _ ≤ B^(max e d+1)
  rw [pow_succ]
  calc _ ≤ B^(max e d)+B^(max e d) := Nat.add_le_add a b
       _ = B^(max e d)*2 := by omega
       _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [B]; omega)

/-- Array grids and fixed-width strides preserve uniform polynomial growth. -/
theorem Poly.mul {f g : ι → ℕ} (hf : Poly scale f) (hg : Poly scale g) : Poly scale (fun i ↦ f i*g i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨e+d,fun i ↦ (Nat.mul_le_mul (he i) (hd i)).trans_eq (pow_add ..).symm⟩

/-- The cube dimension is fixed before the length threshold. -/
theorem Poly.pow {f : ι → ℕ} (hf : Poly scale f) (k : ℕ) : Poly scale (fun i ↦ (f i)^k) := by
  obtain ⟨e,he⟩ := hf
  exact ⟨e*k,fun i ↦ (Nat.pow_le_pow_left (he i) k).trans_eq (pow_mul ..).symm⟩

/-- Scalar bounds on the public input sizes. The packet, singleton, pair-view,
owner, address, and receiving-cell allocations are computed from these. -/
structure LengthBounds (scale : ι → ℕ) (H : ι → CubeHeaderInstall.Inputs)
    (cells cables maxRows teams stride : ι → ℕ) : Prop where
  /-- High-water address of the preceding geometry computation. -/
  address : Poly scale (fun i ↦ (H i).header)
  /-- Coordinate alphabet size. -/
  symbols : Poly scale (fun i ↦ (H i).d)
  /-- Number of coordinate rows. -/
  axes : Poly scale (fun i ↦ (H i).a)
  /-- Padded block count. -/
  blocks : Poly scale (fun i ↦ (H i).blocks)
  /-- Maximum declared row word. -/
  cap : Poly scale (fun i ↦ (H i).cap)
  /-- Allocated final cell rows. -/
  cellCount : Poly scale cells
  /-- Public geometric cable capacity. -/
  cableCount : Poly scale cables
  /-- Capacity of the native transmission directory. -/
  rowCount : Poly scale maxRows
  /-- Number of teams. -/
  teamCount : Poly scale teams
  /-- Length-only upper bound on one receiving-cell address range. -/
  cellWidth : Poly scale stride

/-- Every one of the native arrays fits a single polynomial in the original
input and batch sizes, with exponent independent of the individual lengths. -/
theorem LengthBounds.arena (H : ι → CubeHeaderInstall.Inputs) (cells cables maxRows teams stride : ι → ℕ)
    (hbound : LengthBounds scale H cells cables maxRows teams stride) (n b h K s : ℕ) :
    Poly scale (fun i ↦ (⟨H i,n,b,h,K,s,cells i,cables i,maxRows i,teams i,stride i⟩ : Layout).stop) := by
  have choose : Poly scale (fun i ↦ (H i).d.choose 2) := (hbound.symbols.pow 2).mono (fun i ↦ Nat.choose_le_pow _ _)
  dsimp only [Layout.stop,Layout.cellBank,Layout.pairBase,TableLayout.reserveEnd,Layout.records,
    Layout.hostDirectory,Layout.pairDirectory,Layout.ownerBase,Layout.teamTotals,Layout.groupWeights,
    Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,Layout.cableMean,Layout.demands,
    Layout.nodes,Layout.heads,Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,
    Layout.vertexCap,Layout.alphabet,Physical.Owned.packetTrials,Layout.pairStride,CubeHeaderInstall.Inputs.volume]
  repeat' first
    | exact hbound.address | exact hbound.symbols | exact hbound.axes | exact hbound.blocks
    | exact hbound.cap | exact hbound.cellCount | exact hbound.cableCount | exact hbound.rowCount
    | exact hbound.teamCount | exact hbound.cellWidth | exact choose | exact Poly.const _
    | apply Poly.add | apply Poly.mul | apply Poly.pow

/-- A polynomially sized joint arena fits the paper's chosen logarithmic
hardware word, uniformly over all positive batch lengths. -/
theorem eventually_arena_word {L : ℕ × ℕ → Layout} (E : ℕ)
    (poly : Poly (fun p : ℕ × ℕ ↦ p.2*p.1) (fun p ↦ (L p).stop)) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (L (t,r)).stop < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := poly
  filter_upwards [Diagonal.eventually_polynomial_words (2^e) e E] with t word
  intro r hr
  have addr : (L (t,r)).stop ≤ (r*t+2)^e := he (t,r)
  have span : r*t+2 ≤ 2*(r*t+1) := by omega
  have bound := Nat.pow_le_pow_left span e
  rw [mul_pow] at bound
  exact (addr.trans bound).trans_lt (word r hr)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end
