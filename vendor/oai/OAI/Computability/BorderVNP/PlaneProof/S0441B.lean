module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0436
public import OAI.Computability.BorderVNP.PlaneProof.S0435
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0433B
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0426B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsParameters

/-! # The seven finite task parameters from the sorted geometry and real report image

Report preparation changes tail lengths and supplies new bits. Original ownership,
descriptor markers, supplied-bank addresses and canonical widths survive. Thus the
task producer sees the same owned ordinal as the six-word producer and the correct
external length in the actual seven-word initializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement TeamRAM

variable {Site : Type}

/-- All local ownership ranks remain valid after the native field report pass. -/
theorem before_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (rows : List Row) (m : ℕ → ℕ)
    (owners : ∀ c < b.cells, ∀ z ∈ rows, z.Outside l (b.banks+2*c)) {c : ℕ} (hc : c ≤ b.cells) :
    b.before (image l rows m) c=b.before m c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have own : b.owner (image l rows m) c=b.owner m c := image_outside l rows m (owners c (by omega))
    simp only [TypedTaskBuilder.Layout.before,own,ih (by omega)]

/-- The local six-word header and the subsequently produced seven-word task
refer to the same global cell, using the actual unchanged owner column. -/
theorem global_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (rows : List Row) (m : ℕ → ℕ)
    (owners : ∀ c < b.cells, ∀ z ∈ rows, z.Outside l (b.banks+2*c)) {i : ℕ} (rank : i < b.before m b.cells) :
    TypedTaskBuilder.globalCell b (image l rows m) i=TypedTaskBuilder.globalCell b m i := by
  let c := TypedTaskBuilder.globalCell b m i
  obtain ⟨size,own,position⟩ := TypedTaskBuilder.global_spec b m rank
  have same : b.owner (image l rows m) c=b.owner m c := image_outside l rows m (owners c size)
  have pos : b.before (image l rows m) c=i := (before_after_reports l b rows m owners size.le).trans position
  have result := TypedTaskBuilder.global_at b (image l rows m) size (same.trans own)
  change TypedTaskBuilder.globalCell b (image l rows m) (b.before (image l rows m) c)=c at result
  rwa [pos] at result

/-- The physical layout of one ordinary finite task before report preparation.
The sorted geometry reserves four descriptors for the supplemental splice. -/
structure TaskGeometry (b : TypedTaskBuilder.Layout) (r : Row) (o : Batch.Owned Site) (m : ℕ → ℕ) : Prop where
  /-- The descriptor range begins after its true sorted start marker. -/
  first : b.sorted+m (b.sorted+b.padded+r.number)+1=o.placed.descriptorBase
  /-- The exclusive stop marker includes the immutable prefix and four tail descriptors. -/
  past : b.sorted+m (b.sorted+b.padded+(b.stops+r.number))=o.placed.descriptorBase+3*((prefixChunks o.placed).length+4)
  /-- The physical delivered bank starts at the address emitted by the bank producer. -/
  bank : m (b.banks+2*r.number+1)=r.base
  /-- The external width emitted by the edge-offset scan counts the preexisting supplied bits. -/
  canonical : m (b.offsets+2*b.cables+r.number)=r.canonical
  /-- The placed task starts in that physical supplied bank. -/
  start : r.base=o.placed.externalBase
  /-- The reserved scratch arena of this global cell. -/
  scratch : b.scratch+b.scratchStride*r.number=o.placed.scratchBase
  /-- The retained private-burst arena of this global cell. -/
  burst : b.bursts+b.burstStride*r.number=o.placed.burstBase
  /-- Actual global three-word private-call row selected by the owned initializer. -/
  call : b.call r.number=o.callRow

/-- All seven words emitted after the real scalar report pass match the
argument of the supplemental initializer. The fourth word includes both
the canonical width and the true appended tail read from its updated bank. -/
theorem parameters_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (o : Batch.Owned Site) (supplied : List Bool) (m : ℕ → ℕ) {i : ℕ}
    (rank : i < b.before m b.cells) (number : TypedTaskBuilder.globalCell b m i=r.number)
    (owners : ∀ c < b.cells, ∀ z ∈ early++r::late, z.Outside l (b.banks+2*c))
    (geom : TaskGeometry b r o m) (tails : b.tails=l.tails) (width : r.canonical=supplied.length)
    (external : o.placed.external=supplied++r.bits) (sep : r.Separated l)
    (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (stable : ∀ a ∈ [b.sorted+b.padded+r.number,b.sorted+b.padded+(b.stops+r.number),
        b.banks+2*r.number+1,b.offsets+2*b.cables+r.number], ∀ z ∈ early++r::late, z.Outside l a) :
    let mt := image l (early++r::late) m
    b.row mt (TypedTaskBuilder.globalCell b mt i)=TypedTaskBuilder.parameters o.typed := by
  intro mt
  rw [global_after_reports l b (early++r::late) m owners rank,number]
  have keep (a : ℕ) (h : a ∈ [b.sorted+b.padded+r.number,b.sorted+b.padded+(b.stops+r.number),
      b.banks+2*r.number+1,b.offsets+2*b.cables+r.number]) : mt a=m a := image_outside _ _ _ (stable _ h)
  have tail : mt (b.tails+r.number)=r.bits.length := tails ▸ (final_readback l early late r m sep apart).1
  have length : (o.typed.cell.chunks).length=(prefixChunks o.placed).length+4 := by
    simp [Batch.Owned.typed,Supplement.task,tailChunks]
  change [b.sorted+mt (b.sorted+b.padded+r.number)+1,b.sorted+mt (b.sorted+b.padded+(b.stops+r.number)),
    mt (b.banks+2*r.number+1),mt (b.offsets+2*b.cables+r.number)+mt (b.tails+r.number),
    b.scratch+b.scratchStride*r.number,b.bursts+b.burstStride*r.number,b.call r.number]=
    [o.placed.descriptorBase,o.placed.descriptorBase+3*o.typed.cell.chunks.length,o.placed.externalBase,
    o.placed.external.length,o.placed.scratchBase,o.placed.burstBase,o.callRow]
  rw [keep _ (by simp),keep _ (by simp),keep _ (by simp),keep _ (by simp),tail,length,geom.first,geom.past,
    geom.bank,geom.start,geom.canonical,width,external,List.length_append,geom.scratch,geom.burst,geom.call]

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorGeometryFields

/-! # Actual bit-major field report pins and opaque original-site pointers

The shared terminal frame computes the private and supplied extents and all
opaque source pointers. Transposing the two count-address pins makes digit
the outer physical loop, while the report directory still groups bits by
field value. The skipped owner has zero private wires and no reports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports FiniteEvaluator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0050 (zero_value)
open RoutingISA
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]

/-- Input pin of a scalar address in the shared digit-major address frame. -/
def transpose {g digits : ℕ} : Spare.Field C g digits (Fin entries) → Spare.Field C digits g (Fin entries)
  | .inl none => .inl none
  | .inl (some (.inl c)) => .inl (some (.inl c))
  | .inl (some (.inr (c,v,j))) => .inl (some (.inr (c,j,v)))
  | .inr i => .inr i

/-- The immutable private-wire pin of a physical owner, or the hole's literal zero. -/
abbrev priv (g digits : ℕ) : Fin (C+1) → Spare.Field C g digits (Fin entries) := Spare.priv

/-- One vector of little-endian count addresses per actual scalar ID; the hole has none. -/
abbrev rep (g digits : ℕ) : Fin (C+1) → List (List (Spare.Field C g digits (Fin entries))) := Spare.reports

/-- Native absolute pointer for the one-copy opaque description. -/
def pointerField (g digits : ℕ) (i : Fin entries) : Spare.Field C g digits (Fin entries) := .inr i

variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)

/-- The fully shared finite word frame, computing opaque pointers and
bit-major count addresses from the actual terminal geometry bank. -/
noncomputable def frame : Frame σ (Spare.Field C g digits (Fin entries) × Fin w) :=
  (SignedFields.frame F boxes entry arena stride gap desc digits g).select (fun p => (transpose p.1,p.2))

/-- The transposed bit selection costs no additional gates. -/
theorem frame_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C ≤ R) (originals : C+entries+1 ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame F boxes entry arena stride gap desc g digits).size ≤
      8000*R*(W+1)^3+(C+C*digits*g)*w*(100*(w+1))+2 :=
  SignedFields.frame_cubic F boxes entry arena stride gap desc digits g R W rows originals widths

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    {x : σ → Bool} (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

/-- Numeric operand value decoded from the physically emitted word. -/
noncomputable def operand (p : Spare.Field C g digits (Fin entries)) :=
  value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (p,b))
local notation3 "args" => operand F boxes entry arena stride gap desc g digits (x:=x)
local notation3 "privateN" c => guessedSize N cell c+siteSize N cell c (fun v => (state v).size)
local notation3 "baseN" c => (privateN c)+suppliedSize N cell c

include physical sizeFit in
/-- The true private wire count from the terminal marker column. -/
theorem private_read (c : Fin C) : args ((priv g digits) c.castSucc)=privateN c := by
  simpa only [operand,priv,Spare.priv,Fin.lastCases_castSucc,frame,Frame.select_eval,transpose,SignedFields.frame_eval,
    Spare.fields_eval,Sum.elim_inl,Option.elim_some] using
    FinalReports.private_value (g:=digits) (digits:=g) N cell _ sid edges ports F physical sizeFit c

include physical sizeFit in
/-- The emitted count bit for scalar v at binary place j lives at true
private size plus supplied size plus j times the alphabet size plus v. -/
theorem address_read (c : Fin C) (v : Fin g) (j : Fin digits)
    (room : (baseN c)+j.val*g+v.val < 2^w) :
    args (.inl (some (.inr (c,v,j))))=(baseN c)+j.val*g+v.val := by
  simpa only [operand,frame,Frame.select_eval,transpose,SignedFields.frame_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_some] using
    FinalReports.address_value N cell _ sid edges ports F physical sizeFit c j v room

include physical sizeFit in
/-- Every one-copy source pointer is the actual private-placement address
in its retained host's receiving arena. -/
theorem pointer_read (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val) (hd : desc < 2^w)
    (room : ∀ c : Fin C, (∑ i : Fin entries, if cell (host i)=c then desc else 0) < 2^w)
    (i : Fin entries) (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w) :
    args (pointerField g digits i)=arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  simpa only [operand,frame,Frame.select_eval,pointerField,transpose] using
    SignedFields.pointer_read F boxes entry arena stride gap desc digits g N cell state sid edges ports x physical sizeFit
      host hosts old owners hd room i limit

variable {cap h t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (sx : Pins R B h → Bool) (ly : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => History.directory S L boxes sh lh (priv g digits) (rep g digits) args sx ly cells off box

private theorem countPins_major {g digits : ℕ} (get : Spare.Field C g digits (Fin entries) → ℕ) (c : Fin C)
    (base : ℕ) (atBit : ∀ (v : Fin g) (j : Fin digits), get (.inl (some (.inr (c,v,j))))=base+j.val*g+v.val) :
    (countPins (g:=g) (digits:=digits) c).map (List.map fun p => get (.inl (some p)))=Reports.fields base g digits := by
  simp only [countPins,Reports.fields,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext v
  apply congrArg List.ofFn
  funext j
  have h := atBit v j
  simpa [Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

private theorem address_fit {base digits g bound : ℕ} (room : base+digits*g ≤ bound) (j : Fin digits) (v : Fin g) :
    base+j.val*g+v.val < bound := by
  have before := Nat.mul_le_mul_right g (show j.val+1 ≤ digits from j.isLt)
  rw [Nat.add_mul,Nat.one_mul] at before
  have pos := v.isLt
  omega

private theorem directory_from_fields (get : Spare.Field C g digits (Fin entries) → ℕ) (c : Fin C) (work base : ℕ)
    (privateWord : get ((priv g digits) c.castSucc)=work)
    (bits : ∀ (v : Fin g) (j : Fin digits), get (.inl (some (.inr (c,v,j))))=base+j.val*g+v.val) :
    let D := History.directory S L boxes sh lh (priv g digits) (rep g digits) get sx ly cells off box
    D.privateWires c.castSucc=work ∧ D.reports c.castSucc=Reports.fields base g digits := by
  intro D
  have «given» := Spare.directory_real (C:=C) (g:=g) (digits:=digits) (E:=Fin entries) S L boxes sh lh sx ly cells off box get c
  simp only [priv,Spare.priv,Fin.lastCases_castSucc] at privateWord
  exact ⟨«given».1.trans privateWord,«given».2.trans (countPins_major get c base bits)⟩

include physical sizeFit in
/-- Private width and bit-major report words in the real physical cell entry. -/
theorem directory_real (c : Fin C) (room : (baseN c)+digits*g ≤ 2^w) :
    (G₀).privateWires c.castSucc= (privateN c) ∧ (G₀).reports c.castSucc=Reports.fields (baseN c) g digits := by
  exact directory_from_fields boxes g digits S L sh lh sx ly cells off box args c (privateN c) (baseN c)
    (private_read F boxes entry arena stride gap desc g digits N cell state sid edges ports physical sizeFit c)
    (fun v j => address_read F boxes entry arena stride gap desc g digits N cell state sid edges ports physical sizeFit c v j
      (address_fit room j v))

/-- Native directory fields of the inactive sentinel. -/
theorem directory_hole :
    (G₀).privateWires (Fin.last C)=0 ∧ (G₀).reports (Fin.last C)=[] := by
  obtain ⟨size,empty⟩ := Spare.directory_spare S L boxes sh lh sx ly cells off box args
  refine ⟨size.trans ?_,empty⟩
  simp only [operand,frame,Frame.select_eval,transpose,SignedFields.frame_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_none,zero_value]

/-- The exact sparse source volume, charging the opaque slot words, the
real cells' count addresses and one empty directory entry. -/
theorem sourceVolume_eq :
    History.sourceVolume S L boxes (rep (C:=C) (entries:=entries) g digits)=
      1+a+C+S.rows.length+History.tagWords S+L.rows.length+History.tagWords L+
      (C+C*g*digits+1+entries)+(∑ i, (boxes i).length)+(∑ i, (SiteWords.boxWords (boxes i)).length)+
      (C*(1+g*(1+digits))+1) := by
  simpa only [rep,Fintype.card_fin] using
    (Spare.sourceVolume_eq (C:=C) (g:=g) (digits:=digits) (E:=Fin entries) S L boxes)

end CellPacketGeometry.History.Native.FiniteFields

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedRead

/-! # Geometry, both width fields and immutable record image of an attained named node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (header : WorkWords.Ports np) (leaf : P ↪ Fin np) (bound : ℕ → ℕ) (j : ℕ) (S : Format)
    (a : NamedState.Admissible (path.NamedGood last high V E w cap keep) j)
    (programs : Site.Programs a.val.placed.pack.layout)
    (y : S.Output (path.StatePins last high V E w j) (V j) w w → Bool)

/-- The complete saved public valuation and its actual family of private programs. -/
structure Read : Prop where
  /-- True selected geometry, both private width columns, original port attachments and tile loads. -/
  widths : WidthRead header leaf bound j a programs (y ∘ Sum.inl)
  /-- All and only the actual site programs' public marked record fields at their saved names. -/
  tape : S.schema.Image (y ∘ Sum.inr) (a.val.names.sites.trans Fin.valEmbedding) (fun v => (programs v).program)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedReady

/-! # The actual selected population rows at the common static seed and old-slot types -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening Shortening.StaticRows DirectoryCircuit

variable {D m rows V seeds n' b w : ℕ} {K : Type*} [Field K] {P A σ : Type} {bits : P → ℕ}
    (e : PaidIdentity K D m) (pop : PublicPopulation.Pins (Fin rows) σ b w) (col : Columns σ rows D w)
    (code : A ↪ Fin (2^b)) (seed : A ≃ Fin seeds) (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (orient : p.layout.Edge → Bool)
    (sites : p.layout.Site ↪ Fin V) (slot : p.layout.Edge ↪ Fin rows) (x : σ → Bool)

/-- Changing only the type-level seed count keeps all actual measured fields,
including the pointer to the chosen dummy site at every vacant candidate. -/
theorem ready_reseed (h : seeds = n')
    (source : ∃ dummy, Ready e pop col code seed p bin orient sites slot dummy x) :
    ∃ dummy, Ready e pop col code (seed.trans (finCongr h)) p bin orient sites slot dummy x := by
  cases h
  exact source

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows Shortening.PublicDenseReceipt
open Epoch Epoch.Round Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000

variable {D m b k last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    {σ : Type} (select : (r.operands i).Pin → σ) (x : σ → Bool)

local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "source" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2)

set_option backward.isDefEq.respectTransparency false in
/-- The retained selected rows are ready for the literal shared source, using
the same stage-wide seed ordering as the public work and tape circuits. -/
theorem frozen_ready (read : x ∘ select = (O).frame.eval words) :
    (st).perm = (O).perm ∧ ∃ dummy,
      Ready e (mapPins select (O).pop) (mapColumns select (O).col) (O).code (r.directorySeed i)
        source (st).bin (st).positive site slot dummy x := by
  have stage := r.operand_read i c
  refine ⟨stage.1,?_⟩
  have sizes : r.seedCount i = Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
      (path.asPath.depth last high (i.val+1))) := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (r.seedCode i)).symm
  have sr := ready_reseed e (O).pop (O).col (O).code (r.seedCode i) source (st).bin (st).positive
    site (parallelName fun j => (c j).val.names.cables) ((O).frame.eval words) sizes stage.2
  have ids : parallelName (fun j => (c j).val.names.cables) = slot :=
    DFunLike.ext _ _ fun z => Fin.ext ((r.installed i c).slots z).symm
  rw [ids,← read] at sr
  obtain ⟨dummy,ready⟩ := sr
  exact ⟨dummy,ready_map e select (O).pop (O).col (O).code (r.directorySeed i) source (st).bin (st).positive
    site slot dummy x ready⟩

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedWidths

/-! # Child width operands of the named frozen-tape node

A public parallel site row decodes into its child and original row. Its work
and extent fields alias the assigned width bits of that child. The same
child valuation supplies the physical geometry. The private program at the
parallel input has exactly the incoming width certified by its lineage.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort Shortening.PublicParallel WorkWords VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} {k V w : ℕ}

/-- A work or extent bit at the public flat site row, selected from the
corresponding child's shared geometry-and-width input rectangle. -/
def childWidth {Geo : Type} (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool)
    (z : Fin (k*V)) (bit : Fin w) : σ :=
  let a := finProdFinEquiv.symm z
  pin a.1 (.inr (a.2,extent,bit))

/-- Every flattened public slot selects its own child, site, field and bit. -/
theorem childWidth_flat {Geo : Type} (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool)
    (i : Fin k) (z : Fin V) (bit : Fin w) :
    childWidth pin extent (flat i z) bit = pin i (.inr (z,extent,bit)) := by
  simp only [childWidth,flat,Equiv.symm_apply_apply]

/-- Every actual assigned child width is recovered without gates; vacant
public names remain zero across the disjoint flat array. -/
theorem childWidth_covers {Geo : Type} [Fintype Geo] [Fintype σ] {X : Fin k → Type*}
    (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool) (x : σ → Bool)
    (names : ∀ i, X i ↪ Fin V) (amount : ∀ i, X i → ℕ)
    (h : ∀ i,WorkWords.Covers (names i) (amount i) (assignedColumn extent) (x ∘ pin i)) :
    WorkWords.Covers (parallelName names) (fun z => amount z.1 z.2)
      (Frame.initial (fun z : Fin (k*V) × Fin w => childWidth pin extent z.1 z.2)) x := by
  constructor
  · rintro ⟨i,v⟩
    change value (fun j => (Frame.initial _).eval x (flat i (names i v),j)) = _
    simpa only [Frame.initial_eval,childWidth_flat,assignedColumn,Function.comp_apply] using (h i).live v
  · intro z hz
    obtain ⟨⟨i,row⟩,rfl⟩ := finProdFinEquiv.surjective z
    have hole : row ∉ Set.range (names i) := fun hr => hz ((parallelName_mem names i row).mpr hr)
    change value (fun j => (Frame.initial _).eval x (flat i row,j)) = 0
    simpa only [Frame.initial_eval,childWidth_flat,assignedColumn,Function.comp_apply] using (h i).hole row hole

/-- The full flattened input column is a projection of existing pins. -/
theorem childWidth_frame_size {Geo : Type} [Fintype σ] (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool) :
    (Frame.initial (fun z : Fin (k*V) × Fin w => childWidth pin extent z.1 z.2)).size = 0 := rfl

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop}
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np) (bound : ℕ → ℕ)
variable {σ : Type*} (x : σ → Bool)
variable (pin : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → σ)
variable (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (x ∘ pin j))
include previous

/-- On every genuine named child valuation the flat raw parallel pack has
exactly the work, extent and incoming operands required by the frozen node's
image theorem. The child geometry is the original named geometry. -/
theorem frozen_node_widths :
    let p := raw (fun j => (c j).val.placed)
    let names := parallelName (fun j => (c j).val.names.sites)
    let states (v : p.layout.Site) := (old v.1 v.2).program
    (∀ j, x ∘ pin j ∘ Sum.inl = (c j).val.words) ∧
    (∀ v : p.layout.Site, ParseBatchSort.value (x ∘ childWidth pin false (names v)) = (states v).work) ∧
    (∀ v : p.layout.Site, ParseBatchSort.value (x ∘ childWidth pin true (names v)) = (states v).size) ∧
    ∀ v : p.layout.Site,(states v).incoming = incoming p.layout v := by
  intro p names states
  refine ⟨fun j => (previous j).geometry,?_,?_,?_⟩
  · rintro ⟨j,v⟩
    have read := ((previous j).widths false).live v
    change ParseBatchSort.value (fun z => x (childWidth pin false (flat j ((c j).val.names.sites v)) z)) = _
    simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply,
      Bool.false_eq_true,ite_false] using read
  · rintro ⟨j,v⟩
    have read := ((previous j).widths true).live v
    change ParseBatchSort.value (fun z => x (childWidth pin true (flat j ((c j).val.names.sites v)) z)) = _
    simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply,
      ite_true] using read
  · rintro ⟨j,v⟩
    exact (old j v).size.trans ((Inherited.Parallel.incoming_eq (fun j => (c j).val.placed.pack.layout) j v).symm)

/-- The assigned work and extent both read zero on a vacant public parallel row. -/
theorem frozen_width_hole (field : Bool) (row : Fin (k*V i.val))
    (vacant : row ∉ Set.range (parallelName fun j => (c j).val.names.sites)) :
    ParseBatchSort.value (x ∘ childWidth pin field row) = 0 := by
  obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective row
  have ha : a ∉ Set.range (c j).val.names.sites :=
    fun h => vacant ((parallelName_mem (fun j => (c j).val.names.sites) j a).mpr h)
  change ParseBatchSort.value (fun bit => x (childWidth pin field (flat j a) bit)) = 0
  simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply] using
    ((previous j).widths field).hole a ha

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end
