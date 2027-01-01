module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0453
public import OAI.Computability.BorderVNP.PlaneProof.S0423
public import OAI.Computability.BorderVNP.PlaneProof.S0428B
public import OAI.Computability.BorderVNP.PlaneProof.S0452
public import OAI.Computability.BorderVNP.PlaneProof.S0435
public import OAI.Computability.BorderVNP.PlaneProof.S0451
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0181

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryTerminalRate

/-! # Charging the concrete retained-history feeds and physical site lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open LiveWords Packing.Inherited FrozenTape CellSparse Packet VPVNP.VerifierNetwork

/-- One sparse lookup with three packed payload fields costs a cubic factor
in the largest address, field, and sort depth, per true reserved row. -/
theorem siteCost_cubic (a slots q k w W : ℕ) (hb : Nat.clog 2 ((a+1)+slots) ≤ W)
    (hq : q≤W) (hk : k≤W) (hw : w≤W) :
    siteCost a slots q k w ≤ 2000*((a+1)+slots+1)*(W+1)^3 := by
  let b := Nat.clog 2 ((a+1)+slots)
  have h : b≤W := hb
  have u : k+2*w ≤ 3*W := by omega
  have work : (q+1+(k+2*w))*8 + (((k+2*w)+b)+1+q) + b^2*(24*(((k+2*w)+b)+1+q)+1) +
      (k+2*w)*(60*q+16*(k+2*w)+33) + b^2*(24*((k+2*w)+b)+1) ≤ 1000*(W+1)^3 := by
    calc
      _ ≤ (W+1+(3*W))*8 + (((3*W)+W)+1+W) + W^2*(24*(((3*W)+W)+1+W)+1) +
          (3*W)*(60*W+16*(3*W)+33) + W^2*(24*((3*W)+W)+1) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  exact (Nat.mul_le_mul (pow_clog_le ((a+1)+slots)) work).trans (by ring_nf; rfl)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
variable (base : Fin (roster a S L).length → Fin (C+1))
variable (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)
local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "vol₀" => sourceVolume S L boxes rep

/-- The true chronological packet circuit, including its actual cell/bit/box
lookup, has only a cubic logarithmic overhead on the fixed public source
volume in addition to the producing frames themselves. -/
theorem Feeds.ordered_cubic (W : ℕ) (wk : k≤W) (ww : w≤W) (wq : q≤W)
    (wp : (T₀).publicDepth≤W) (wd : (T₀).chunkDepth≤W) (wb : (T₀).recordDepth≤W)
    (wh : Nat.clog 2 ((roster a S L).length+(C+1))≤W)
    (ws : Nat.clog 2 ((a+1)+(roster a S L).length)≤W) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).size ≤
      F.history.size+F.binding.size+F.table.size+F.field.size+16006010*vol₀*(W+1)^3 := by
  have coarse := F.ordered_size S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H W wk ww wq wp wd wb wh
  have mass : (a+1)+(roster a S L).length+1≤3*vol₀ := by simp only [sourceVolume,roster,List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]; omega
  have slots : (roster a S L).length ≤ vol₀ := by simp only [sourceVolume,roster,List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]; omega
  have lookup := (siteCost_cubic a (roster a S L).length q k w W ws wq wk ww).trans
    (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 2000 mass))
  have width : q ≤ (W+1)^3 := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have anchors := Nat.mul_le_mul_right 8 (Nat.mul_le_mul slots width)
  have pos : 0<vol₀ := by unfold sourceVolume; omega
  have one : 0 < vol₀*(W+1)^3 := Nat.mul_pos pos (pow_pos (Nat.succ_pos _) _)
  simp only [Nat.mul_assoc] at lookup ⊢
  rw [show 16000000*vol₀*(W+1)^3 = 16000000*(vol₀*(W+1)^3) from Nat.mul_assoc ..] at coarse
  omega

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepReportAllocation

/-! # Native report returns from the original physical allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0453 (tape_map from_cells from_bundles)

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- Construct the finite tape bijection's physical input from the original grouped
headers, incoming private site strings, allocation and published frame words. -/
theorem ReportAllocation.preparedInput (alloc : ReportAllocation pre post banks l cs q)
    (fp : (pub 0).val=l.frame) (seeded : l.seed q cs.length (readings m))
    (data : ReportDirectory.InputData cs w description pre.bound.bundles (readings m))
    (site : SiteIntervals cs description banks.stride) (ctl : l.control+28 ≤ banks.bankStart)
    (privateEnd : ∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (raw : l.fieldWidth+l.bodyCap < 2^w) (space : post.fresh < 2^w) :
    PreparedReportInput pub m cs q description := by
  have frame := alloc.frameBefore
  have banksBelow := alloc.bankBefore
  have before := alloc.preBefore
  have own := alloc.owned_le
  have low : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have high : post.start ≤ post.fresh := by
    simp only [AfterTasks.fresh,AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,
      AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have head : l.headers+6*cs.length ≤ pre.limit := by
    rw [alloc.headers,BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]
    omega
  exact ⟨fp,alloc.initial ▸ rfl,seeded,by omega,by omega,by omega,raw,
    fun a => alloc.cellInputs_tape w description (readings m) data site ctl privateEnd width coords space a 0⟩

private theorem cell_bitWrite {l : ReportLayout} (cs : List (ReportCell l)) (c : ReportCell l)
    (hc : c∈cs) (q : ReportCursor) :
    ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩ ∈ cellWrites cs q := by
  induction cs generalizing q with
  | nil => simp at hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | tail
    · simp [cellWrites,ReportCell.writes,ReportCell.finalWrites]
    · exact List.mem_append_right _ (ih tail (d.after q))

variable (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w)

include alloc

/-- For every decoded owned cell, the returned memory supplies its actual count digits
and per-copy use flags to the private checker at the assigned physical addresses. -/
theorem reportReturnEquiv_cellBits (tape : ReportTape cs) :
    let mt := (reportReturnEquiv seed mac s tape).val.2.2
    ∀ c ∈ cellsOfTape cs tape,
      (∀ g j, (mt (c.external+c.supplied+g.val*l.countWidth+j.val)).val=(c.counts g j).toNat) ∧
      useBitsAt (readings mt) (c.external+c.supplied+l.gadgets*l.countWidth) c.bundles := by
  have image := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [prepareWrites_image] at image
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  dsimp only
  intro c hc
  apply c.readBits (readings (reportReturnEquiv seed mac s tape).val.2.2)
  unfold literalBitsAt
  rw [image]
  exact writes_readback _ _ assigned.prepareWrites_pairwise _
    (List.mem_append_left _ (cell_bitWrite _ c hc q))

/-- The same returned memory supplies the consecutive five-word descriptor array,
its indirect count and use operands, and the addressed literals consumed by tallying. -/
theorem reportReturnEquiv_supplied (tape : ReportTape cs)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (zero : (m l.zeroAddr).val=0) (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w) :
    let mt := (reportReturnEquiv seed mac s tape).val.2.2
    let rows := cellsOfTape cs tape
    DiagonalTallyMaterialize.supplied mt (cellEnd rows q) q.descriptors (cellOperands rows q) := by
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  apply assigned.supplied _ _ (reportReturnEquiv_spec seed mac s tape).2.2 zeroLo zeroHi zero wpos dim width
  intro c hc b hb p hp
  obtain ⟨d,hd,j,rfl⟩ := from_cells _ cs 0 hc
  obtain ⟨t,ht,k,rfl⟩ := from_bundles _ d.bundles _ hb
  exact source d hd t ht p hp

omit alloc in
private theorem tapeOriginal (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    originalFields (tapeBundles a p bs)=originalFields bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,originalFields,List.map_cons,List.sum_cons]
    exact congrArg (fun n => 1+b.positions.length+n) (ih _)

omit alloc in
/-- A single clock, computed from the original owner metadata before any guesses,
bounds every report return. It charges the actual expanded marked occurrences. -/
theorem reportReturnEquiv_clock (tape : ReportTape cs) :
    traceCost (reportReturnEquiv seed mac s tape).val.1 ≤
      54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
        129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  have clock := (reportReturnEquiv_weight_cost seed mac s tape).2
  let a := fun i => if h : i < (reportBits cs).length then tape ⟨i,h⟩ else false
  change traceCost _ ≤ 54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*(tapeCells a 0 cs).length+
    129*teamOriginal (tapeCells a 0 cs)*(l.fieldWidth+1)+131*teamWeighted (tapeCells a 0 cs) at clock
  simpa only [tapeCells_length,teamOriginal,teamWeighted,
    tape_map a (fun c => originalFields c.bundles) (fun c j => tapeOriginal _ _ _) cs 0,
    tape_map a (fun c => weightedCopies c.bundles)
      (fun c j => by simp [ReportCell.withTape,weightedCopies]) cs 0] using clock

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySignedMetadata

/-! # The signed packet's original pointer word on the real native placement

The emitted field uses the original entry's true retained site to select its
receive-bank address. The same absolute word is available in the placement and
receive directory, and as the pointer in the joint processor's received literal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing CellAddressCircuit CellAddresses CellSparse CellSparse.Packet RoutingISA
open ParseBatchSort VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0435 (count_room)

variable {D J a m n C d k w A : ℕ} {P σ Orig : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (F : Fields a m n C d k w σ) (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (boxes : Fin a → List (Source.Box Orig)) (entry : Fin J → Fin a) (host : Fin J → N.Site) (sites : ∀ i, entry i=siteID (host i))
variable (live : Fin A → P) (head origin arena stride gap desc : ℕ) (before placed mem : ℕ → ℕ) (g digits : ℕ)
local notation "place" => RoutingOutputs.privateLayout head origin m C J desc gap

include physical code fit sites in
/-- Direct equality of the emitted signed field and the subsequent pair of
native placement and receive-bank reads at frame offsets 64 and 72. -/
theorem pointer_native (geo : RoutingOutputs.Image F (siteID ∘ host) (portID ∘ live) x origin before)
    (placedImage : (place).Image before J placed) (placedFit : (place).Fits w before)
    (j : Fin J) (ptr : mem (head+64)=(place).raw)
    (row : Directory.ISA.placement mem (place).raw j=Directory.ISA.placement placed (place).raw j)
    (receive : mem (mem (head+72)+2*(cell (host j)).val+1)=arena+stride*(cell (host j)).val)
    (address : opaqueFrameSlot mem head j < 2^w) :
    value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (.inr j,b)) =
      opaqueFrameSlot mem head j := by
  simp only [pointer_bits]
  exact OpaqueSlots.fromBank_runtime F N cell aux siteID edgeID portID physical code fit entry host sites
    live head origin arena stride gap desc before placed mem boxes geo placedImage placedFit j ptr row receive address

include physical code fit sites in
/-- The actual signed field equals the address used by the transmission of
the original joint-processor literal, using the genuine exported placement
owner and supplied count before transmission begins. -/
theorem pointer_opaque (geo : RoutingOutputs.Image F (siteID ∘ host) (portID ∘ live) x origin before)
    (placedFit : (place).Fits w before) (j : Fin J)
    (address : opaquePointer (fun c => arena+c*stride) (fun c => before ((place).supplied+c))
      ((place).owner before) gap desc j < 2^w) :
    value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (.inr j,b)) =
      opaquePointer (fun c => arena+c*stride) (fun c => before ((place).supplied+c))
        ((place).owner before) gap desc j := by
  have src := geo.placed N cell aux siteID edgeID portID F physical code fit host live origin before
  have own (i : Fin J) : (place).owner before i.val=(cell (host i)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm i.val 2]
      using congrArg Prod.fst (src.1 i)
  have supply (c : Fin C) : before ((place).supplied+c.val) = suppliedSize N cell c := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.supplied,RoutingOutputs.bases,Nat.mul_comm 2 m]
      using src.2.1 c
  have totals (c : Fin C) : (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w := by
    have bound := count_room place placedFit J le_rfl c.val
    simp only [PrivatePlacement.prefixCounts,← Fin.sum_univ_eq_sum_range] at bound
    simpa only [own,Fin.val_inj,show (place).desc=desc from rfl] using bound
  have hd : desc < 2^w := (Nat.le_add_left _ _).trans_lt (placedFit.values j.val j.isLt).2
  simp only [opaquePointer,own,supply,Nat.mul_comm _ stride] at address ⊢
  simp only [pointer_bits]
  exact OpaqueSlots.fromBank_live F N cell aux siteID edgeID portID physical fit boxes entry host sites
    ((place).owner before) own arena stride gap desc hd totals j address

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeRootProduct

/-! # The positive common-tag branch on the actual physical signed processor input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open BorderVNP.Cube BorderVNP.Cube.Tally CellMacro.Generator
open scoped BigOperators Classical

variable {dim box lanes selectors symbols R r w a d : ℕ}
variable (physical : Program) (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)

/-- On a common positive exterior tag, the fully initialized signed processor reduces at its
true remaining clock to the product of actual packed cell weights and the staged residue value.
The continuation has the copied common header, both live pin and reference banks, and all
81 extended words available for certifying its actual directory and phase charges. -/
theorem jointPacket_signed_productWith (link n e : ℕ) (fit : fitsWith physical 64 32 r w a R link n e)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : ℕ) (pub : Arg → Word w) (s : Bank w) (A : AdviceLayout)
    (gen : Fragment IO) (limit burst : ℕ) (hn : 1 ≤ n) (cap : TeamScales.width n (1/2) ≤ burst) :
    let P := (signedProgram id).program
    let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (signedProgram id) pub mac s F) limit burst (n^25)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r 32 64 w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 → jointBudget A.count w + f.readTicks+2 ≤ limit →
    f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks+2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        (∀ i : Fin 31, booted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      ∀ {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n mac) b mb)
        (window : SignedStageWindow id pub mac gen n b mb pins used limit),
        letI (i : Fin k → Bool) := @Fintype.ofFinite (SignedPreps id pub mac gen n b mb pins i)
          (window.preparationFinite id pub mac gen n b mb pins i)
        ∀ (C : ∀ i (prep : SignedPreps id pub mac gen n b mb pins i), GeneratedCells gen n pub prep.val.2.2),
        (pub 0).val+15 < 2^w →
        (∀ i (prep : SignedPreps id pub mac gen n b mb pins i), let frame := CellDispatch.Frame.ofMemory pub prep.val.2.2
          frame.base+3*frame.count ≤ 2^w) →
        value = ∑ i : Fin k → Bool, ∑ prep : SignedPreps id pub mac gen n b mb pins i,
          pathWeight prep.val.1 * ((C i prep).product * tallyValue pub (install gen n mac)
            (cellBank pub (install gen n mac) prep.val.2.1 prep.val.2.2) prep.val.2.2 signedOccurrences
            signedOccurrences_deterministic) := by
  intro P mac G L F f p initial value scalar physicalRoom advice extended offset count star tag time good
  have result := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A (signedBody id) (signedBody_withoutAccept id) limit burst (n^25) scalar physicalRoom advice
    extended offset count star tag time
  obtain ⟨used,b,mb,spent,input,frame,copy,boot,valueEq⟩ := result.2 good
  refine ⟨used,b,mb,spent,input,frame,copy,boot,?_⟩
  intro k pins window C hf room
  have macEq : mac = install gen n mac := siteLibrary_installed gen n
  apply valueEq.trans
  conv_lhs => arg 3; rw [macEq]
  exact signedBody_bounded_product id pub mac gen n b mb pins window hn burst cap hf room C

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end
