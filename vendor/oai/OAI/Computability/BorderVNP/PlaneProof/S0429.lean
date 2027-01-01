module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0423
public import OAI.Computability.BorderVNP.PlaneProof.S0421B
public import OAI.Computability.BorderVNP.PlaneProof.S0409
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0149
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0276

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsCell

/-! # Persistence of the true grouped headers and opaque sites across owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA Packing.BottomReports

/-- The per-cell read controls installed in the original frame-92 directory. -/
structure ReportLayout.ScannerControls (l : ReportLayout) (m : ℕ → ℕ) : Prop where
  supplement : m (l.control+12)=l.supplement
  stride : m (l.control+13)=l.supplementStride
  counters : m (l.control+14)=l.counters
  widths : m (l.control+7)=l.tailWidths

/-- Original grouped six-word rows and the literal one-copy private strings. -/
structure ReportCell.Received {l : ReportLayout} (c : ReportCell l) (w description : ℕ) (m : ℕ → ℕ) : Prop where
  headers : CellPacket.WordsAt m (l.bundleTable+6*c.first) (c.bundles.flatMap fun b => b.header.words)
  sites : ∀ b ∈ c.bundles, b.delivered l description m ∧ b.SiteRoom l w description

/-- Bounds on an individual global cell's actual private assignment and public arenas.
All these refer to the static input, before traversing any owned cell. -/
structure ReportCell.ScanRoom {l : ReportLayout} (c : ReportCell l) (w description packed : ℕ) : Prop where
  bundleEnd : l.bundleTable+6*(c.first+c.bundles.length)<2^w
  external : c.external+c.supplied+c.tailWidth<2^w
  privateWires : c.privateWires+c.supplied+c.tailWidth<2^w
  supplement : l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ packed
  counterEnd : l.counters+2*c.number+1 < 2^w
  widthEnd : l.tailWidths+c.number < 2^w
  sites : ∀ b ∈ c.bundles, b.header.siteSlot+description ≤ packed

/-- Terminal cursors in the three global scratch streams. -/
structure CellScanRoom {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (w : ℕ) : Prop where
  packed : (cs.foldl (fun a c => c.after a) q).packed < q.refs
  refs : (cs.foldl (fun a c => c.after a) q).refs < q.descriptors
  descriptors : (cs.foldl (fun a c => c.after a) q).descriptors < 2^w
  prior : (cs.foldl (fun a c => c.after a) q).prior < 2^w

private theorem private_fold (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).privateUse=q.privateUse+weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih => simp [ih,LocalReportCursor.advance,weightedCopies,Nat.add_assoc]

private theorem rows_fold_le (bs : List ReportBundle) (q : LocalReportCursor) (h : q.previousRows ≤ q.supplement) :
    (bs.foldl LocalReportCursor.advance q).previousRows ≤ (bs.foldl LocalReportCursor.advance q).supplement := by
  induction bs generalizing q with
  | nil => exact h
  | cons b bs ih => exact ih (q.advance b) (by simp only [LocalReportCursor.advance]; omega)

/-- Every native scanner input at its actual chronological memory image is determined by
the original owned rows, grouped bundle headers, private receipts and address reservations. -/
theorem cellInputs_of_received {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (w description p : ℕ) (original m : ℕ → ℕ) (live : ℕ → Prop)
    (read : ∀ a, live a → m a=original a) (clear : ReportReadsClear live (cellWrites cs q))
    (headers : CellPacket.WordsAt original p (cs.flatMap ReportCell.headerWords))
    (headerLive : ∀ i < 6*cs.length, live (p+i))
    (received : ∀ c ∈ cs, c.Received w description original)
    (sourceLive : ∀ c ∈ cs, (∀ i < 6*c.bundles.length, live (l.bundleTable+6*c.first+i)) ∧
      ∀ b ∈ c.bundles, ∀ j : Fin description, live (b.header.siteSlot+j.val))
    (controls : l.ScannerControls original) (ctlLive : ∀ j < 28, live (l.control+j))
    (controlEnd : l.control+27<2^w) (belowCounters : l.control+27<l.counters)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (headEnd : p+6*cs.length<2^w) (cellRoom : ∀ c ∈ cs, c.ScanRoom w description q.packed)
    (room : CellScanRoom cs q w) : cellInputs w description cs q p m := by
  induction cs generalizing q p m with
  | nil => trivial
  | cons c cs ih =>
    let e := cs.foldl (fun a c => c.after a) (c.after q)
    obtain ⟨ep,er,ed,en⟩ := room
    change e.packed < q.refs at ep
    change e.refs < q.descriptors at er
    change e.descriptors < 2^w at ed
    change e.prior < 2^w at en
    obtain ⟨dp,dr,dd⟩ := cell_after_fields c q
    obtain ⟨tep,ter,ted⟩ := cells_fold_fields cs (c.after q)
    have ten := cellOperands_count cs (c.after q)
    change e.packed=_ at tep
    change e.refs=_ at ter
    change e.descriptors=_ at ted
    change e.prior=_ at ten
    have cn : (c.after q).prior=q.prior+l.gadgets+weightedCopies c.bundles := by
      simp [c.after_prior,ReportCell.operands,bundleOperands_length,ReportCell.countFrame,Nat.add_assoc]
    have hlocal := c.global_end q
    have hpack := congrArg ReportCursor.packed hlocal
    have href := congrArg ReportCursor.refs hlocal
    have hdesc := congrArg ReportCursor.descriptors hlocal
    have hprior := congrArg ReportCursor.prior hlocal
    obtain ⟨_,_,_,hsupp⟩ := bundle_fold_fields c.bundles (c.localStart q)
    change (c.localEnd q).supplement=l.supplement+c.number*l.supplementStride+supplementWords c.bundles at hsupp
    have hprivate := private_fold c.bundles (c.localStart q)
    change (c.localEnd q).privateUse=c.privateWires+c.supplied+l.gadgets*l.countWidth+weightedCopies c.bundles at hprivate
    have hrows := rows_fold_le c.bundles (c.localStart q) (Nat.zero_le _)
    change (c.localEnd q).previousRows ≤ (c.localEnd q).supplement at hrows
    have ext := c.external_end q
    have tail : c.tailWidth=l.gadgets*l.countWidth+weightedCopies c.bundles := rfl
    have g := cellRoom c List.mem_cons_self
    obtain ⟨bh,ex,pr,sup,ce,we,raw⟩ := g
    obtain ⟨rows,sites⟩ := received c List.mem_cons_self
    obtain ⟨bhLive,rawLive⟩ := sourceLive c List.mem_cons_self
    simp only [List.flatMap_cons] at headers
    simp only [List.length_cons,Nat.mul_succ] at headEnd headerLive
    have hc := clear.sublist (ss := c.writes q) (fun _ h => List.mem_append_left _ h)
    have hprefix := hc.sublist (ss := operandWrites (c.countFrame q) .count ++
        bundleWrites l c.bundles (c.localStart q)) (fun _ h => List.mem_append_left _ h)
    have hcount := hprefix.sublist (ss := operandWrites (c.countFrame q) .count)
      (fun _ h => List.mem_append_left _ h)
    have countRead (a : ℕ) (ha : live a) : (c.countFrame q).image .count m a=original a := by
      rw [operandWrites_image,hcount.read _ ha,read a ha]
    have prefixRead (j : ℕ) (hj : j<28) : c.prefixImage q m (l.control+j)=original (l.control+j) := by
      rw [ReportCell.prefixImage,bundleWrites_image,operandWrites_image]
      rw [← show ∀ x y, applyWrites m (x ++ y)=applyWrites (applyWrites m x) y from
        fun x y => by simp [applyWrites,List.foldl_append]]
      rw [hprefix.read _ (ctlLive j hj),read _ (ctlLive j hj)]
    refine ⟨⟨?_,?_⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_⟩
      · intro i
        rw [read _ (headerLive i.val (by have h : i.val<6 := i.isLt; omega))]
        exact headers.left i
      · unfold ReportCell.headerFits
        omega
      · rw [read _ (ctlLive 12 (by decide)),read _ (ctlLive 13 (by decide))]
        exact ⟨controls.supplement,controls.stride⟩
      · constructor
        all_goals try simp only [ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,
          DiagonalTallyOperandArray.Frame.nrows,Nat.mul_zero,Nat.add_zero]
        all_goals omega
      · apply bundleInputs_of_received w l description c.bundles (c.localStart q) _ original _ live countRead
          (hprefix.sublist (fun _ h => List.mem_append_right _ h)) rows bhLive
          (fun b hb => ⟨(sites b hb).1,(sites b hb).2,raw b hb,rawLive b hb⟩) width coords (by omega)
        constructor
        · change (c.localEnd q).packed < q.refs+l.gadgets*l.countWidth
          omega
        · change (c.localEnd q).refs < q.descriptors+5*l.gadgets
          omega
        · change (c.localEnd q).descriptors < 2^w
          omega
        · change (c.localEnd q).prior < 2^w
          omega
        · change (c.localEnd q).external < 2^w
          omega
        · change (c.localEnd q).privateUse < 2^w
          omega
        · change (c.localEnd q).supplement ≤ q.packed
          omega
        · change (c.localEnd q).previousRows < 2^w
          omega
    · refine ⟨(prefixRead 14 (by decide)).trans controls.counters,(prefixRead 7 (by decide)).trans controls.widths,
        by omega,ce,we,by omega,by omega,by omega,by omega⟩
    · apply ih (c.after q) (p+6) (c.image q m)
      · intro a ha
        rw [c.writes_image,hc.read _ ha,read _ ha]
      · exact clear.sublist (fun _ h => List.mem_append_right _ h)
      · exact headers.right
      · intro i hi
        simpa only [Nat.add_assoc] using headerLive (6+i) (by omega)
      · exact fun d hd => received d (.tail _ hd)
      · exact fun d hd => sourceLive d (.tail _ hd)
      · omega
      · intro d hd
        obtain ⟨bh',ex',pr',su',ce',we',raw'⟩ := cellRoom d (.tail _ hd)
        exact ⟨bh',ex',pr',by omega,ce',we',fun b hb => (raw' b hb).trans (by omega)⟩
      · exact ⟨by change e.packed < (c.after q).refs; omega,by change e.refs < (c.after q).descriptors; omega,ed,en⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankCompiledScalars

/-! # Terminal scalar fields on the selected physical machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing Inherited PublicCapacity EnrichedOuter
  PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w)

/-- Every active epoch of the selected processor obtains its measurement from
the original installed normalized node and its actual input tuple. -/
theorem Compiled.machine_measures (t : ℕ) (ht : t<T) : (C.machine t ht).Measures :=
  fun i c => ((C.atLevel t ht).program.installed i c).measure

variable (leaf : P ↪ Fin np) (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (bottom : Admissible
      (Boundary.Good (S := S) (start := start) (bits := bits) (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)

/-- Raw local fields of the terminal private program using the selected machine's
native site, cable, and port numbering. The tile and scalar caps at the bottom
are the sole data-dependent premises. -/
theorem Compiled.terminalPrivatePrograms_localScalars (hm : 0 < m) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, (base v).program.ScalarBound U₀)
    (q : (packHistory bottom C.machine.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q v).program.ScalarBound
      (max U₀ (coeff*(L+1))) :=
  C.machine.terminalPrivatePrograms_localScalars (C.privateSiteRows leaf seeds) number bottom base hm C.machine_measures
    B U₀ hcap hbase q v

/-- The extent-sensitive finite-grid bottom invariant also gives the same terminal
word bound on the actual selected machine. -/
theorem Compiled.terminalPrivatePrograms_localScalars_of_extent (hm : 0 < m) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size)))
    (q : (packHistory bottom C.machine.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q v).program.ScalarBound
      (max U₀ (coeff*(L+1))) :=
  C.machine.terminalPrivatePrograms_localScalars_of_extent (C.privateSiteRows leaf seeds) number bottom base hm C.machine_measures
    B U₀ hcap hbase q v

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterWriterSources

/-! # The shared row writer reads the declaration and owners of the actual group schedule

Between the native weight schedule and the shared writer, the signed evaluator
fills cell-bank records, the label-pair classification directory and data
delivery rows. Those writes leave the earlier owner words and the complete
dense declared table intact. The data writer additionally publishes its row
count in the primary frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.CubeLengths RoutingISA.Transmission BorderVNP.Cube
open BorderVNP.Cube.Physical

variable {n blocks K h w R : ℕ}

private theorem public_image_word (ar : CubeArena.Layout) (original : ℕ → ℕ) (pub : Arg → Word w)
    (cells : CellBanks.Layout) (pairs : PairDirectory.Layout) (data : DataWriter.Layout) (afterCells afterPairs : Memory w)
    (storedCells : readings afterCells = cells.written original cells.cells)
    (storedPairs : PairDirectory.Image pairs (readings afterCells) pairs.count (readings afterPairs))
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) (rows : data.output = ar.records)
    (j : ℕ) (low : j < ar.pairDirectory) (other : j ≠ (pub 0).val+13) :
    readings (DataWriter.publish data pub afterPairs) j = original j := by
  have hostAfter : ar.pairDirectory ≤ ar.hostDirectory := Nat.le_add_right _ _
  have rowsAfter : ar.hostDirectory ≤ ar.records := Nat.le_add_right _ _
  have cc := cells.written_outside original cells.cells j (Or.inl (cellDir ▸ low.trans_le hostAfter))
  have pp := storedPairs.outside j (Or.inl (pairDir ▸ low))
  have dd : DataWriter.publish data pub afterPairs j = afterPairs j := by
    unfold DataWriter.publish
    rw [Function.update_of_ne other]
    exact Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (rows ▸ (low.trans_le hostAfter).trans_le rowsAfter))
  exact (congrArg Fin.val dd).trans (pp.trans ((congrFun storedCells j).trans cc))

/-- The post-schedule source table and owner words actually survive the three public
writer stages preceding the shared writer. The finite storage bounds come from
the same concrete arena as the native scanner. -/
theorem SymbolFrame.after_public_writers (ar : CubeArena.Layout) (g : SharedRows.Layout)
    (decl : LengthDeclaration n ar.header.d) (owners : Fin ar.header.d → Fin (R+1))
    (original : ℕ → ℕ) (symbols : SymbolFrame g original blocks K h decl owners)
    (pub : Arg → Word w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (data : DataWriter.Layout) (afterCells afterPairs : Memory w)
    (storedCells : readings afterCells = cells.written original cells.cells)
    (storedPairs : PairDirectory.Image pairs (readings afterCells) pairs.count (readings afterPairs))
    (dimensions : ar.header.a = n+1)
    (claim : g.lengths = ar.header.header+13+ar.header.entries) (ownerDir : g.owners = ar.ownerBase)
    (frame : readings pub 0+112 ≤ ar.header.header)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory)
    (rows : data.output = ar.records) :
    SymbolFrame g (readings (DataWriter.publish data pub afterPairs)) blocks K h decl owners := by
  have claimEnd : g.lengths+ar.header.d*ar.header.d*(n+1) ≤ ar.header.packetBase := by
    simp only [claim,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,dimensions]
    omega
  have headerBefore : ar.header.header+13 ≤ ar.header.packetBase := by
    unfold CubeHeaderInstall.Inputs.packetBase; omega
  have packetHigh : ar.header.packetBase ≤ ar.packetEnd := Nat.le_add_right _ _
  have vertexHigh : ar.vertexBase ≤ ar.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := ar.separated
  obtain ⟨powers,ownersHigh,_⟩ := ar.source_order
  have pairAfter : ar.ownerBase+ar.header.d = ar.pairDirectory := rfl
  have preserve (j : ℕ) (hj : (g.lengths ≤ j ∧ j < g.lengths+ar.header.d*ar.header.d*(n+1)) ∨
      (g.owners ≤ j ∧ j < g.owners+ar.header.d)) :
      readings (DataWriter.publish data pub afterPairs) j = original j := by
    have safeWord : (pub 0).val+13 < j ∧ j < ar.pairDirectory := by
      change (pub 0).val+112 ≤ _ at frame
      rcases hj with ⟨lo,hi⟩ | ⟨lo,hi⟩
      · rw [claim] at lo; omega
      · rw [ownerDir] at lo hi; omega
    exact public_image_word ar original pub cells pairs data afterCells afterPairs storedCells storedPairs
      cellDir pairDir rows j safeWord.2 (Ne.symm safeWord.1.ne)
  refine ⟨⟨symbols.groups,symbols.axes,symbols.axis,?_,symbols.selectors⟩,?_⟩
  · intro x y i
    let k := entryOrder ar.header.d (n+1) ((x,y),i)
    have cap : k.val < ar.header.d*ar.header.d*(n+1) := k.isLt
    exact (preserve _ (Or.inl ⟨Nat.le_add_right _ k.val,Nat.add_lt_add_left cap _⟩)).trans (symbols.stored x y i)
  · intro x
    exact (preserve _ (Or.inr ⟨Nat.le_add_right _ x.val,Nat.add_lt_add_left x.isLt _⟩)).trans (symbols.owners x)

/-- Read the symbol frame directly from the return of the data writer in any actual
execution of all three public stages. The proof obtains their memory images from
native runs and determinism, without assuming a formula for an intermediate RAM. -/
theorem SymbolFrame.at_shared_writer (ar : CubeArena.Layout) (g : SharedRows.Layout)
    (decl : LengthDeclaration n ar.header.d) (owners : Fin ar.header.d → Fin (R+1))
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (cells : CellBanks.Layout)
    (pairs : PairDirectory.Layout) {r₀ r₁ r₂ r₃ : Bank w} {m₀ m₁ m₂ m₃ : Memory w} {e₁ e₂ e₃}
    (symbols : SymbolFrame g (readings m₀) blocks K h decl owners)
    (cellRun : Runs pub mac CellBanks.install r₀ m₀ e₁ r₁ m₁)
    (pairRun : Runs pub mac PairDirectory.directory r₁ m₁ e₂ r₂ m₂)
    (dataRun : Runs pub mac DataWriter.program r₂ m₂ e₃ r₃ m₃)
    (cellFrame : readings pub 0 = cells.frame) (cellFields : cells.Fields (readings m₀)) (cellFit : cells.Fits w)
    (pairFrame : (pub 0).val = pairs.frame) (pairFields : pairs.Fields (readings m₁)) (pairFit : pairs.Fits w)
    (dimensions : ar.header.a = n+1)
    (claim : g.lengths = ar.header.header+13+ar.header.entries) (ownerDir : g.owners = ar.ownerBase)
    (frame : readings pub 0+112 ≤ ar.header.header)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    (pub 0).val+72 < 2^w → 0 < data.pins.teams → data.pins.stride < 2^w →
      data.output+data.count*7 < 2^w → DataWriter.Separate data (readings m₂) →
      (∀ i < data.count, DataWriter.RowFits w data (readings m₂) i) → data.output = ar.records →
      SymbolFrame g (readings m₃) blocks K h decl owners := by
  intro data field72 teams stride room separate fits rows
  have c := ((CellBanks.install_run pub mac cells r₀ m₀ cellFrame cellFields cellFit).asTest (by decide)).sound cellRun
  have p := ((PairDirectory.run_directory pub mac pairs r₁ m₁ pairFit pairFrame pairFields).asTest (by decide)).sound pairRun
  obtain ⟨_,_,rd,_⟩ := DataWriter.program_runs pub mac r₂ m₂ field72 teams stride room separate fits
  have last := (dataRun.unique_of_deterministic (by decide) rd).2.2
  rw [last]
  exact symbols.after_public_writers ar g decl owners _ pub cells pairs data m₁ m₂ c.2 p.2.image dimensions
    claim ownerDir frame cellDir pairDir rows

/-- All three actual public writer returns preserve every earlier word other than the
frame count. This includes the cube installer pointers and all native scanner operands,
independently of the declaration or selectors they encode. -/
theorem public_writer_word (ar : CubeArena.Layout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (cells : CellBanks.Layout) (pairs : PairDirectory.Layout) {r₀ r₁ r₂ r₃ : Bank w}
    {m₀ m₁ m₂ m₃ : Memory w} {e₁ e₂ e₃}
    (cellRun : Runs pub mac CellBanks.install r₀ m₀ e₁ r₁ m₁)
    (pairRun : Runs pub mac PairDirectory.directory r₁ m₁ e₂ r₂ m₂)
    (dataRun : Runs pub mac DataWriter.program r₂ m₂ e₃ r₃ m₃)
    (cellFrame : readings pub 0 = cells.frame) (cellFields : cells.Fields (readings m₀)) (cellFit : cells.Fits w)
    (pairFrame : (pub 0).val = pairs.frame) (pairFields : pairs.Fields (readings m₁)) (pairFit : pairs.Fits w)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    (pub 0).val+72 < 2^w → 0 < data.pins.teams → data.pins.stride < 2^w →
      data.output+data.count*7 < 2^w → DataWriter.Separate data (readings m₂) →
      (∀ i < data.count, DataWriter.RowFits w data (readings m₂) i) → data.output = ar.records →
      ∀ j < ar.pairDirectory, j ≠ (pub 0).val+13 → m₃ j = m₀ j := by
  intro data field72 teams stride room separate fits rows j low other
  have c := ((CellBanks.install_run pub mac cells r₀ m₀ cellFrame cellFields cellFit).asTest (by decide)).sound cellRun
  have p := ((PairDirectory.run_directory pub mac pairs r₁ m₁ pairFit pairFrame pairFields).asTest (by decide)).sound pairRun
  obtain ⟨_,_,rd,_⟩ := DataWriter.program_runs pub mac r₂ m₂ field72 teams stride room separate fits
  rw [(dataRun.unique_of_deterministic (by decide) rd).2.2]
  exact Fin.ext (public_image_word ar _ pub cells pairs data m₁ m₂ c.2 p.2.image cellDir pairDir rows j low other)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionInventory

/-! # Static scanner inputs survive the actual shared writer, scheduler, and transmission

The immutable frame, declaration, powers and owner words lie before the
transmission records. The public scheduler writes beyond the records, and
the actual delivery histories preserve every low address up to the read extent.
The shared emitter changes one low word, publishing the count at frame 13.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.TeamRowSources

/-- Every static word of the row scanner outside the directed pair buffers precedes
the public routing records. This includes all claims, header fields, owner words and powers. -/
theorem Layout.scanner_before_pair_directory (ar : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ source (ar.scanner frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    j < ar.pairDirectory := by
  have decl : ar.header.header+13+2*(ar.header.d*ar.header.d*(ar.n+1))+(ar.n+1) = ar.header.packetBase := by
    simp [CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,axes]
  have high : ar.header.packetBase ≤ ar.packetEnd := Nat.le_add_right _ _
  have vert : ar.vertexBase ≤ ar.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := ar.separated
  obtain ⟨powers,owners,_⟩ := ar.source_order
  have recordsHigh : ar.ownerBase+ar.header.d = ar.pairDirectory := rfl
  simp only [source,scanner,Set.mem_union,Set.mem_Ico] at hj
  rcases hj with ((claim|owner)|(((prim|head)|power)|view))
  all_goals first | exact False.elim (staticWord view) | rcases ‹_ ∧ _› with ⟨lo,hi⟩; omega

/-- In particular all static scanner words precede the seven-word routing table. -/
theorem Layout.scanner_before_records (ar : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ source (ar.scanner frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    j < ar.records := (ar.scanner_before_pair_directory frame team axis selectors frameLow axes hj staticWord).trans_le
      ((show ar.pairDirectory ≤ ar.hostDirectory from Nat.le_add_right ..).trans (Nat.le_add_right ..))

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
  {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

/-- The shared writer's poststate is preserved at each address below the routing
records all the way through the real per-team return. The region includes the
published row count and every immutable scanner input other than the delivered views. -/
theorem ReturnedDelivery.returned_before_records (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (x : ℕ) (low : x < ar.records) :
    readings (H u).history.val.2.2 x = f.before u x := by
  have before (a : TableArray) (kind : a = .widths ∨ a = .ordinals ∨ a = .offsets ∨ a = .used) :
      x < f.table.base a := by
    rcases kind with rfl | rfl | rfl | rfl <;> rw [table] <;>
      simp only [CubeArena.Layout.table,TableLayout.reserve,TableLayout.base] <;> omega
  have outside (a : TableArray) (kind : a = .widths ∨ a = .ordinals ∨ a = .offsets ∨ a = .used) :
      ¬ f.table.contains a x := fun inside => (Nat.not_le_of_gt (before a kind)) inside.1
  have init := (f.image u).outside x (outside _ (Or.inl rfl)) (outside _ (Or.inr (Or.inl rfl)))
    (outside _ (Or.inr (Or.inr (Or.inl rfl)))) (outside _ (Or.inr (Or.inr (Or.inr rfl))))
  have xo : x < f.table.ordinals := before .ordinals (Or.inr (Or.inl rfl))
  have extent : x < f.table.readExtent (pins u) :=
    xo.trans_le ((Nat.le_add_right _ _).trans (f.table.readExtent_bounds _).1)
  have kept := (f.placed u).before_low (i := (H u).count) le_rfl extent
  rw [(H u).output]
  exact (congrArg Fin.val kept).trans init

/-- Every low field except the emitter's count is preserved from immediately
before the shared writer to the actual returned team memory. -/
theorem SharedWriters.returned_static (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (x : ℕ) (low : x < ar.records) (other : x ≠ g.frame+13) :
    readings (H u).history.val.2.2 x = src u x := by
  have records : g.records = ar.records := writer.records.symm.trans (congrArg TableLayout.records table)
  have below : x < g.address g.dataCount := by unfold SharedRows.Layout.address; rw [records]; omega
  exact (f.returned_before_records ar frame count table u x low).trans
    ((writer.emitted u).outside x other (Or.inl below))

/-- The low field changed by the shared emitter contains its actual full row count
at the end of transmission. -/
theorem SharedWriters.returned_count (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (low : g.frame+13 < ar.records) :
    readings (H u).history.val.2.2 (g.frame+13) = g.dataCount+g.groups.choose 2 :=
  (f.returned_before_records ar frame count table u _ low).trans (writer.emitted u).count

/-- The complete value of every immutable scanner input at transmission return:
the count is the actual emitted count, and every other static operand is exactly
the shared writer's input word. -/
theorem SharedWriters.returned_scanner_static (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (count team axis selectors : ℕ) (table : f.table = ar.table g.frame count)
    (u : Fin (R+1)) (frameLow : g.frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ TeamRowSources.source (ar.scanner g.frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    readings (H u).history.val.2.2 j = if j = g.frame+13 then g.dataCount+g.groups.choose 2 else src u j := by
  have before := ar.scanner_before_records _ team axis selectors frameLow axes hj staticWord
  by_cases eq : j = g.frame+13
  · subst j
    exact (writer.returned_count ar _ _ table u before).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right eq]
    exact writer.returned_static ar _ _ table u _ before eq

end TeamContraction

end BorderVNP
end Computability
end OAI

end
