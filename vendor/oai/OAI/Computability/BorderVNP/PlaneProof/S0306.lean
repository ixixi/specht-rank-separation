module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0295
public import OAI.Computability.BorderVNP.PlaneProof.S0237
public import OAI.Computability.BorderVNP.PlaneProof.S0294
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0215

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique

/-! # Unique returning native field-cell choices and scalar product

For every interior assignment, the returning typed validator has one genuine
private residual tape and one joint count report. The bit-major scalar burst
on this report returns exactly the product of all original local entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse CellMacro FieldDirectory RoutingISA RoutingISA.CompactMachine
open scoped Classical BigOperators
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0131 (idFacts)

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits) {F : Type*} [Fintype F]

/-- The charged clock of the actual typed private generator, decoder,
interpreter and burst load. -/
def FitsClock (D : Directory) (w n k : ℕ) (ext : List Bool) : Prop :=
  let ops := (withExternal ext (D.program k)).expand []
  2*(3*((CompactFrame.pack w (Packet.input D k ext)).length*w)+
    CompactPacket.generationCost 8 (Packet.bits D k) ext (D.program k) (CellPrivate.translateClock D k)+
    (2*(stream ops).length+1)+budget ops) ≤ n^25

/-- Actual membership of a prefixed returning choice tape in the fixed typed
cell macro, with the indicated terminal sign. -/
def Accepted {k : ℕ} (D : Directory) (w n : ℕ) (g : Fin k → Bool) (ext tail : List Bool) (sg : Bool) : Prop :=
  ((List.ofFn g).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈
    choices (CompactPacket.driver CellPrivate.translate 8 3) n (CompactFrame.pack w (Packet.input D k ext))

private theorem widths {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) :
    (directory N sites table copies w).ProfileWidths := by
  simp [Directory.ProfileWidths,directory,Copies.directory,Record.ProfileWidthOK]

/-- Check the actual count word for every scalar ID, across all copies. -/
def CorrectReport {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) (a : Fin copies → N.Assignment)
    (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : Prop :=
  countsValid (Copies.bank N a x (Copies.claimBits w c)) (Copies.directory N sites table copies w).reportedCounts
    ((Copies.ids N sites table a x).map fun j => (false,some j))

private theorem entry {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) =
      if CorrectReport N sites table a x c then 1 else 0 := by
  let D := Copies.directory N sites table copies w
  let b := Copies.bank N a x (Copies.claimBits w c)
  have hr : ∀ r ∈ D.records, r.Valid D.boxes b := by simp [D,Copies.directory,Record.Valid]
  rw [Directory.weight,Copies.observations]
  change (if (∀ r ∈ D.records, r.Valid D.boxes b) ∧ CorrectReport N sites table a x c then _ else 0) = _
  simp only [and_iff_right hr,(idFacts _).2,Bool.false_eq_true,ite_false]

/-- A complete per-report classification of the true physical native outcomes.
An aligned wire prefix and correct report have a single returning tape, with
positive sign. Every other prefix/report pair has no returning tape. -/
theorem classify {copies width w n : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin width → Bool)
    (hw : 0 < w) (time : FitsClock (directory N sites table copies width) w n (Copies.width N copies) (external x c)) :
    let D := directory N sites table copies width
    let g := guessedEquiv N copies (a,y)
    let ext := external x c
    if y = x ∧ CorrectReport N sites table a x c then
      ∃! p : List Bool × Bool, Accepted D w n g ext p.1 p.2 ∧ p.2 = false
    else ∀ tail sg, ¬ Accepted D w n g ext tail sg := by
  intro D g ext
  let T := Compact.assignmentTails D [] (List.ofFn g) ext
  have iffMem (p : List Bool × Bool) : Accepted D w n g ext p.1 p.2 ↔ p ∈ T :=
    Compact.typed_native_assignment D _ ext hw (widths N sites table) time g p.1 p.2
  have count := residual_card N sites table a y x c
  change (T.card : ℤ) = _ at count
  rw [entry] at count
  split
  · rename_i good
    rw [ite_eq_left good.1,ite_eq_left good.2] at count
    have one : T.card = 1 := by exact_mod_cast count
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
    have hmem : p ∈ T := hp ▸ Finset.mem_singleton_self _
    refine ⟨p,⟨(iffMem p).mpr hmem,residual_positive N sites table g x c p.1 p.2 hmem⟩,?_⟩
    intro u hu
    simpa only [hp,Finset.mem_singleton] using (iffMem u).mp hu.1
  · rename_i bad
    have empty : T = ∅ := by
      apply Finset.card_eq_zero.mp
      by_cases hy : y = x
      · rw [ite_eq_left hy,ite_eq_right (fun h => bad ⟨hy,h⟩)] at count
        exact_mod_cast count
      · rw [ite_eq_right hy] at count
        exact_mod_cast count
    intro tail sg ha
    have h := (iffMem (tail,sg)).mp ha
    simp [empty] at h

/-- For each fixed true wire assignment there is precisely one joint count
report and one genuine auxiliary native tape. The scalar macro reads the
same report bits and returns the original product on every actual fetched event. -/
theorem unique_native {copies width w n : ℕ} [Field F] (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (hw : 0 < w) (fits : copies*sites.length < 2^width)
    (time : ∀ c : Fin (Fintype.card F) → Fin width → Bool,
      FitsClock (directory N sites table copies width) w n (Copies.width N copies) (external x c)) :
    let D := directory N sites table copies width
    let g := guessedEquiv N copies (a,x)
    ∃! pair : (Fin (Fintype.card F) → Fin width → Bool) × List Bool,
      Accepted D w n g (external x pair.1) pair.2 false ∧
      ∀ (ev : TeamRAM.Event w) fuel, 2*((2*Fintype.card F+1)*width+2) ≤ fuel →
        ev.old = CompactFrame.pack w (reportBits pair.1) →
        ∀ z : F, FieldProcessor.returned (Burst.macroFor (Fintype.equivFin F).symm)
          (terminalOutput Burst.result) fuel ev = some z ↔
          ev.choices = [] ∧ z = ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod := by
  intro D g
  obtain ⟨c,hc,uc⟩ := unique_report_native N sites table a x hw fits
  have good : CorrectReport N sites table a x c := hc.1
  have cl := classify N sites table a x x c hw (time c)
  rw [ite_eq_left (And.intro rfl good)] at cl
  obtain ⟨⟨tail,sg⟩,ht,ut⟩ := cl
  obtain rfl : sg = false := ht.2
  refine ⟨(c,tail),⟨ht.1,hc.2⟩,?_⟩
  rintro ⟨c',tail'⟩ h
  have good' : CorrectReport N sites table a x c' := by
    by_contra hn
    have absent := classify N sites table a x x c' hw (time c')
    rw [ite_eq_right (fun hg => hn hg.2)] at absent
    exact absent tail' false h.1
  have ce : c' = c := uc c' ⟨good',h.2⟩
  subst c'
  exact congrArg (fun p : List Bool × Bool => (c,p.1)) (ut (tail',false) ⟨h.1,rfl⟩)

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalBottomExtraction

/-! # Extracting bottom-grid private choices from true staged physical cell vectors

Each original bottom copy keeps its independent fine-wire bits at the front of its
private slab. The final stage may place many such copies at one host site. Their
addresses use the actual source offset, copy ordinal and one-copy stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports
open scoped Classical

variable {D m siteMax n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} [DecidableEq Cell] (N : Network D P bits) (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin siteMax) (aux : N.Site → ℕ)

/-- Location of a bottom bundle inside the retained auxiliary bank of an actual final site. -/
structure BottomLocation (slab : Slab) (copies : ℕ) where
  /-- Final host of the inherited original site. -/
  site : N.Site
  /-- First bit of the packed original copies in the site's final staging bank. -/
  offset : ℕ
  /-- All copies fit the declared site-local interval. -/
  fits : offset + copies*slab.stride ≤ aux site

variable {slab : Slab} {copies : ℕ}

/-- Physical site-local address of the selected original copy and one-copy bit. -/
def BottomLocation.lane (p : BottomLocation N aux slab copies) (i : Fin copies) (j : Fin slab.stride) :
    Fin (aux p.site) :=
  ⟨p.offset+(finProdFinEquiv (i,j)).val,(Nat.add_lt_add_left (finProdFinEquiv (i,j)).isLt _).trans_le p.fits⟩

/-- Read a complete original bottom copy from its true site slot in the flat private
vector of its current host cell. -/
noncomputable def BottomLocation.read (p : BottomLocation N aux slab copies)
    (raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool) (i : Fin copies) : Fin slab.stride → Bool :=
  fun j => siteWords N cell (cell p.site) siteID aux
    (privateStaging N cell aux (cell p.site) (raw (cell p.site))) ⟨p.site,rfl⟩ (BottomLocation.lane N aux p i j)

variable {Team : Type*} {J : Type*} (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slabs : J → Slab) (mult : J → ℕ)

/-- The independent original within-cell wire choices in every bottom copy. -/
abbrev BottomChoices := (j : J) → Fin (mult j) → Fin (slabs j).guessed → Bool

variable (locations : ∀ _q : Routed (b := b) (s := s) owners, ∀ j, BottomLocation N aux (slabs j) (mult j))

/-- Decode every original fine-wire choice from the actual physical bank, independently
of any field values of the selected table entries. -/
noncomputable def extractBottom (q : Routed (b := b) (s := s) owners)
    (raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool) : BottomChoices slabs mult :=
  fun j i => (slabs j).extractGuess (BottomLocation.read N cell siteID aux (locations q j) raw i)

variable (expected : BottomChoices slabs mult → Routed (b := b) (s := s) owners → Expected N cell aux)

/-- The inherited stage retains the one-copy original completion at the true location.
Only the non-guess fields can depend on the supplied data, input pins and use flags. -/
def BottomImages : Prop :=
  ∀ z q j i (g : Fin (guessedSize N cell (cell (locations q j).site)) → Bool),
    ∃ supplied incoming use, ∀ k,
      expected z q (cell (locations q j).site) g ⟨(locations q j).site,rfl⟩ (BottomLocation.lane N aux (locations q j) i k) =
        (slabs j).complete (z j i) supplied incoming use k

omit [DecidableEq Cell] in
/-- The actual decoder is a left inverse for the staged choices of every bottom bundle.
The rest of the current site bank may contain additional inherited data. -/
theorem recover_bottom (images : BottomImages N cell aux owners slabs mult locations expected)
    (q : Routed (b := b) (s := s) owners) (z : BottomChoices slabs mult)
    (raw : Staged N cell siteID aux (expected z q)) :
    extractBottom N cell siteID aux owners slabs mult locations q raw.val = z := by
  funext j i
  let p := locations q j
  let g := privateWires N cell aux (cell p.site) (raw.val (cell p.site))
  obtain ⟨u,x,r,body⟩ := images z q j i g
  have atSite := raw.property (cell p.site)
  have read : BottomLocation.read N cell siteID aux p raw.val i = (slabs j).complete (z j i) u x r := by
    funext k
    exact (congrFun (congrFun atSite ⟨p.site,rfl⟩) (BottomLocation.lane N aux p i k)).trans (body k)
  change (slabs j).extractGuess (BottomLocation.read N cell siteID aux p raw.val i) = z j i
  rw [read,Slab.extract_complete]

/-- Reindex native selectors, routed payloads and all complete private vectors by the
actual bottom-grid witnesses and cube path. No abstract decoder or assumed inverse
is required once the final site banks contain the true bottom-copy images. -/
noncomputable def bottomPathEquiv (edgeID : N.Edge ↪ Fin m)
    (images : BottomImages N cell aux owners slabs mult locations expected) :
    CheckedCells N cell siteID aux owners expected (extractBottom N cell siteID aux owners slabs mult locations) ≃
      (BottomChoices slabs mult × Path N cell n d blocks b h K s) :=
  checkedPathEquiv N cell edgeID siteID aux owners expected (extractBottom N cell siteID aux owners slabs mult locations)
    (recover_bottom N cell siteID aux owners slabs mult locations expected images)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProfileArena

/-! # Contiguous wide startup allocation for the finite-field history reader

The finite bootstrap copies the entire serialized preamble and its 81 extension words.
One processor can hold multiple copied bits. The pin banks follow the copied exterior
header and the guarded history interpreter starts above both banks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.ProfileArena

open VPVNP BurstRAM TeamContraction ProcessorSlots Routing RoutingISA RoutingISA.Pins
open GeometryAdvice PackedHistoryCircuit

variable {R r t d link inner n W : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)

/-- Physical layout of the input, scalar frame, wide dense copy, common header and pin banks. -/
def arena (pre : List (Word W)) : StartupArena :=
  ⟨R+1,r,G.program.length+t,link,L.header,(pre.length+81)*W⟩

/-- Bootstrap stripe descriptor pointing into the dense copy immediately after the frame. -/
def advice (A : StartupArena) (start : ℕ) : AdviceLayout := ⟨start,A.copied,A.dense⟩

variable (pre : List (Word W)) (ext : Fin 81 → Word W) (ref : Fin d → Bool)
local notation "A" => arena G L pre
local notation "lit" => G.program.length+t

/-- The exact scalar tuple read by the finite field program. The finite reference base
is the start of the preamble. -/
def operands (start : ℕ) (u : Fin (R+1)) : PacketOperands :=
  operandsAtSite G u (A).ibase (A).hbase (A).dense (A).frame L.header (A).broadcastBase
    (advice A start) (⟨pre,ext,ref⟩ : ReferencePacket W d)

/-- Static checks for the physical boot, copied profile, and pin sweep. -/
structure Placed (B : PacketOperands) (reserve stop : ℕ) : Prop where
  scalar : B.Fits W
  broadcast : B.broadcast.Fits W B.frameBase
  count : B.advice.count = (pre.length+81)*W
  bootRoom : B.advice.offset + FiniteBoot.width B.advice.count r ≤ B.layout.literal
  extension : ExtendedFrame.Fits W B.frameBase B.advice.dst pre.length
  frameEnd : B.frameBase+112 ≤ B.broadcastBase
  profileEnd : B.broadcastBase+1+reserve ≤ (A).next
  stopFits : stop < 2^W
  inputClear : PinClear B.layout 0 (B.layout.processors*B.layout.stride)
  frameClear : PinClear B.layout B.frameBase 112
  headerClear : PinClear B.layout B.broadcastBase B.header
  pinWidth : B.layout.width ≤ B.layout.count
  loopFit : LoopFits W B.layout

set_option maxRecDepth 3000 in
/-- All addresses and scalar operands follow from a single upper address ceiling.
The bound on the bootstrap copy is its rounded width in the real literal. -/
theorem placed (start reserve stop : ℕ) (u : Fin (R+1)) (header : 1+reserve ≤ L.header)
    (boot : start+FiniteBoot.width (A).copied r ≤ lit) (pins : d ≤ r*lit)
    (below : (A).next ≤ stop) (ceiling : stop < 2^W) :
    Placed G L pre (operands G L pre ext ref start u) reserve stop := by
  let B := operands G L pre ext ref start u
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have blockFit : L.header ≤ link*r := by have := L.fits edge; rw [Nat.mul_comm]; omega
  have positive : 0<L.header := by omega
  have procs : 0<r := Nat.pos_of_mul_pos_left (positive.trans_le blockFit)
  have peers : 0<link := Nat.pos_of_mul_pos_right (positive.trans_le blockFit)
  have litPos : 0<lit := by have : 0 < FiniteBoot.width (A).copied r := Nat.zero_lt_succ _; omega
  have large : (A).frame+112+(A).copied+L.header+2*(A).count < 2^W := by
    have last := below.trans_lt ceiling
    change (A).frame+112+(A).copied+L.header+(A).count+(A).count < 2^W at last
    omega
  have wordPos : 0<W := by
    by_contra! hz
    have zero : W=0 := by omega
    have wall : 112 < 2^W := by omega
    rw [zero,pow_zero] at wall
    omega
  have copied : (A).copied = (pre.length+81)*W := rfl
  have entries : pre.length ≤ (A).copied := copied ▸ (Nat.le_add_right pre.length 81).trans (Nat.le_mul_of_pos_right _ wordPos)
  have stride : B.layout.stride = (A).stride := by change lit+R*link+lit = 2*lit+((R+1)-1)*link; simp; omega
  have frame : B.layout.processors*B.layout.stride = (A).frame := by rw [stride]; rfl
  have strideLe : (A).stride ≤ (A).frame := Nat.le_mul_of_pos_left _ procs
  have litLe : lit ≤ (A).stride := by change lit ≤ 2*lit+((R+1)-1)*link; omega
  have teamLe : R+1 ≤ (A).stride := by
    have := Nat.le_mul_of_pos_right R peers
    change R+1 ≤ 2*lit+((R+1)-1)*link; simp; omega
  have linkLe : link ≤ (A).stride := by
    have := Nat.le_mul_of_pos_left link (by omega : 0<R)
    change link ≤ 2*lit+((R+1)-1)*link; simp; omega
  have processors : r ≤ (A).count := Nat.le_mul_of_pos_right _ litPos
  have pin : d ≤ (A).count := pins
  have ib : (A).ibase = (A).frame+112+(A).copied+L.header := rfl
  have hb : (A).hbase = (A).ibase+(A).count := rfl
  have next : (A).next = (A).hbase+(A).count := rfl
  have broad : (A).broadcastBase = (A).frame+112+(A).copied := rfl
  change Placed G L pre B reserve stop
  refine ⟨?_,?_,rfl,boot,?_,?_,?_,ceiling,?_,?_,?_,pin,?_⟩
  · intro x hx
    change x ∈ [(A).frame,u.val,R+1,r,lit,link,L.header,(A).ibase,(A).hbase,d,(A).dense,(A).broadcastBase,
      start,(A).copied,(A).dense,pre.length,W] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have own := u.isLt
    have hw : W<2^W := Nat.lt_two_pow_self
    have dense : (A).dense=(A).frame+112 := rfl
    rcases hx with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst x <;> omega
  · exact ⟨three,u.isLt,procs,peers,positive,blockFit,le_rfl,
      by change (A).frame+31 ≤ (A).broadcastBase; omega,
      by change (A).broadcastBase+L.header < 2^W; omega⟩
  · refine ⟨by change (A).frame+112 < 2^W; omega,le_rfl,?_⟩
    change (A).frame+112+pre.length*W+81*W < 2^W
    have : pre.length*W+81*W=(A).copied := by rw [copied,Nat.add_mul]
    omega
  · change (A).frame+112 ≤ (A).broadcastBase; omega
  · change (A).broadcastBase+1+reserve ≤ (A).next; omega
  · unfold PinClear
    rw [frame]
    exact ⟨Or.inl (by change 0+(A).frame ≤ (A).ibase; omega),Or.inl (by change 0+(A).frame ≤ (A).hbase; omega)⟩
  · exact ⟨Or.inl (by change (A).frame+112 ≤ (A).ibase; omega),Or.inl (by change (A).frame+112 ≤ (A).hbase; omega)⟩
  · exact ⟨Or.inl (by change (A).broadcastBase+L.header ≤ (A).ibase; omega),
      Or.inl (by change (A).broadcastBase+L.header ≤ (A).hbase; omega)⟩
  · refine ⟨litPos,fun i hi => (livePinAddress_lt B.layout hi).trans_le ?_,?_,?_⟩
    · rw [frame]; omega
    · intro i hi; change i<(A).count at hi; change (A).ibase+i < 2^W; omega
    · intro i hi _; change i<(A).count at hi; change (A).hbase+i < 2^W; omega

/-- The two actual serialized stripes and the data half-tail occupy disjoint ranges in
the field literal. The geometry width uses the true packet bit count. -/
theorem stripes (D : Packing.Directory.Layout) (start free reserve k o b : ℕ) (u : Fin (R+1))
    (hr : 1≤r) (size : start+free=D.literal) (litEq : D.literal=lit)
    (boot : start+FiniteBoot.width (A).copied r ≤ lit/4)
    (geometry : lit/4+GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve k o b*W) r ≤ lit-lit/2) :
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve k o b*W) r
    let f := (operands G L pre ext ref start u).broadcast
    JointRoom D start free (FiniteBoot.bootStripe (advice A start) f (pre.length+81))
      (Allocation.stripe (A).next reserve k o b (lit/4) ell) ∧
      0<ell ∧ lit/4+ell≤lit ∧ GeometryOutput.packetCount reserve k o b*W ≤ r*ell := by
  intro ell f
  refine ⟨⟨size,le_rfl,boot,?_⟩,Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..),?_,
    GeometryAdviceRate.stripe_capacity _ hr⟩
  · rw [litEq]; exact geometry
  · exact geometry.trans (Nat.sub_le ..)

end FiniteDiagonal.ProfileArena

end BorderVNP
end Computability
end OAI

end
