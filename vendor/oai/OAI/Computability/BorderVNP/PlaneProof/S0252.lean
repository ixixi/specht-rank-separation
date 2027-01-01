module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0244
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0231
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0167
public import OAI.Computability.BorderVNP.PlaneProof.S0245
public import OAI.Computability.BorderVNP.PlaneProof.S0193

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorChunk

/-! # Chronological finite-field instruction blocks

The physical guarded fetch, exact callback and timestamp reset realize every
source event in its original time. The whole chunk reads its recorded private
choices and carries the product of field adjustments to its exit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment TeamTapeHandoff
open BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)
open TeamRAM (Event)
open TeamEventRecords (physicalSlots)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0137 (charged_result old_length_le)

variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}

/-- One full charged native instruction, with no hidden choices in dispatch or reset.
The output is ready for any subsequent instruction on the same bank. -/
theorem event_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (weights : Returns Q Γ F m a) (acc : F)
    (pub : Fin k → Word w) (s next : TeamOpcode.State w p r) (c : Window w) (sg : Option Bool)
    (e : Event w) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
    (act : (P.fetch pub (fun j => (lib j).eval fuel) s).action = some e.action)
    (go : (P.fetch pub (fun j => (lib j).eval fuel) s).advance e.choices e.old = some (next,e.sign))
    (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ instructionBudget w m g fuel e.action.extra ∧
      StackRuns (replay (loopCode P lib weights)) n ((.clock sg (.enter s.pc),Fintype.equivFin F acc),eventBits e++rest) base
        ((.clock (Loop.times sg (signBit e.sign)) (.enter next.pc),Fintype.equivFin F (acc*eventAdjustment lib weights fuel (TeamOpcode.prepare P pub s).1 e)),rest) out ∧
      Work.Ready hw H (rs++physicalSlots (c.elapsed.val+1) e) out ∧
      out ∘ Port.clock = (c.charge e.action.extra).bank pub next ∧
      (rs++physicalSlots (c.elapsed.val+1) e).length + 2*(c.charge e.action.extra).block.val ≤ 4*H := by
  let M : TeamOpcode.Macros w a := fun j => (lib j).eval fuel
  let prep := TeamOpcode.prepare P pub s
  let win := c.charge e.action.extra
  let ticks := c.first
  let cb := win.callbackBank pub prep.2.reg ticks
  let mid := installStacks Port.clock base cb
  have cr := charged_result P pub M s c e act cap fits
  obtain ⟨n,hn,guard⟩ := clock_run P lib weights sg acc pub s c.block c.global c.elapsed c.cap safe base clock (eventBits e++rest)
  rw [cr] at guard
  have cm : mid ∘ Port.clock = cb := funext fun u => installStacks_at (fun _ _ he => Port.clock.inj he) ..
  rw [← TeamOpcode.prepare_action] at act go
  have first := c.first_val safe fits
  obtain ⟨hblock,_,htime,hs⟩ := c.charged_values e.action.extra safe fits
  have tickBound : ticks.val+e.action.extra ≤ 2^w := by
    have he := (c.charge e.action.extra).elapsed.isLt
    change c.first.val + _ ≤ _; rw [first]; omega
  have count := old_length_le _ _ _ act go
  have room := fits.1
  obtain ⟨t,b,ht,callback,hr,cbank⟩ := callback_run P lib fuel weights acc sg prep.1 prep.2 e next win ticks pub
    (ready.installClock cb) cm act go cap tickBound (by omega) rest
  have reset := reset_run P lib weights (Loop.times sg (signBit e.sign)) (acc*eventAdjustment lib weights fuel prep.1 e) next.pc b rest
  have tickLen : (b (.clock .stamp)).length = w := (congrArg List.length (congrFun cbank .stamp)).trans (BurstRAM.length_wordBits _)
  rw [tickLen] at reset
  rw [show ticks.val = c.elapsed.val+1 from first] at hr
  refine ⟨_,_,Nat.add_le_add_right (Nat.add_le_add hn ht) _, (guard.trans callback).trans reset,hr.reset,
    reset_clock win pub next ticks b cbank,?_⟩
  rw [List.length_append,hblock]
  have hlen := slots_length_le (c.elapsed.val+1) e
  omega

/-- The complete chronological native block replays from the actual register, countdown
and record bank. Every subsequent continuation receives the untouched suffix of choice
bits and the unmodified order of the accumulated typed sorter slots. -/
theorem chunk_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (weights : Returns Q Γ F m a) (pub : Fin k → Word w) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (Event w)} (chunk : Chunk (P.fetch pub (fun j => (lib j).eval fuel)) s c es last fin)
    (sg : Option Bool) (acc : F) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ Work.chunkBudget w m g fuel es ∧
      StackRuns (replay (loopCode P lib weights)) n ((.clock sg (.enter s.pc),Fintype.equivFin F acc),chunkBits es++rest) base
        ((.clock (chunkSign sg es) (.enter last.pc),Fintype.equivFin F (acc*foldEvents P pub lib fuel (eventAdjustment lib weights fuel) s es)),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) out ∧
      out ∘ Port.clock = fin.bank pub last ∧
      (rs++chunkSlots (c.elapsed.val+1) es).length + 2*fin.block.val ≤ 4*H := by
  induction chunk generalizing sg acc rs base with
  | nil =>
    simp only [foldEvents,mul_one]
    refine ⟨0,base,le_rfl,.nil ..,?_,clock,?_⟩ <;> simpa only [chunkSlots,TeamEventRecords.historySlots,List.append_nil]
  | @cons s c e next es last fin act go fits cap later ih =>
    obtain ⟨n,b,hn,first,hb,cb,room⟩ := event_run P lib fuel weights acc pub s next c sg e rs base
      (chunkBits es++rest) safe fits cap act go clock ready space
    obtain ⟨_,_,time,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨t,out,ht,tail,ready',bank',space'⟩ := ih (Loop.times sg (signBit e.sign)) (acc*eventAdjustment lib weights fuel (TeamOpcode.prepare P pub s).1 e) _ b hs cb hb room
    have hgo : (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old = some (next,e.sign) := go
    have stamp : (c.charge e.action.extra).elapsed.val + 1 = c.elapsed.val+1+(1+e.action.extra) := by omega
    refine ⟨n+t,out,Nat.add_le_add hn ht,?_,?_,bank',?_⟩
    · simpa only [chunkBits, List.flatMap_cons, List.append_assoc, chunkSign,List.foldl_cons,foldEvents,hgo,mul_assoc] using first.trans tail
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using ready'
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using space'

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionInstalled

/-! # The signed RAM value in a physically installed team

The fixed site-program literal is interpreted on its actual input wires. At every
sufficiently large length all accepted physical leaves correspond to the genuine
signed bounded executions on the same initialized memory. The inclusive native
private transition cap uses one extra interpreter tick to observe its halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape UniversalMachine TeamSite TeamSite.Processor TeamSiteEvents
open TeamSiteConsistency TeamTapeHandoff TeamSiteTraversal Filter
open scoped BigOperators Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- The concrete raw wire words realize both finite physical row dictionaries.
They retain the true accepting signs and also detect a checked zero contribution. -/
theorem eventually_installed_rows (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : Fits P lib r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiring P lib S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          RowDictionary M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext := by
  filter_upwards [Row.eventually_row_clock P lib] with n rowClock
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase G F own M
  let stride := entryStride (machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
  have offset (j : Fin r) : j.val*stride = TeamTapeInputEmit.rowStart F.row j := by
    apply Eq.trans _ (processor_rowStart F j).symm
    apply congrArg (j.val * ·)
    let lit := entryLiteral (machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a)
    change 2*lit + R*link = (lit + ((R+1)-1)*link)+lit
    rw [Nat.add_sub_cancel,Nat.two_mul]
    ac_rfl
  have lookup (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg)
      (received : Reads (Wires.edgeEquiv int).1 M.first j f) :
      ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f (List.ofFn (G.word pin ext int u j))
        (F.row j) (j.val*stride) X := by
    have ingressEq := (ingress_eq_iff (S.start P u) f int j).mpr received
    have room := row_input_size F.row M.header j
    rw [← offset j] at room
    have space : 2*(F.row j).length+2*S.block.val ≤ 4*2^e := by
      have hh := own j
      have hs := geo.rowCapacity
      omega
    exact siteRowContext P lib S d link n e fit (by have := geo.width; omega)
      geo.localSort (by omega) hw hL geo.sorter geo.pcs u j pin ext int ibase hbase starbase f ingressEq room space
  have localRows (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg)
      (received : Reads (Wires.edgeEquiv int).1 M.first j f) (bits : List Bool) (sg : Option Bool) :
      let observed := ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        Writes (Wires.edgeEquiv int).1 j out ∧ sorted M.width M.sorter M.input int j f es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = sg
      (checkedSite M G lib pin u ext int j bits sg ↔ observed) ∧
      (∀ neg, sg = some neg →
        ((bits,neg) ∈ physicalLeaves G Layout.input (Processor.code P lib) Processor.negative Processor.start
          36 pin ext int u j ↔ observed)) := by
    intro observed
    obtain ⟨X,installed⟩ := lookup int j f received
    have raw : X.raw = G.input pin ext int u j := installed.rawEq.trans (G.read_bits pin ext (fun _ => int) u j)
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) :
        (lib j).bounded (n^25+1) vs := bounded j vs (installed.capEq ▸ len)
    have time := rowClock X (n^25+1) (F.row j).length (installed.blockEq ▸ hH) hd installed.dataWithin le_rfl installed.prefix_le
    have rhs : X.certified (n^25+1) bits sg ↔ observed := by
      unfold Row.Context.certified
      simp only [installed.pubEq,installed.blockEq,installed.limitEq,installed.capEq,installed.frameEq,
        installed.guard_iff,installed.sorted_iff F.row rfl (offset j)]
      rfl
    constructor
    · have law := X.checked_row_iff (n^25+1) (n^36) bound time bits sg
      unfold Row.Context.checkedRun at law
      rw [raw] at law
      exact law.trans rhs
    · rintro neg rfl
      have law := X.row_iff (n^25+1) (n^36) bound time bits neg
      rw [raw] at law
      exact law.trans rhs
  exact ⟨fun int j f received bits neg => (localRows int j f received bits (some neg)).2 neg rfl,
    fun int j f received bits sg => (localRows int j f received bits sg).1⟩

/-- The signed contraction on a physically installed team equals the sum of its genuine
native RAM executions on the initialized header, with the original inclusive private
transition cutoff. The common threshold precedes all choices of dimensions and fields. -/
theorem eventually_installed_value (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : Fits P lib r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiring P lib S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          G.value pin ext u = nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_rows P lib,eventually_value_of_rows P lib,eventually_ge_atTop 1]
    with n actual signed positive
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase G F own M
  have law := (actual R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase own).1
  apply signed R r _ d link _ e w M G rfl rfl pin ext u (n^25+1) rfl _ law
  change max 1 (n^25+1-1) ≤ n^25
  rw [Nat.add_sub_cancel]
  exact max_le (Nat.pow_pos positive) le_rfl

/-- Every exterior transmission is summed once, with independent native paths on each
team and true initialization of the corresponding local header. The equality concerns
the actual contraction on the installed universal processor input slots. -/
theorem eventually_installed_contraction (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : Fits P lib r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := wiring P lib S d link n e fit
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩
              (n^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_value P lib] with n value
  intro R r w a d link e S fit hr geo hw hd hL hH bounded pin ibase hbase starbase G F own
  rw [G.contraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  apply Finset.prod_congr rfl
  intro u _
  exact value R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext (ibase u) (hbase u) (starbase u) (own ext u)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamProcessorInstallation

/-!
# The scaled RAM setup and measured physical processor contexts

The same exact literal, its optional pin copy and its exterior fields initialize
the native RAM and the physical row. The complete setup is valid for all choices
of their data. At every sufficiently large length the real processor context on
each such row fits the universal n³⁶ clock, including its private computations
and the concrete comparison sort.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP RAMTape BurstRAM TeamTapeHandoff TeamSite TeamSite.Processor TeamScales Filter

variable {pc reg k routines m g teams other n e w d : ℕ} {Q Γ : Type} [Fintype Q]
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}
variable {α ξ : ℝ}

/-- Supply arbitrary public registers and bits at the physical word width, while
fixing the three encoded clock parameters to the manuscript's actual integers. -/
noncomputable def SiteGeometry.data (geo : SiteGeometry P lib α ξ teams n other w e)
    (publicWords : Fin (other+1) → Fin k → Word w) (registers : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (siteFree P lib α teams w n) → Bool) :
    SiteData other teams reg k w (siteFree P lib α teams w n) :=
  ⟨publicWords,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,registers,advice,free⟩

/-- At least half the reserved literal can carry the arbitrary original site
descriptions and the two striped public packets. -/
theorem SiteGeometry.free_half (geo : SiteGeometry P lib α ξ teams n other w e) :
    literal α n ≤ 2*siteFree P lib α teams w n := by
  have := geo.reserved
  unfold siteFree
  omega

/-- The actual parsed row length equals the charged stride for arbitrary exterior
bits and arbitrary optional pin assignments. -/
theorem SiteGeometry.input_length (geo : SiteGeometry P lib α ξ teams n other w e)
    (S : SiteData other teams reg k w (siteFree P lib α teams w n)) (u : Fin (other+1)) (j : Fin teams)
    (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
    let F := G.processorFields u pin ext ibase hbase starbase
    (F.row j).length = 2*literal α n+other*link ξ (other+1) n := by
  intro G F
  apply (F.row_length j).trans
  let t := entryLiteral (Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n)
  change t+(other+1-1)*link ξ (other+1) n+t = _
  have he : t = literal α n := geo.literalSize
  rw [he,Nat.add_sub_cancel]; ring

/-- The complete native Setup for the literal, exterior bits and optional pins of
this specific physical contraction. The checked initialization uses one bit per
RAM word, exactly as the physical parser does. -/
noncomputable def SiteGeometry.nativeSetup (geo : SiteGeometry P lib α ξ teams n other w e)
    (hr : 0 < teams) (S : SiteData other teams reg k w (siteFree P lib α teams w n))
    (u : Fin (other+1)) (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
    (ibase hbase starbase fuel privateClock : ℕ) : TeamSiteConsistency.Setup teams w pc reg k routines e :=
  let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
  let F := G.processorFields u pin ext ibase hbase starbase
  geo.baseline.setup hr P (S.publicWords u) (TeamSiteEvents.macros lib fuel) ⟨P.base.entry,S.registers u⟩
    privateClock F.row (fun j => (geo.input_length S u j pin ext ibase hbase starbase).trans_le geo.localInput)

/-- When the site literals carry the prescribed caps, the physical validator and the
native Setup use identical words for the block, cumulative cutoff and private burst.
The canonical `SiteGeometry.data` constructor satisfies the three premises definitionally. -/
theorem SiteGeometry.nativeSetup_words (geo : SiteGeometry P lib α ξ teams n other w e)
    (hr : 0 < teams) (S : SiteData other teams reg k w (siteFree P lib α teams w n))
    (blockEq : S.block.val = block ξ n) (limitEq : S.limit.val = ticks ξ teams n)
    (capEq : S.burst.val = width n (1/2)) (u : Fin (other+1)) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (ibase hbase starbase fuel privateClock : ℕ) :
    let native := geo.nativeSetup hr S u pin ext ibase hbase starbase fuel privateClock
    native.block = S.block ∧ native.limit = S.limit ∧ native.cap = S.burst :=
  ⟨Fin.ext blockEq.symm,Fin.ext limitEq.symm,Fin.ext capEq.symm⟩

/-- At this geometry every incoming verified frame has a measured physical context
on the actual input tape, for arbitrary pins, comparator wires and successor guess. -/
def SiteGeometry.measured (geo : SiteGeometry P lib α ξ teams n other w e) : Prop :=
  ∀ (S : SiteData other teams reg k w (siteFree P lib α teams w n)), S.block.val = block ξ n →
    ∀ (fuel : ℕ), fuel ≤ n^25+1 → ∀ {d : ℕ} (u : Fin (other+1)) (j : Fin teams) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (int : Wires.Edge teams reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg), f.bits = ingress (S.start P u) int j →
    let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
    let F := G.processorFields u pin ext ibase hbase starbase
    let stride := 2*literal α n+other*link ξ (other+1) n
    ∃ X : Row.Context P lib n (Nat.clog 2 teams) e w,
      RowInstalled S u j int f (List.ofFn (G.word pin ext int u j)) (F.row j) (j.val*stride) X ∧
      X.coversClock fuel (n^36) (fun es => X.cost (Row.nativeCost w m g fuel es) es)

/-- The universal clock covers every row at the validated numerical geometry. -/
theorem SiteGeometry.measured_of_clock (geo : SiteGeometry P lib α ξ teams n other w e)
    (clock : ∀ (X : Row.Context P lib n (Nat.clog 2 teams) e w) (fuel dataLength : ℕ),
      X.block.val ≤ n → 2+e+Nat.clog 2 teams ≤ n → dataLength ≤ n → fuel ≤ n^25+1 →
      X.preludeTicks ≤ Budget.inputCost n w (2^e) dataLength + Budget.prefixCost reg k w X.last →
      X.coversClock fuel (n^36) (fun es => X.cost (Row.nativeCost w m g fuel es) es)) : geo.measured := by
  intro S hBlock fuel hfuel d u j pin ext int ibase hbase starbase f incoming G F stride
  have len : (F.row j).length = stride := geo.input_length S u j pin ext ibase hbase starbase
  have localCap : stride ≤ 3*block ξ n := geo.localInput
  have atEnd : (j.val+1)*stride ≤ 2^w :=
    (Nat.mul_le_mul j.isLt localCap).trans geo.baseline.header
  have hwidth := geo.baseline.width
  have dim := geo.dimensions
  have prepare := siteRowContext P lib S d (link ξ (other+1) n) n e geo.fits (by omega)
    geo.baseline.localSort (by omega) geo.widened geo.comparators geo.baseline.sorter geo.baseline.pcs
    u j pin ext int ibase hbase starbase f incoming
  change (2*(j.val*(entryStride (Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n) other (link ξ (other+1) n)) + (F.row j).length) ≤ 2^(w+1)) →
    2*(F.row j).length + 2*S.block.val ≤ 4*2^e → _ at prepare
  rw [geo.stride] at prepare
  obtain ⟨X,hX⟩ := prepare
    (by rw [len,pow_succ]; change 2*(j.val*stride+stride) ≤ 2^w*2; rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_left 2 atEnd).trans_eq (Nat.mul_comm ..))
    (by rw [len,hBlock]; have := geo.baseline.rowCapacity; omega)
  have hn : block ξ n ≤ n := by have h₁ := geo.baseline.rowCapacity; have h₂ := geo.baseline.localSort; omega
  exact ⟨X,hX,clock X fuel _ (hX.blockEq ▸ hBlock ▸ hn) dim hX.dataWithin hfuel hX.prefix_le⟩

/-- Uniform instantiation of the quantitative team layout and the whole physical row clock.
The positive team exponent is fixed before the RAM program. Every permitted team size and
every setting of the optional pins, public data and exterior/interior bits is covered. -/
theorem eventually_measured_sites (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      ∀ other : ℕ, ∃ geo : SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1))
        (Wires.sortExponent (block ξ n)), geo.measured := by
  obtain ⟨ω,hω,hgeom⟩ := eventually_siteGeometry D hα hξ hsmall horder
  refine ⟨ω,hω,?_⟩
  intro pc reg k routines m g Q Γ inst P lib
  filter_upwards [hgeom P lib,Row.eventually_row_clock P lib] with n geometry clock
  intro teams hr bound other
  have geo := geometry teams hr bound other
  exact ⟨geo,geo.measured_of_clock (fun X => clock X)⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketEmit

/-!
# Emitting physical packet lookup operands from the owned triples

The ownership scan emits triples (packet base, selector number, vertex number). The first
native loop writes a begin/end pair for each row. The second resolves each digit's
fixed recipe into a literal word address or a relative packet address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

/-- The frame fields for the generated operand vectors. -/
structure Frame where
  /-- The number of owned packet vertices. -/
  count : ℕ
  /-- First input triple. -/
  triples : ℕ
  /-- Start of fixed relative recipes indexed by selector, vertex and digit. -/
  recipes : ℕ
  /-- First generated absolute bit reference. -/
  refs : ℕ
  /-- First generated row descriptor. -/
  descriptors : ℕ
  /-- Word holding literal zero. -/
  zeroAddr : ℕ
  /-- Word holding literal one. -/
  oneAddr : ℕ
  /-- Digits in every fixed lookup argument. -/
  width : ℕ
  /-- Cardinality of the cube vertex alphabet. -/
  vertices : ℕ

/-- Initial values of the native frame fields. -/
def Frame.resident (f : Frame) (pub : Arg → ℕ) (m : ℕ → ℕ) : Prop :=
  let a := pub 0
  m (a+46) = f.count ∧ m (a+78) = f.triples ∧ m (a+79) = f.recipes ∧
    m (a+80) = f.refs ∧ m (a+45) = f.descriptors ∧ m (a+81) = f.zeroAddr ∧
    m (a+82) = f.oneAddr ∧ m (a+83) = f.width ∧ m (a+84) = f.vertices

/-- Shared row-major recipe location for the selected cube vertex and digit. -/
def Frame.recipeAddr (f : Frame) (m : ℕ → ℕ) (i j : ℕ) : ℕ :=
  f.recipes+(m (f.triples+3*i+1)*f.vertices+m (f.triples+3*i+2))*f.width+j

/-- Address represented by one code from the fixed finite recipe table. -/
def Frame.resolve (f : Frame) (base code : ℕ) : ℕ :=
  if code=0 then f.zeroAddr else if code=1 then f.oneAddr else base+(code-2)

/-- Result of the absolute-address computation for one flattened reference. -/
def Frame.refValue (f : Frame) (m : ℕ → ℕ) (k : ℕ) : ℕ :=
  f.resolve (m (f.triples+3*(k/f.width))) (m (f.recipeAddr m (k/f.width) (k%f.width)))

/-- Word of the flattened begin/end descriptor array. -/
def Frame.descValue (f : Frame) (k : ℕ) : ℕ := f.refs+(k/2+k%2)*f.width

/-- A prefix of an output array as an actual memory update. -/
def written (dst : ℕ) (output : ℕ → ℕ) (m : ℕ → ℕ) (n a : ℕ) : ℕ :=
  if dst ≤ a ∧ a-dst<n then output (a-dst) else m a

theorem written_at (dst : ℕ) (output m : ℕ → ℕ) {n i : ℕ} (hi : i<n) :
    written dst output m n (dst+i) = output i := by simp [written,hi]

theorem written_before (dst : ℕ) (output m : ℕ → ℕ) {n i : ℕ} (hi : i<dst) :
    written dst output m n i = m i := by simp [written,Nat.not_le_of_lt hi]

/-- The next word write extends the physical prefix by one. -/
theorem written_step (dst : ℕ) (out m : ℕ → ℕ) (i : ℕ) :
    Function.update (written dst out m i) (dst+i) (out i) = written dst out m (i+1) := by
  funext a
  by_cases he : a=dst+i
  · subst a; simp [written]
  · rw [Function.update_of_ne he]
    unfold written; split_ifs <;> first | rfl | omega

/-- Read the native directory and prepare both flattened loop bounds. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,
  readFrame 4 62 63 46,readFrame 5 62 63 78,readFrame 6 62 63 79,readFrame 7 62 63 80,
  readFrame 8 62 63 45,readFrame 9 62 63 81,readFrame 10 62 63 82,readFrame 11 62 63 83,
  readFrame 12 62 63 84,.binary .add 13 4 4,.binary .mul 14 4 11,.copy 15 0]

/-- One half of a row descriptor: use the row number and side to compute its begin or end. -/
def descStep : Code := .block [
  .binary .div 16 15 2,.binary .mod 17 15 2,.binary .add 16 16 17,.binary .mul 16 16 11,
  .binary .add 16 7 16,.binary .add 17 8 15,.store 17 16,.binary .add 15 15 1]

/-- Use the flattened reference index to locate its triple and selected recipe slot. -/
def selectRef : Code := .block [
  .binary .div 16 15 11,.binary .mod 17 15 11,.binary .mul 16 3 16,.binary .add 16 5 16,
  .load 18 16,.binary .add 16 16 1,.load 19 16,.binary .add 16 16 1,.load 20 16,
  .binary .mul 19 19 12,.binary .add 19 19 20,.binary .mul 19 19 11,
  .binary .add 19 6 19,.binary .add 19 19 17,.load 21 19]

/-- Relocate a literal or relative packet address according to the static recipe. -/
def resolveRef : Code := .ifEq 21 0 (.copy 22 9) (.ifEq 21 1 (.copy 22 10)
  (.seq (.binary .sub 22 21 2) (.binary .add 22 18 22)))

/-- Store the computed absolute address and advance the flattened reference cursor. -/
def storeRef : Code := .block [.binary .add 23 7 15,.store 23 22,.binary .add 15 15 1]

/-- Compute and write the next actual packet argument source. -/
def refStep : Code := .seq selectRef (.seq resolveRef storeRef)

/-- Produce all reference operands from the triples, before reading the selected IDs. -/
def emitReferences : Code := .block [setup,.whileLt 15 13 descStep,.copy 15 0,.whileLt 15 14 refStep]

/-- The immutable source tables precede both outputs, and all reached addresses fit
the actual word space. The directory's fixed recipe contents can be shared among all teams. -/
structure Frame.Fits (f : Frame) (m : ℕ → ℕ) (w frame : ℕ) : Prop where
  /-- Full runtime frame is below the fresh arrays. -/
  frameBefore : frame+85 ≤ f.descriptors
  /-- The triple stream is below the generated descriptors. -/
  triplesBefore : f.triples+3*f.count ≤ f.descriptors
  /-- Every needed fixed recipe entry is below the generated descriptors. -/
  recipesBefore : ∀ i < f.count, ∀ j < f.width, f.recipeAddr m i j < f.descriptors
  /-- The two distinct output arrays are in increasing order. -/
  outputs : f.descriptors+2*f.count ≤ f.refs
  /-- The final output sentinel fits. -/
  room : f.refs+f.count*f.width < 2^w
  /-- Packet-relative physical bit addresses fit, including those from delivered triples. -/
  digit : ∀ k < f.count*f.width, f.refValue m k < 2^w
  /-- Every selected slice number fits, including when the cube table has no lookup digits. -/
  slice : ∀ i < f.count, m (f.triples+3*i+1)*f.vertices+m (f.triples+3*i+2) < 2^w

/-- Loop registers shared by the two consecutive table writers. -/
structure State (f : Frame) (i : ℕ) (z : NatState) : Prop where
  zeroEq : z.reg 0 = 0
  oneEq : z.reg 1 = 1
  twoEq : z.reg 2 = 2
  threeEq : z.reg 3 = 3
  count : z.reg 4 = f.count
  triples : z.reg 5 = f.triples
  recipes : z.reg 6 = f.recipes
  refs : z.reg 7 = f.refs
  descriptors : z.reg 8 = f.descriptors
  zeroAddr : z.reg 9 = f.zeroAddr
  oneAddr : z.reg 10 = f.oneAddr
  width : z.reg 11 = f.width
  vertices : z.reg 12 = f.vertices
  numDesc : z.reg 13 = 2*f.count
  numRefs : z.reg 14 = f.count*f.width
  cursor : z.reg 15 = i

/-- Equality of the protected frame registers suffices to retain the whole loop state. -/
theorem State.preserve {f : Frame} {i j : ℕ} {z z' : NatState} (hs : State f i z)
    (h : ∀ r : Reg, r.val < 15 → z'.reg r = z.reg r) (hj : z'.reg 15 = j) : State f j z' := by
  constructor
  all_goals first | exact hj | rw [h _ (by decide)]; first
    | exact hs.zeroEq | exact hs.oneEq | exact hs.twoEq | exact hs.threeEq | exact hs.count
    | exact hs.triples | exact hs.recipes | exact hs.refs | exact hs.descriptors
    | exact hs.zeroAddr | exact hs.oneAddr | exact hs.width | exact hs.vertices
    | exact hs.numDesc | exact hs.numRefs

/-- One descriptor step reaches the exact new prefix. -/
theorem descStep_runs {w : ℕ} (f : Frame) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (orig : ℕ → ℕ) (i : ℕ) (hi : i<2*f.count)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (mem : readings m = written f.descriptors f.descValue orig i) :
    BoundedRun pub mac descStep s m descStep.slots (fun z => State f (i+1) z ∧
      z.mem = written f.descriptors f.descValue orig (i+1)) := by
  let z := NatState.ofWords s m
  change State f i z at state
  have initial := state
  obtain ⟨_,h1,h2,_,_,_,_,h7,h8,_,_,h11,_,_,_,h15⟩ := state
  have divBound : i/2+i%2 ≤ f.count := by omega
  have hd := Nat.mul_le_mul_right f.width divBound
  have hw := fit.room
  have hout := fit.outputs
  have safe : descStep.fixedSafe w (readings pub) z := by
    simp [descStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,h1,h2,h7,h8,h11,h15]; omega
  apply (descStep.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change State f (i+1) (descStep.fixedEval (readings pub) z) ∧
    (descStep.fixedEval (readings pub) z).mem = _
  constructor
  · apply State.preserve (i := i) (z := z) (by assumption)
    · exact Code.fixedEval_protected _ _ _ (show descStep.protects 15 = true by decide)
    · simp [descStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h15,h1]
  · change z.mem = written f.descriptors f.descValue orig i at mem
    simp [descStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h2,h7,h8,h11,h15]
    rw [mem]
    exact written_step _ _ _ _

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

/-! # The complete tally instruction path with its runtime allocator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand digitRefsAt supplied)

/-- Allocate from the delivered count, generate the records, clear the scratch bank,
verify the team's row and serialize the sums of the entire common table. -/
def allocateAndEvaluate : Code := .seq allocateTallies evaluateTallies

/-- Exact read footprint of the delivered sparse operand descriptors. -/
def operandReads (p : ℕ) (os : List Operand) (q : ℕ) : Prop :=
  match os with
  | [] => False
  | o::tail => (p≤q ∧ q<p+5) ∨ q=o.offsetAddr ∨ q=o.placeAddr ∨
    (o.digitsAddr≤q ∧ q<o.digitsAddr+o.digits.length) ∨ (∃ r∈o.digits,r.1=q) ∨ operandReads (p+5) tail q

/-- These are precisely the physical words updated by the allocator. -/
def outsidePointers (d q : ℕ) : Prop := q≠d+32 ∧ q≠d+37 ∧ q≠d+41 ∧ q≠d+42 ∧ q≠d+43

variable {w : ℕ}

private theorem refs_unchanged (m m' : Memory w) (p : ℕ) (ds : List (ℕ × Bool))
    (h : digitRefsAt m p ds) (he : ∀ q, (p≤q ∧ q<p+ds.length) ∨ (∃ r∈ds,r.1=q) → m' q=m q) :
    digitRefsAt m' p ds := by
  induction ds generalizing p with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨q,b⟩ := d
    refine ⟨(congrArg Fin.val (he p (.inl ⟨le_rfl,by simp⟩))).trans h.1,
      (congrArg Fin.val (he q (.inr ⟨(q,b),List.mem_cons_self,rfl⟩))).trans h.2.1,
      ih _ h.2.2 ?_⟩
    intro i hi
    rcases hi with hi | ⟨r,hr,rr⟩
    · apply he _ (.inl ⟨by omega,?_⟩); simp; omega
    · exact he _ (.inr ⟨r,.tail _ hr,rr⟩)

private theorem supplied_unchanged (m m' : Memory w) (p limit : ℕ) (os : List Operand)
    (hs : supplied m limit p os) (he : ∀ q, operandReads p os q → m' q=m q) :
    supplied m' limit p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨hptr,before,⟨a,b,c,d,e,f,g,r⟩,fit,tail⟩ := hs
    have hq (j : ℕ) (hj : j<5) : (m' (p+j)).val=(m (p+j)).val :=
      congrArg Fin.val (he _ (.inl ⟨by omega,by omega⟩))
    have hOff := congrArg Fin.val (he _ (.inr (.inl rfl)))
    have hPlace := congrArg Fin.val (he _ (.inr (.inr (.inl rfl))))
    refine ⟨hptr,before,⟨?_,(hq 1 (by decide)).trans b,hOff.trans c,
      (hq 2 (by decide)).trans d,(hq 3 (by decide)).trans e,(hq 4 (by decide)).trans f,hPlace.trans g,
      refs_unchanged m m' o.digitsAddr o.digits r ?_⟩,fit,ih (p+5) tail ?_⟩
    · simpa using (hq 0 (by decide)).trans a
    · intro q h
      apply he _ (.inr (.inr (.inr ?_)))
      exact h.elim Or.inl (fun z => .inr (.inl z))
    · intro q h
      exact he _ (.inr (.inr (.inr (.inr (.inr h)))))

/-- Recover the full source-frame condition from the original memory after the allocator
writes its five pointer slots. The operand and raw-broadcast conditions require only the
physical words actually reached by the later probes. -/
theorem Arena.source_after_allocation (a : Arena) (pub : Arg → Word w) (m mt : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) (fit : a.Fits w (pub 0).val)
    (image : readings mt=a.installed w (pub 0).val (readings m))
    (dir : a.frame.resident pub mt) (outFrame : serializeFrame pub mt (a.bitFrame w) a.dim)
    (ptr : (mt ((pub 0).val+44)).val=p) (ops : supplied m a.fresh p os)
    (opSep : ∀ q, operandReads p os q → outsidePointers (pub 0).val q)
    (rawSep : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q)
    (count : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (sums : ∀ c<a.dim,a.localRow os c<2^w)
    (raw : DiagonalTallyBits.WordsAt m a.raw xs) (num : xs.length=a.teams*a.dim)
    (lengths : ∀ b∈xs,b.length=a.width) :
    a.Source pub mt os xs p := by
  have keep (q : ℕ) (h : outsidePointers (pub 0).val q) : mt q=m q := by
    apply Fin.ext
    change readings mt q = readings m q
    rw [image,a.installed_outside _ _ _ _ h]
  refine ⟨fit,dir,outFrame,ptr,supplied_unchanged m mt p a.fresh os ops (fun q hq => keep q (opSep q hq)),
    count,coords,sums,?_,num,lengths⟩
  apply DiagonalTallyBits.words_congr m mt a.raw a.width xs raw lengths
  intro q hq hi
  rw [num] at hi
  exact keep q (rawSep q hq hi)

/-- A single fixed instruction table computes the natural global sums directly from
the actual pre-allocation state and the canonical common bit prefix. -/
theorem allocateAndEvaluate_natural_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (p : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ)
    (seed : a.seed pub m p) (fit : a.Fits w (pub 0).val) (hdir : (pub 0).val+101 < 2^w)
    (ops : supplied m a.fresh p os) (opSep : ∀ q, operandReads p os q → outsidePointers (pub 0).val q)
    (rawSep : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q)
    (count : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (bits : DiagonalTallyBits.WordsAt m a.raw (broadcast a.width rows))
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t m', Runs pub mac allocateAndEvaluate s m es t m' ∧
      traceCost es ≤ allocateTallies.slots+a.work w os ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨x,t,mt,rx,hx,image,dir,output,ptr⟩ := allocateTallies_runs a pub mac s m p seed fit hdir
  have source := a.source_after_allocation pub m mt os (broadcast a.width rows) p fit image dir output ptr
    ops opSep rawSep count coords (fun j hj => by
      have he := localCounts ⟨j,hj⟩
      exact he ▸ (rowFit ⟨a.team,fit.team⟩ ⟨j,hj⟩).trans_le (Nat.pow_le_pow_right (by decide) fit.width))
    bits (by simp [broadcast]) (by
      intro b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      exact length_wordBits _)
  obtain ⟨y,u,mu,ry,hy,_,out⟩ := evaluateTallies_natural_runs a pub mac t mt os p rows source rowFit localCounts sumFit
  have run := rx.seq ry
  refine ⟨_,u,mu,run,?_,ordinary_run (show ordinary allocateAndEvaluate = true by decide) run,out⟩
  rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add hx hy

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderDecodeModel

/-! # Reading the compact cube declaration into its public word arrays

The source begins after the branch bit and epoch profile. Its first field
is the grouping coordinate. Only upper-triangular symbol pairs occupy input
bits. The RAM output has a zero-filled lower triangle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead

/-- Fixed scalar and array layout, before looking at any candidate bits. -/
structure Layout where
  /-- Address of the secondary declaration header. -/
  header : ℕ
  /-- First source bit address, after the branch and epoch profile. -/
  source : ℕ
  /-- Alphabet size. -/
  d : ℕ
  /-- Number of candidate directions. -/
  a : ℕ
  /-- Width of the grouping coordinate word. -/
  cw : ℕ
  /-- Width of one declared row entry. -/
  rw : ℕ
  /-- Largest legal row entry. -/
  cap : ℕ
  /-- Base of the dense claimed rows. -/
  dense : ℕ
  /-- Base of the public directional totals. -/
  totals : ℕ

/-- Number of physical dense entries, including the zero lower triangle. -/
def Layout.entries (l : Layout) := l.d*l.d*l.a

/-- Address of the next upper-triangular input field at a dense cursor. -/
def Layout.start (l : Layout) := fieldStart l.source l.d l.a l.cw l.rw

/-- The declared coordinate followed by every transmitted row word passes its
individual binary and range tests. -/
def Valid (l : Layout) (m : ℕ → ℕ) : Prop :=
  Cube.SelectorRead.Valid m l.source l.cw l.a ∧
    ∀ k < l.entries, upper l.d l.a k → Cube.SelectorRead.Valid m (l.start k) l.rw (l.cap+1)

/-- Value to store for one dense row entry. -/
def Layout.value (l : Layout) (m : ℕ → ℕ) (k : ℕ) :=
  if upper l.d l.a k then (decoded m (l.start k) l.rw).val else 0

/-- Complete memory image after the coordinate and a prefix of the dense array. -/
def Layout.image (l : Layout) (m : ℕ → ℕ) (k addr : ℕ) :=
  if l.dense ≤ addr ∧ addr < l.dense+k then l.value m (addr-l.dense)
  else if addr = l.header+5 then (decoded m l.source l.cw).val else m addr

/-- The input and all outputs have representable addresses and are disjoint. -/
structure Fits (l : Layout) (w : ℕ) : Prop where
  /-- Literals zero, one and two are available. -/
  small : 2 < 2^w
  /-- The exclusive range bound for row values is representable. -/
  bound : l.cap+1 < 2^w
  /-- Coordinate field fits the decoder's word. -/
  coordWidth : l.cw ≤ w
  /-- Row field fits the decoder's word. -/
  rowWidth : l.rw ≤ w
  /-- Positive cut dimension. -/
  dimension : 0 < l.a
  /-- Exclusive array count fits a counter. -/
  count : l.entries < 2^w
  /-- Last output address for the dense table fits. -/
  denseEnd : l.dense+l.entries ≤ 2^w
  /-- Coordinate cell is addressable. -/
  coordinate : l.header+5 < 2^w
  /-- All cursor positions up to the end are representable. -/
  stream : l.start l.entries < 2^w
  /-- No dense write aliases the coordinate cell. -/
  different : l.header+5 < l.dense ∨ l.dense+l.entries ≤ l.header+5
  /-- The compact input is disjoint from the dense output. -/
  sourceRows : l.start l.entries ≤ l.dense ∨ l.dense+l.entries ≤ l.source
  /-- The compact input is disjoint from the coordinate output. -/
  sourceCoordinate : l.header+5 < l.source ∨ l.start l.entries ≤ l.header+5

/-- Natural input address after the next candidate position. -/
theorem Layout.start_succ (l : Layout) (k : ℕ) :
    l.start (k+1) = l.start k + if upper l.d l.a k then l.rw else 0 := by
  by_cases h : upper l.d l.a k <;> simp [Layout.start,fieldStart,fieldsBefore,h,Nat.add_mul,Nat.add_assoc]

/-- The compact cursor never retreats. -/
theorem Layout.start_mono (l : Layout) : Monotone l.start :=
  monotone_nat_of_le_succ fun k => by rw [l.start_succ]; omega

/-- One dense store extends the exact memory image by a single word. -/
theorem Layout.image_step (l : Layout) (m : ℕ → ℕ) (k : ℕ) :
    Function.update (l.image m k) (l.dense+k) (l.value m k) = l.image m (k+1) := by
  funext addr
  by_cases h : addr = l.dense+k
  · subst addr
    simp [Layout.image]
  · rw [Function.update_of_ne h]
    have eq : l.dense ≤ addr ∧ addr < l.dense+k+1 ↔ l.dense ≤ addr ∧ addr < l.dense+k := by omega
    simp only [Layout.image,← Nat.add_assoc,eq]

/-- Every read in the compact input sees the original word throughout the traversal. -/
theorem Fits.input {l : Layout} {w k addr : ℕ} (room : Fits l w) (m : ℕ → ℕ) (hk : k ≤ l.entries)
    (lo : l.source ≤ addr) (hi : addr < l.start l.entries) : l.image m k addr = m addr := by
  have r := room.sourceRows
  have c := room.sourceCoordinate
  simp [Layout.image,show ¬(l.dense ≤ addr ∧ addr < l.dense+k) by omega,show addr ≠ l.header+5 by omega]

/-- Reader validity and decoded ordinal depend only on the visited compact bits. -/
theorem decoded_congr (m m' : ℕ → ℕ) (base bits count : ℕ) (h : ∀ j < bits, m (base+j) = m' (base+j)) :
    decoded m base bits = decoded m' base bits ∧
    (Cube.SelectorRead.Valid m base bits count ↔ Cube.SelectorRead.Valid m' base bits count) := by
  have he : decoded m base bits = decoded m' base bits := by
    apply congrArg (VPVNP.RAMSerialization.wordBits _).symm
    exact funext fun j => by rw [h j.val j.isLt]
  exact ⟨he,by unfold Cube.SelectorRead.Valid; rw [he]; exact and_congr_left' (forall_congr' fun j =>
    forall_congr' fun hj => by rw [h j hj])⟩

/-- Read primary and secondary metadata; registers 30--34 are also the input
registers for the subsequent column-total computation. -/
def setup : Code := .block [
  readFrame 28 62 63 59, CubeLengths.field 29 2, CubeLengths.field 30 1, CubeLengths.field 31 3,
  CubeLengths.field 32 4, .binary .mul 33 28 28, CubeLengths.field 34 12,
  CubeLengths.field 20 10,CubeLengths.field 21 11,readFrame 22 62 63 63,.constant 62 5,
  .binary .add 22 22 62,readFrame 24 62 63 25,.constant 25 1,.binary .add 24 24 25,
  CubeLengths.field 62 9,.binary .add 24 24 62,.constant 23 0,.copy 41 20,.copy 42 32]

/-- Store the chosen coordinate, advance over its encoded bits, and install the
decoder's width and exclusive bound for the row fields. -/
def beginRows : Code := .block [.store 22 43,.binary .add 24 24 20,.copy 41 21,.binary .add 42 34 25]

/-- Decode the row and column symbol indices from the dense ordinal. -/
def classify : Code := .block [.binary .div 35 23 32,.binary .div 36 35 28,.binary .mod 37 35 28]

/-- A real upper field consumes exactly one width; a lower field only supplies zero. -/
def fieldValue : Code := .ifLt 37 36 (.constant 43 0) (.seq reader (.binary .add 24 24 21))

/-- Store the decoded value or padding zero and advance the dense ordinal. -/
def writeValue : Code := .block [.binary .add 27 30 23,.store 27 43,.binary .add 23 23 25]

/-- One dense table iteration. -/
def step : Code := .seq classify (.seq fieldValue writeValue)

/-- Full fixed instruction sequence for the compact header. -/
def decode : Code := .seq setup (.seq reader (.seq beginRows (.whileLt 23 29 step)))

/-- The public registers retained for column aggregation after the header scan. -/
structure Static (l : Layout) (reg : Reg → ℕ) : Prop where
  /-- Coordinate bit width. -/
  cw : reg 20 = l.cw
  /-- Entry bit width. -/
  rw : reg 21 = l.rw
  /-- Chosen coordinate cell in the secondary header. -/
  chosen : reg 22 = l.header+5
  /-- Unit increment. -/
  one : reg 25 = 1
  /-- Symbol alphabet size. -/
  d : reg 28 = l.d
  /-- Dense loop bound. -/
  count : reg 29 = l.entries
  /-- Row array base. -/
  dense : reg 30 = l.dense
  /-- Total array base. -/
  totals : reg 31 = l.totals
  /-- Direction count. -/
  a : reg 32 = l.a
  /-- Square symbol-row count. -/
  rows : reg 33 = l.d*l.d
  /-- Largest legal entry. -/
  cap : reg 34 = l.cap

/-- The exact registers and prefix memory reached by the traversal. -/
structure State (l : Layout) (old : ℕ → ℕ) (k : ℕ) (z : NatState) : Prop where
  /-- Fixed loop data. -/
  fixed : Static l z.reg
  /-- Current dense entry. -/
  cursor : z.reg 23 = k
  /-- Actual compact-stream pointer. -/
  compact : z.reg 24 = l.start k
  /-- Width of the active row word. -/
  bits : z.reg 41 = l.rw
  /-- Exclusive bound on the active word. -/
  bound : z.reg 42 = l.cap+1
  /-- Image after the first dense entries. -/
  memory : z.mem = l.image old k

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingSetup

/-! # Loading the padding verifier from the genuine RAM frame and powers table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0193 (indirect_eval)

/-- Load all fixed bases, the exponent at the selected axis, and the number of
ordered label pairs. The caller supplies only the original shared frame address. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 3 3,
  readFrame 4 62 63 59, readFrame 7 62 63 56, .binary .mul 5 7 7,
  readFrame 8 62 63 77, readFrame 9 62 63 57, readFrame 11 62 63 91,
  readFrame 12 62 63 88, readFrame 6 62 63 62, readFrame 27 62 63 63,
  SharedRows.indirect 34 5, .binary .add 6 6 34, .load 6 6,
  SharedRows.indirect 24 8, SharedRows.indirect 25 7,
  readFrame 26 62 63 61, readFrame 27 62 63 93, readFrame 28 62 63 94, readFrame 29 62 63 0]

/-- Actual frame, declaration and selected powers-table addresses are representable. -/
structure HeaderFits (w frame : ℕ) (mem : ℕ → ℕ) : Prop where
  frameEnd : frame+94 < 2^w
  declarationEnd : mem (frame+63)+8 < 2^w
  selectedPower : mem (frame+62)+mem (mem (frame+63)+5) < 2^w
  pairs : mem (frame+56)*mem (frame+56) < 2^w

set_option maxHeartbeats 800000 in
/-- The genuine startup instructions populate the register cache from the supplied
memory image, leaving all its words intact. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (room : HeaderFits w frame (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z =>
      (Layout.fromFrame frame (readings m)).Ready z ∧ z.mem=readings m) := by
  obtain ⟨endFrame,header,power,pairs⟩ := room
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 94) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [atFrame]; omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at endFrame
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,readFrame_fixedEval,SharedRows.indirect,NatState.ofWords,atFrame,addressOpFits,addressOp,hw,fs]
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [Layout.Ready,Layout.fromFrame,Layout.count,setup,Code.block,Code.fixedEval,
    Code.evalNat,readFrame_fixedEval,indirect_eval,NatState.ofWords,atFrame,addressOp]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end
