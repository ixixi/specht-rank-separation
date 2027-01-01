module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0210
public import OAI.Computability.BorderVNP.PlaneProof.S0118
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0079

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedBurst

/-! # Reading the real burst argument before a trusted native private call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open RAMSerialization (WordRecord)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0118 (burstClock)

variable {Q Γ : Type} {p reg k routines m g w H : ℕ}
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (mark : Fin routines → Γ)
local notation "SitePort" => TeamSite.Port reg k ((m+1)*g)
local notation "FullPort" => TeamClocked.Port (Layout.Port reg k ((m+1)*g))

/-- The guarded word-gather fragment on the regular work bank, cut exactly at
the private machine entry and reusable by both the integer and field processors. -/
theorem regular_burst_gather (sg : Option Bool) (j : Fin routines) (addr len : Fin reg) (pc : Fin p)
    {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))} {base : Stacks SitePort}
    (h : Work.Ready hw H rs base)
    (start length tick cap : Word w)
    (address : base (isa (.reg addr)) = wordBits start)
    (count : base (isa (.reg len)) = wordBits length)
    (stamp : base (.clock .stamp) = wordBits tick)
    (maxBurst : base (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    (suffix : List Bool) :
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (regular P lib mark)) t
        (.clock sg (.exit (.callback (.call j addr len pc))),TeamBurstProbe.choices vs++suffix)
        base (.privateCall sg j pc (.load .start),suffix) out ∧
      Work.Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs) out ∧
      out ∘ Port.clock = base ∘ Port.clock := by
  let s := base
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m+1) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m+1) (g := g) sg j pc (.load .start)
  have ready := h.burstReady addr len address count stamp maxBurst
  obtain ⟨t,u,ht,run,step,raw,marks,width,saved,regs,st,cap',guard,high⟩ :=
    TeamBurstCallback.replay_callback (regular P lib mark) Loop.burstPort Loop.burstPort_injective label resume
      (fun _ => rfl) s ready legal free vs hv suffix
  rw [installStacks_eq Loop.burstPort_injective s (s ∘ Loop.burstPort) (fun _ => rfl), Work.installBurst] at run
  refine ⟨t+1,Work.withBurst s u,by omega,.cons (.goto rfl) run,?_,burstClock s u regs st cap'⟩
  refine ⟨?_,step.scratch,step.lifted,step.buffer,step.fields,?_,
    raw.trans (TeamBurstProbe.bytes_eq_inputBits _),h.temp,h.tracks⟩
  · intro i
    cases i with
    | address => rw [show Work.withBurst s u (probe (.operand .address)) = _ from step.address,length_wordBits]
    | tick => rw [show Work.withBurst s u (probe (.operand .tick)) = _ from step.time,length_wordBits]
    | before => rw [show Work.withBurst s u (probe (.operand .before)) = [] from step.before]; simp
    | after => rw [show Work.withBurst s u (probe (.operand .after)) = [] from step.after]; simp
  · intro aux
    cases aux with
    | reverse => change (u (.step .privateReverse)).length ≤ w; rw [show u (.step .privateReverse) = [] from step.bytes]; simp
    | marks => change (u (.step .marks)).length ≤ w; simp [marks]
    | width => change (u (.step .width)).length ≤ w; simp [width]
    | saved => change (u (.step .saved)).length ≤ w; simp [saved]
    | high => change (u .high).length ≤ w; simp [high]
    | guard i =>
      change (u (.guard i)).length ≤ w
      rw [guard]
      cases i with
      | length => change (base (isa (.reg len))).length ≤ w; simp [count]
      | address => exact h.aux (.guard .address)
      | cap => exact h.aux (.guard .cap)
      | _ => exact Nat.zero_le _

/-- The true timed site gathers every old-word bit in order and reaches its genuine
private entry. The checked record suffix, registers, and stacks outside the site
work bank are all determined at this point. -/
theorem burst_gather (last : Bool) (sg : Option Bool) (j : Fin routines) (addr len : Fin reg) (pc : Fin p)
    {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))} {base : Stacks FullPort}
    (h : Work.Ready hw H rs (base ∘ TeamClocked.Port.user ∘ Layout.site))
    (start length tick cap : Word w)
    (address : base (.user (Layout.site (isa (.reg addr)))) = wordBits start)
    (count : base (.user (Layout.site (isa (.reg len)))) = wordBits length)
    (stamp : base (.user (Layout.site (.clock .stamp))) = wordBits tick)
    (maxBurst : base (.user (Layout.site (.clock .maxBurst))) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    (suffix : List Bool) :
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (code P lib mark)) t
        (.site (.block (.loop last (.clock sg (.exit (.callback (.call j addr len pc)))))),TeamBurstProbe.choices vs++suffix)
        base (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),suffix) out ∧
      Work.Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs)
        (out ∘ TeamClocked.Port.user ∘ Layout.site) ∧
      out ∘ TeamClocked.Port.user ∘ Layout.site ∘ Port.clock = base ∘ TeamClocked.Port.user ∘ Layout.site ∘ Port.clock ∧
      ∀ x, (∀ a : SitePort, TeamClocked.Port.user (Layout.site a) ≠ x) → out x = base x := by
  obtain ⟨t,out,cost,run,bank,clock⟩ := regular_burst_gather P lib mark sg j addr len pc h
    start length tick cap address count stamp maxBurst legal free vs hv suffix
  let bank' := installStacks loopPort base out
  have image : bank' ∘ TeamClocked.Port.user ∘ Layout.site = out := funext (installStacks_at loopPort_injective base out)
  refine ⟨t,bank',cost,regular_lift P lib mark last base run,image ▸ bank,?_,fun x hx => installStacks_outside _ _ hx⟩
  change (bank' ∘ TeamClocked.Port.user ∘ Layout.site) ∘ Port.clock = _
  rw [image]
  exact clock

/-- A failed range guard halts at the real timed site's rejecting label without consuming choices. -/
theorem burst_reject (last : Bool) (sg : Option Bool) (j : Fin routines) (addr len : Fin reg) (pc : Fin p)
    {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))} {base : Stacks FullPort}
    (h : Work.Ready hw H rs (base ∘ TeamClocked.Port.user ∘ Layout.site))
    (start length tick cap : Word w)
    (address : base (.user (Layout.site (isa (.reg addr)))) = wordBits start)
    (count : base (.user (Layout.site (isa (.reg len)))) = wordBits length)
    (stamp : base (.user (Layout.site (.clock .stamp))) = wordBits tick)
    (maxBurst : base (.user (Layout.site (.clock .maxBurst))) = wordBits cap)
    (bad : ¬ (length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)) (suffix : List Bool) :
    ∃ t ≤ 1+TeamBurstCallback.rejectCost w, ∃ out,
      let q : Label P Q m g := .site (.block (.loop last (.burst sg j addr len pc (.entry TeamBurstEntry.rejection))))
      StackRuns (replay (code P lib mark)) t
        (.site (.block (.loop last (.clock sg (.exit (.callback (.call j addr len pc)))))),suffix)
        base (q,suffix) out ∧ code P lib mark q = .halt false := by
  let s := base ∘ loopPort
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m+1) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m+1) (g := g) sg j pc (.load .start)
  obtain ⟨t,ht,b,run,halt⟩ := TeamBurstCallback.start_invalid_label (regular P lib mark) Loop.burstPort
    Loop.burstPort_injective label resume (fun _ => rfl) s (h.burstReady addr len address count stamp maxBurst) bad
  rw [installStacks_eq Loop.burstPort_injective s ((base ∘ TeamClocked.Port.user ∘ Layout.site) ∘ Loop.burstPort) (fun _ => rfl)] at run
  have lift := regular_lift P lib mark last base (replay_segment run suffix)
  refine ⟨t+1,by omega,_,.cons (.goto rfl) lift,?_⟩
  change ((((regular P lib mark (label (.entry TeamBurstEntry.rejection))).rename Endpoint.Port.site
    (Endpoint.Label.loop last)).rename Processor.endpoint Processor.Label.block).rename TeamClocked.Port.user Label.site) =
    .halt false
  rw [halt]; rfl

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedFrame

/-! # Framing the repeated timed callback in the physical site bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape TeamPrivateFragment
variable {r k m g : ℕ}
private abbrev Full := Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Every stack outside the RAM work ports agrees after a complete callback. -/
def Framed (a b : Full (r:=r) (k:=k) (m:=m) (g:=g)) : Prop :=
  ∀ p, (∀ j, loopPort (m:=m) (g:=g) j ≠ p) → b p = a p

theorem Framed.refl (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) : Framed b b := fun _ _ => rfl

theorem Framed.trans {x y z : Full (r:=r) (k:=k) (m:=m) (g:=g)} (h : Framed x y) (j : Framed y z) :
    Framed x z := fun p outside => (j p outside).trans (h p outside)

theorem Framed.meter {x y : Full (r:=r) (k:=k) (m:=m) (g:=g)} {N : ℕ} (h : Framed x y)
    (meter : MeterReady x N) : MeterReady y N :=
  ⟨(h _ (by simp [loopPort])).trans meter.1, (h _ (by simp [loopPort])).trans meter.2.1,
    (h _ (by simp [loopPort])).trans meter.2.2.1, (h _ (by simp [loopPort])).trans meter.2.2.2⟩

/-- Every deterministic phase that touches only RAM ports preserves the same frame. -/
theorem framed_install (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) (s : Stacks (Port r k ((m+1)*g))) :
    Framed b (installStacks loopPort b s) := fun _ absent => installStacks_outside b s absent

/-- Read back the exact RAM work bank at the end of an ordinary installed phase. -/
theorem loop_install (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) (s : Stacks (Port r k ((m+1)*g))) :
    installStacks loopPort b s ∘ loopPort = s := funext (installStacks_at loopPort_injective b s)

/-- The timed native cleanup erases the private burst and all tracks of the RAM work
bank, retaining its previously constructed records and all remaining registers. -/
theorem returned_loop (b : Full (r:=r) (k:=k) (m:=m) (g:=g)) (N : ℕ) :
    installStacks (TeamPrivateMeterCall.wired r k m g) b (TeamPrivateMeterCall.finished N) ∘ loopPort =
      Work.clearPrivate (b ∘ loopPort) := by
  rw [← Work.installPrivate (m:=m+1) (g:=g)]
  funext p
  by_cases present : ∃ j : TeamPrivateInput.NativePort (m+1) g, privateTape j = p
  · obtain ⟨j,rfl⟩ := present
    exact (installStacks_at (TeamPrivateMeterCall.wired_injective r k m g) b
      (TeamPrivateMeterCall.finished N) (.native j)).trans
      (installStacks_at privateTape_injective (b ∘ loopPort) (fun _ => []) j).symm
  · have absent : ∀ j, TeamPrivateMeterCall.wired r k m g j ≠ loopPort p := by
      rintro (_ | _ | _ | _ | j) eq <;> first | cases eq |
        exact present ⟨j,loopPort_injective eq⟩
    exact (installStacks_outside _ _ absent).trans (installStacks_outside (b ∘ loopPort) (fun _ => []) (not_exists.mp present)).symm

/-- The physically restored unary template and empty reset scratch make the completed
native call preserve the entire external caller frame. -/
theorem returned_frame {b : Full (r:=r) (k:=k) (m:=m) (g:=g)} {N : ℕ} (h : MeterReady b N) :
    Framed b (installStacks (TeamPrivateMeterCall.wired r k m g) b (TeamPrivateMeterCall.finished N)) := by
  intro p outside
  by_cases seen : ∃ j, TeamPrivateMeterCall.wired r k m g j = p
  · obtain ⟨j,rfl⟩ := seen
    rw [installStacks_at (TeamPrivateMeterCall.wired_injective r k m g)]
    cases j with
    | template => exact h.1.symm
    | copyScratch => exact h.2.1.symm
    | meterRaw => exact h.2.2.1.symm
    | meterScratch => exact h.2.2.2.symm
    | native j => exact (outside (privateTape j) rfl).elim
  · exact installStacks_outside _ _ (not_exists.mp seen)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionLastWriteLayout

/-! # Last writers from disjoint allocated destination intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0148 (dest_ne_cursor)

variable {w : ℕ}

private theorem writes_iff_mem (mode : Role) (s : Bank w) (a : ℕ) :
    mode.writes s a ↔ ∃ d ∈ mode.destinations, a = (s d + s 16).val := by
  cases mode <;> simp [Role.writes,Role.destinations,or_and_right,exists_or]

/-- For a fitted slot, the actual write set is the list of selected destination bases
translated by the ordinary natural offset. -/
theorem Role.writes_bitBank_iff (mode : Role) (r : Range w) (team : Word w) {k a : ℕ}
    (hk : k < r.width.val)
    (fit : ∀ d ∈ mode.destinations, (r.bank team d).val + r.width.val ≤ 2^w) :
    mode.writes (r.bitBank team k) a ↔ ∃ d ∈ mode.destinations, a = (r.bank team d).val + k := by
  rw [writes_iff_mem]
  have addr (d : Reg) (hd : d ∈ mode.destinations) :
      (r.bitBank team k d + r.bitBank team k 16).val = (r.bank team d).val + k := by
    have room := fit d hd
    simp only [Range.bitBank,Function.update_of_ne (dest_ne_cursor hd),Function.update_self,
      Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (hk.trans r.width.isLt),Nat.mod_eq_of_lt (by omega :
        (r.bank team d).val + k < 2^w)]
  exact ⟨fun ⟨d,hd,h⟩ => ⟨d,hd,h.trans (addr d hd)⟩,
    fun ⟨d,hd,h⟩ => ⟨d,hd,h.trans (addr d hd).symm⟩⟩

/-- An allocated read-only cell is absent from every selected in-range bit handler's
physical write set. -/
theorem Range.protectsCell.not_writes {r : Range w} {team : Word w} {a k : ℕ}
    (protect : r.protectsCell team a) {mode : Role} (sel : r.selected team = some (some mode))
    (hk : k < r.width.val) : ¬mode.writes (r.bitBank team k) a := by
  rw [mode.writes_bitBank_iff r team hk (fun d hd => (protect mode sel d hd).1)]
  rintro ⟨d,hd,h⟩
  have := (protect mode sel d hd).2
  omega

/-- Natural interval layout certifies the last writer of a consumer slot. A co-located
wire may use exactly the same base for its two destinations. Every other destination in
the row must be disjoint from the nominated span, and subsequent rows must protect the slot. -/
theorem LastWrite.of_intervals {rows : ℕ → Range w} {team : Word w} {count i : ℕ}
    {mode : Role} {j a : ℕ} (row_lt : i < count) (slot_lt : j < (rows i).width.val)
    (sel : (rows i).selected team = some (some mode)) (d : Reg) (hd : d ∈ mode.destinations)
    (address : a = ((rows i).bank team d).val + j)
    (fit : ∀ e ∈ mode.destinations, ((rows i).bank team e).val + (rows i).width.val ≤ 2^w)
    (apart : ∀ e ∈ mode.destinations,
      ((rows i).bank team e).val = ((rows i).bank team d).val ∨
      ((rows i).bank team e).val + (rows i).width.val ≤ ((rows i).bank team d).val ∨
      ((rows i).bank team d).val + (rows i).width.val ≤ ((rows i).bank team e).val)
    (later : ∀ n, i < n → n < count → (rows n).protectsCell team a) :
    LastWrite rows team count i mode j a := by
  refine ⟨row_lt,slot_lt,sel,(mode.writes_bitBank_iff (rows i) team slot_lt fit).mpr ⟨d,hd,address⟩,?_,?_⟩
  · intro k hjk hk
    rw [mode.writes_bitBank_iff (rows i) team hk fit]
    rintro ⟨e,he,ha⟩
    have := apart e he
    omega
  · intro n hin hn next hnext k hk
    exact (later n hin hn).not_writes hnext hk

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedLabelWords

/-! # Winning labels and incoming demands in the actual two-stage native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical

/-- Recover both per-cell tables from the actual label/interval return. Its
second pass writes the directed-pair widths and cable ordinals above both
of these earlier arrays. -/
theorem labelDirectoryWords_of_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es out final}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m es out final)
    (fit : LabelPrefixFits (pub 0).val w (readings m)) :
    let before := readings m
    let base := (pub 0).val
    let dir := LabelIndex.layout base before
    let lab := before (base+48)
    dir.data+dir.cells ≤ before (base+57) →
      GroupWeights.DirectoryWords dir before fit.endpoints (dir.labels-1) lab (readings final) := by
  intro before base dir lab demandsLow
  obtain ⟨u,mid,fs,gs,_,chooser,intervals⟩ := Runs.seq_iff.mp run
  let l := NativeIntervals.chooserLayout dir base lab (before (base+57)) (before (base+58))
  have positive : 0 < dir.labels := fit.positive
  have frame : base+58 < lab := fit.frame
  have heads : lab+dir.cells ≤ dir.heads := fit.heads
  have hz : dir.labels = (dir.labels-1)+1 := by omega
  have tables := GroupWeights.native_directory_words pub mac (dir.labels-1) s m fit.endpoints fit.allocated hz
    heads (by omega : base+56 < dir.heads) fit.means fit.envelope
  have words := ((tables.asTest LabelIndex.directoryProgram_deterministic).sound chooser).2
  obtain ⟨log,t,mt,computed,_,_,_,below⟩ := LabelIndex.native_table_codes pub mac (dir.labels-1) s m
    fit.endpoints fit.allocated hz heads (by omega : base+56 < dir.heads) fit.means fit.envelope
  obtain ⟨_,_,eq⟩ := chooser.unique_of_deterministic LabelIndex.directoryProgram_deterministic computed
  have keep (x : ℕ) (hx : x < lab) : readings mid x = before x := by
    rw [eq]
    exact congrArg Fin.val (below x hx)
  have bound (j : Fin dir.cells) : readings mid (lab+j.val) < dir.labels := by
    have h := words.labels j
    change readings mid (lab+j.val) = _ at h
    rw [h]
    exact (tableCodes dir before fit.endpoints (dir.labels-1) j).isLt.trans_le (by omega)
  have room := NativeIntervals.chooser_interval_fits dir before (readings mid) base lab l.widths l.ordinals w
    fit.endpoints keep bound positive fit.cables frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have fields : l.Fields (readings mid) := ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),
    field 56 (by decide),field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨trace,z,last,actual,_,_,image⟩ := NativeIntervals.run_prepare pub mac l u mid room rfl fields
  obtain ⟨_,_,res⟩ := intervals.unique_of_deterministic (by decide) actual
  rw [res]
  have result : l.Image (readings mid) l.count (readings last) := image
  have ord : l.widths+dir.labels^2 ≤ l.ordinals := fit.ordinals
  have labelsLow : lab+dir.cells ≤ l.widths := fit.widths
  change dir.data+dir.cells ≤ l.widths at demandsLow
  apply words.congr
  · intro c
    have hc : c.val < dir.cells := c.isLt
    exact result.outside (lab+c.val) (by omega) (by omega)
  · intro c
    have hc : c.val < dir.cells := c.isLt
    exact result.outside (dir.data+c.val) (by omega) (by omega)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalBranches

/-! # The two branches of the finite-field team count

A unit path passes on precisely the all-zero exterior assignment. Every fully
assigned expansion term has its own unique exterior assignment, proved by the
native routing checks. This counts terms independently even if different terms
have the same field weight, and permits rejecting zero-weight assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open TeamContraction Routing
open scoped BigOperators Classical

variable {F ι : Type*} [Field F] {R r t d link inner n w : ℕ} {Edge : Type}
  {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}

/-- The branch value of one completely assigned term. The separate unit choice
contributes the multiplicative unit of the actual finite output field. -/
def branchWeight (value : ι → F) : Option ι → F := Option.elim' 1 value

/-- All physical guards for one branch. The finite obstruction fixes its pin
throughout, so the unit path only checks the zero exterior words. -/
def branchPasses (layout : ι → WireLayout (R+1) r link)
    (S : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (b : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (ext : Exterior R r link → Bool) :
    Option ι → Prop :=
  Option.elim' (∀ team, LocalUnit team pin pin ext)
    (fun i => (S i ext).Passes (b i) (header i) (high i) (payload i))

/-- The native routing guards contribute one unit branch and one copy of every
weighted expansion term in the finite field. -/
theorem sum_branches [Fintype ι] (hw : 0 < w) (layout : ι → WireLayout (R+1) r link)
    (S : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (b : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F) :
    (∑ ext : Exterior R r link → Bool, ∑ tag : Option ι,
      if branchPasses layout S b header high payload ext tag then branchWeight value tag else 0) = 1 + ∑ i, value i := by
  let zero : Exterior R r link → Bool := fun _ => false
  have unit (ext : Exterior R r link → Bool) :
      (if branchPasses layout S b header high payload ext none then branchWeight value none else 0) =
      if ext = zero then 1 else 0 := by
    have he : branchPasses layout S b header high payload ext none ↔ ext = zero := by
      change (∀ team, LocalUnit team pin pin ext) ↔ _
      rw [forall_localUnit]
      simp [zero]
    by_cases hz : ext = zero
    · rw [ite_eq_left (he.mpr hz),ite_eq_left hz]
      rfl
    · rw [ite_eq_right (fun h => hz (he.mp h)),ite_eq_right hz]
  have term (ext : Exterior R r link → Bool) (i : ι) :
      (if branchPasses layout S b header high payload ext (some i) then branchWeight value (some i) else 0) =
      if (S i ext).Passes (b i) (header i) (high i) (payload i) then value i else 0 := rfl
  simp only [Fintype.sum_option,unit,term,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Fintype.sum_ite_eq' zero (fun _ => (1 : F)))
    (sum_expansion_snapshots hw layout S b header high payload value)

/-- A weight-preserving bijection on the nonzero trace and accepted branch tuples
identifies their sums. Arbitrarily many rejecting or zero-weight paths are allowed. -/
theorem sum_of_branch_decode {P T : Type*} [Fintype P] [Fintype T]
    (output : P → F) (pass : T → Prop) (value : T → F)
    (decode : {p : P // output p ≠ 0} ≃ {tag : T // pass tag ∧ value tag ≠ 0})
    (exactValue : ∀ p, output p.val = value (decode p).val) :
    ∑ p, output p = ∑ tag, if pass tag then value tag else 0 := by
  have nonzero : ∑ p, output p = ∑ p : {p : P // output p ≠ 0}, output p.val := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun p => output p ≠ 0) output
    have hz (p : {p : P // ¬ output p ≠ 0}) : output p.val = 0 := not_not.mp p.property
    simpa only [hz, Finset.sum_const_zero, add_zero] using h.symm
  let read (tag : T) := if pass tag then value tag else 0
  have reduce : ∑ tag : T, read tag = ∑ tag : {tag : T // pass tag ∧ value tag ≠ 0}, value tag.val := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun tag => pass tag ∧ value tag ≠ 0) read
    have yes (tag : {t : T // pass t ∧ value t ≠ 0}) : read tag.val = value tag.val :=
      ite_eq_left tag.property.1
    have no (tag : {t : T // ¬ (pass t ∧ value t ≠ 0)}) : read tag.val = 0 := by
      by_cases hpass : pass tag.val
      · exact (ite_eq_left hpass).trans (not_not.mp (fun hn => tag.property ⟨hpass,hn⟩))
      · exact ite_eq_right hpass
    simpa only [yes,no,Finset.sum_const_zero,add_zero] using h.symm
  exact nonzero.trans ((Fintype.sum_equiv decode _ _ exactValue).trans reduce.symm)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupDirectoryBalances

/-! # Balanced incoming loads on the native seven-word delivery array

Sparse row placement may introduce holes and move zero-width entries to dummy
destinations. After decoding the chosen label words, every actual delivery
still contributes its exact width to the same bin as the original network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex Finset

variable {l : GroupWeights.Layout} {dir : LabelIndex.Layout} {before : ℕ → ℕ} {ep : Endpoints dir before}
variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {A : Type*} [Fintype A]

/-- The grouped directory's incoming-label bound follows from the physical
packed network and the actual sparse cable and delivery row placement. -/
theorem directory_data_balanced (N : Network D P bits) (cell : N.Site → Cell)
    (recv : A → Cell) (w : A → ℕ) (cellNum : Cell ≃ Fin dir.cells)
    {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount} {dataOrd : A ↪ Fin dir.deliveryCount}
    (placement : RowPlacement (networkRows N cell recv w) (fromTables dir before ep)
      cellNum (edgeOrd.sumMap dataOrd)) (cells : l.cells = dir.cells)
    (n : ℕ) (hd : 0 < l.groups) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (l.groups^(n+1))) (u : Label (n+1) l.groups) :
    let widths := fun j : Fin dir.deliveryCount => (deliveryAt dir before j.val).2
    Balancing.load (Balancing.datum (fun j : Balancing.Bits widths => directoryRecv cells ep j.1) u)
      (directoryLabel cells hd ep n) ≤ 4*W/((l.groups^(n+1) : ℕ) : ℝ) := by
  intro widths
  let label := fun c : Cell => decodeProduct n l.groups hd
    (tableCodes dir before ep (l.groups^(n+1)-1) (cellNum c))
  have trueBound := (tableCodes_balanced N cell recv w dir before ep cellNum placement n l.groups hd budget).2 u
  have shift : (∑ a, if label (recv a) = u then (w a : ℝ) else 0) =
      ∑ j, if directoryLabel cells hd ep n (directoryRecv cells ep j) = u then (widths j : ℝ) else 0 := by
    apply Fintype.sum_of_injective dataOrd dataOrd.injective
    · intro j miss
      have unused := placement.unused (.inr j) (by
        rintro ⟨e|a,eq⟩
        · contradiction
        · exact miss ⟨a,Sum.inr.inj eq⟩)
      change widths j = 0 at unused
      simp [unused]
    · intro a
      have atRow := placement.live (.inr a)
      change rowEquivalent (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (widths (dataOrd a)))
        (.delivery (cellNum (recv a)) (w a)) at atRow
      rcases atRow with eq | ⟨zrow,zorig⟩
      · obtain ⟨cellEq,widthEq⟩ := Traffic.delivery.inj eq
        have he : finCongr cells (directoryRecv cells ep (dataOrd a)) = cellNum (recv a) :=
          Fin.ext (congrArg Fin.val cellEq)
        simp only [directoryLabel,he,widthEq,label]
      · change widths (dataOrd a) = 0 at zrow
        change w a = 0 at zorig
        simp [zrow,zorig]
  rw [datum_load_eq_widths (directoryLabel cells hd ep n) (directoryRecv cells ep) widths u,← shift]
  rw [← datum_load_eq_widths label recv w u]
  exact trueBound

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentBucketWordImage

/-! # Every memory word after the stable fragment bucket

The bucket program writes two header words per cell, three fragment fields
per sorted row, and a cursor per cell. This gives a single computed RAM image
for the following task builder, including the words outside all three tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA

variable (l : Layout) (tag : Fin l.rows → Fin l.cells) (fields : Fin l.rows → Fin 3 → ℕ)

/-- Complete physical output of the stable bucket, as a function of the input
memory, the directed owner tags and the three actual fragment fields. -/
def Layout.wordImage (before : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : l.pairs ≤ a ∧ a < l.pairs+2*l.cells then
    let c : Fin l.cells := ⟨(a-l.pairs)/2,by omega⟩
    if (a-l.pairs)%2=0 then start tag c.val else count tag c
  else if h : l.triples ≤ a ∧ a < l.triples+3*l.rows then
    let i : Fin l.rows := ⟨(a-l.triples)/3,by omega⟩
    let j : Fin 3 := ⟨(a-l.triples)%3,Nat.mod_lt _ (by decide)⟩
    fields ((dest tag).symm i) j
  else if h : l.cursors ≤ a ∧ a < l.cursors+l.cells then
    let c : Fin l.cells := ⟨a-l.cursors,by omega⟩
    start tag c.val + count tag c
  else before a

/-- The native bucket result fixes the complete word memory used by all
subsequent stages, including when either of the output tables is empty. -/
theorem Result.memory {before after : NatState} (result : Result l tag fields before after) :
    after.mem = l.wordImage tag fields before.mem := by
  funext a
  unfold Layout.wordImage
  split
  · rename_i h
    let c : Fin l.cells := ⟨(a-l.pairs)/2,by omega⟩
    split
    · rename_i even
      have pos : l.pairs+2*c.val=a := by dsimp [c]; omega
      exact (congrArg after.mem pos.symm).trans (result.starts c)
    · rename_i odd
      have pos : l.pairs+2*c.val+1=a := by dsimp [c]; omega
      exact (congrArg after.mem pos.symm).trans (result.counts c)
  · rename_i noHeader
    split
    · rename_i h
      let i : Fin l.rows := ⟨(a-l.triples)/3,by omega⟩
      let j : Fin 3 := ⟨(a-l.triples)%3,Nat.mod_lt _ (by decide)⟩
      have word := result.fields ((dest tag).symm i) j
      rw [Equiv.apply_symm_apply] at word
      have pos : l.triples+3*i.val+j.val=a := by dsimp [i,j]; omega
      exact (congrArg after.mem pos.symm).trans word
    · rename_i noTriple
      split
      · rename_i h
        let c : Fin l.cells := ⟨a-l.cursors,by omega⟩
        have pos : l.cursors+c.val=a := by dsimp [c]; omega
        exact (congrArg after.mem pos.symm).trans (result.cursors c)
      · rename_i noCursor
        apply result.other
        all_goals unfold Outside; omega

end FragmentBucket

end BorderVNP
end Computability
end OAI

end
