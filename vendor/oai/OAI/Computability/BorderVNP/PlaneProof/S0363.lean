module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0353
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0294
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0339

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProfileGeometry

/-! # The finite-field wide startup reads the actual adaptive pack profile

The finite prefix carries the branch bit, profile and ordinary public declaration. Its
secondary frame is striped across all processors, including a single-processor batch.
The same true pin and geometry program is then run on the populated memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM VerifierNetwork TeamContraction ProcessorSlots Routing RoutingISA RoutingISA.Pins
open RoutingISA.Evaluator JointHeader GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit

/-- All finite-mode declarations are carried in the auxiliary bit bank. The profile is
immediately after the mode bit, and the unused suffix of the full header is zero. -/
def profileHeader {reserve : ℕ} (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ) :=
  padded (true :: (List.ofFn profile ++ decl)) extra

private theorem profileHeader_eval {reserve teams : ℕ} (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ) :
    profileHeader profile decl extra =
      padded (evaluation (List.ofFn profile++decl) 0 (fun (_ : Fin teams) (i : Fin 0) => i.elim0)) extra := by
  simp [profileHeader,evaluation,spelling,DiagonalTallyRAM.broadcast]

/-- The verified wide boot and branch copy at the exact state on which profile validation
runs. Resident low words include the actual pin assignment for that very path. -/
def CheckedProfileBoot {R r t d link inner n W o : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ib hb sb header dst : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (count : ℕ) (extension : Fin 81 → Word W) (bits : List Bool) (ok : Prop) (clock fresh dest : ℕ) (words : Fin o → ℕ) : Prop :=
  let f := G.transferFrame u header dst
  let loc := G.pinLayout u ib hb sb
  ∃ (snap : BootSnapshot G u pin ext ib hb sb header dst wideStartup pub mac bank)
    (events : List (TeamRAM.Event W)) (ready : Bank W) (saved : Memory W),
    traceCost snap.events ≤ wideStartupBudget W count ∧ Runs pub mac readBroadcast snap.registers snap.mem events ready saved ∧
    traceCost events ≤ f.readTicks ∧ f.Stable (readings ready) ∧ (saved dst).val = 1 ∧
    (∀ i : Fin 31, saved ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, saved ((pub 0).val+31+i.val) = extension i) ∧ JointHeader.FlatAt saved dst bits ∧
    ProfilePaths pinGeometry loc.guessWidth pub mac (Function.update ready 10 (saved dst)) saved ok clock dest words
      (fun guess after => ∀ i < fresh, after i = preparedMemory loc (extendGuess guess) saved loc.count i)

section

variable {reserve o b W : ℕ}
variable {R r literal d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r literal d link inner n Edge) (L : WireLayout (R+1) r link)
variable (t : Table (Fin reserve ⊕ Fin 0) o b)
variable (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ)
local notation "bits" => profileHeader profile decl extra
local notation "table" => t
variable (extBits : Exterior R r link → Bool)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ib hb sb dst : ℕ)
local notation "loc" => G.pinLayout u ib hb sb
local notation "f" => G.transferFrame u L.header dst
local notation "F" => G.processorFields u pin extBits ib hb sb
variable (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (A : AdviceLayout)
variable (pre : List (Word W)) (old : Fin 81 → Word W) (fresh off ell : ℕ)
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extension" => Allocation.fields old fresh reserve (Table.size table) o b off ell
local notation "boot" => FiniteBoot.bootStripe A f (pre.length+81)
local notation "codeBits" => serialized (packet (w := W) fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (profileSources f))
variable (D : Packing.Directory.Layout) (head free : ℕ) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 3500 in
/-- Run the wide boot and common broadcast, then check the actual serialized
geometry table. The result retains all native register, header and low-memory
readbacks, for every returning private pin trace. -/
theorem wide_table_boot (length : (bits).length = L.header)
    (common : ∀ j, (L.exteriorEquiv extBits).broadcast j = headerBits bits length)
    (scalar : PacketFrame loc f A pre.length W (fun _ => 0) (operand pub)) (fit : (f).Fits W (pub 0).val)
    (count : A.count = (pre.length+81)*W) (bootRoom : A.offset+FiniteBoot.width A.count (f).processors ≤ (f).literal)
    (space : ExtendedFrame.Fits W (pub 0).val A.dst pre.length)
    (image : JointImage D head free boot st (serialized (pre++List.ofFn extension)) codeBits strings u.val F)
    (frameEnd : (pub 0).val+112 ≤ dst) (profileEnd : dst+1+reserve ≤ fresh)
    (width : b ≤ W) (positive : 0 < ell) (literalRoom : off+ell ≤ (f).literal)
    (capacity : GeometryOutput.packetCount reserve (table).size o b*W ≤ (f).processors*ell)
    (stop : Allocation.stop fresh reserve (table).size o b W < 2^W)
    (inputClear : PinClear loc 0 (F).header.length) (frameClear : PinClear loc (pub 0).val 112)
    (headerClear : PinClear loc dst (bits).length) (pinWidth : (loc).width ≤ (loc).count) (loopFit : LoopFits W loc) :
    let ok := GeometryOutput.validBit t (Sum.elim profile Fin.elim0)=true
    CheckedProfileBoot G u pin extBits ib hb sb L.header dst pub mac bank A.count extension bits ok
      ((pinSetup.slots+17*(loc).count+1)+GeometryAdviceRate.ticks (table).size reserve o b W) fresh
      (Allocation.dest fresh reserve (table).size o b) (nativeTableWords t profile) := by
  intro ok
  obtain ⟨snap,frame,extAt,coreAt,paid⟩ := wideBootSnapshot_fields G u pin extBits ib hb sb L.header dst pub mac bank A pre extension
    D head free st codeBits strings scalar fit count bootRoom space image
  have hw : 0 < W := by
    have bound : 1 < 2^W := (by omega : 1 ≤ (pub 0).val+112).trans_lt space.frameBound
    by_contra! bad; rw [Nat.eq_zero_of_le_zero bad] at bound; omega
  obtain ⟨events,ready,saved,read,time,stable,copied,values⟩ :=
    JointHeader.native_copy L G u pin extBits bits length common
      ib hb sb dst pub mac snap.registers snap.mem hw snap.input frame.broadcast fit
  have flat := flatAt_of_values hw saved dst bits values
  have mode := values ⟨0,by simp [profileHeader,padded]⟩
  have modeOne : (saved dst).val = 1 := by simpa [profileHeader,padded,NatState.ofWords,readings] using mode
  have keep (i : ℕ) (hi : i < dst) : saved i = snap.mem i := by
    apply Fin.ext
    exact (congrFun copied i).trans ((f).copied_before _ _ _ hi)
  have frameKeep (i : ℕ) (hi : i < 112) : saved ((pub 0).val+i) = snap.mem ((pub 0).val+i) := keep _ (by omega)
  have core (i : Fin 31) : saved ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) :=
    (frameKeep _ (by have := i.isLt; omega)).trans (coreAt i)
  have ext (i : Fin 81) : saved ((pub 0).val+31+i.val) = extension i :=
    (keep _ (by have := i.isLt; omega)).trans (extAt i)
  have seen : (F).ContainsInput saved := by
    have before : (F).header.length ≤ (pub 0).val := by rw [Pins.ProcessorFields.header_length,scalar.input_extent]; exact fit.input
    exact fun a ha => (keep _ (by omega)).trans (snap.input a ha)
  let rp : ReferencePacket W d := ⟨pre,extension,pin⟩
  let claims : Fin (R+1) → Fin 0 → ℕ := fun _ i => i.elim0
  have hp : ProfileOperands F f A rp pub (padded (evaluation (List.ofFn profile++decl) 0 claims) extra) saved := by
    refine ⟨seen,frame.congr (fun i hi => congrArg Fin.val (frameKeep i (by omega))),ext,?_⟩
    exact (profileHeader_eval (teams := R+1) profile decl extra) ▸ flat
  have alloc : ProfileAllocation F f rp pub D head free u.val boot (serialized (pre++List.ofFn extension)) strings table fresh off ell old :=
    ⟨image,rfl,fit,frameEnd,profileEnd,width,positive,literalRoom,capacity,stop⟩
  have headerClear' : PinClear loc dst (padded (evaluation (List.ofFn profile++decl) 0 claims) extra).length :=
    (profileHeader_eval (teams := R+1) profile decl extra) ▸ headerClear
  exact ⟨snap,events,ready,saved,paid,read,time,stable,modeOne,core,ext,flat,
    profile_paths_table t F f A rp pub mac (Function.update ready 10 (saved dst)) saved
      profile decl 0 extra claims hp D head free u.val boot (serialized (pre++List.ofFn extension)) strings
      fresh off ell old alloc inputClear frameClear headerClear' pinWidth loopFit⟩

end

variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b W : ℕ}
variable {R r literal d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r literal d link inner n Edge) (L : WireLayout (R+1) r link)
variable (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fits : active ≤ reserve)
variable (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool)
variable (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ)
local notation "bits" => profileHeader profile decl extra
local notation "table" => geometryTable history order fits emit x
variable (extBits : Exterior R r link → Bool)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ib hb sb dst : ℕ)
local notation "loc" => G.pinLayout u ib hb sb
local notation "f" => G.transferFrame u L.header dst
local notation "F" => G.processorFields u pin extBits ib hb sb
variable (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (A : AdviceLayout)
variable (pre : List (Word W)) (old : Fin 81 → Word W) (fresh off ell : ℕ)
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extension" => Allocation.fields old fresh reserve (Table.size table) o b off ell
local notation "boot" => FiniteBoot.bootStripe A f (pre.length+81)
local notation "codeBits" => serialized (packet (w := W) fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (profileSources f))
variable (D : Packing.Directory.Layout) (head free : ℕ) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 3500 in
/-- The real wide boot and broadcast expose the canonical public profile at its physical
address and the exact geometry source words, retaining the original processor input. Every
return of the following actual pin and geometry code is characterized on that state. -/
theorem wide_profile_boot (length : (bits).length = L.header)
    (common : ∀ j, (L.exteriorEquiv extBits).broadcast j = headerBits bits length)
    (scalar : PacketFrame loc f A pre.length W (fun _ => 0) (operand pub)) (fit : (f).Fits W (pub 0).val)
    (count : A.count = (pre.length+81)*W) (bootRoom : A.offset+FiniteBoot.width A.count (f).processors ≤ (f).literal)
    (space : ExtendedFrame.Fits W (pub 0).val A.dst pre.length)
    (image : JointImage D head free boot st (serialized (pre++List.ofFn extension)) codeBits strings u.val F)
    (frameEnd : (pub 0).val+112 ≤ dst) (profileEnd : dst+1+reserve ≤ fresh)
    (width : b ≤ W) (positive : 0 < ell) (literalRoom : off+ell ≤ (f).literal)
    (capacity : GeometryOutput.packetCount reserve (table).size o b*W ≤ (f).processors*ell)
    (stop : Allocation.stop fresh reserve (table).size o b W < 2^W)
    (inputClear : PinClear loc 0 (F).header.length) (frameClear : PinClear loc (pub 0).val 112)
    (headerClear : PinClear loc dst (bits).length) (pinWidth : (loc).width ≤ (loc).count) (loopFit : LoopFits W loc) :
    let ok := validProfile order fits (fun q => history.eval (Sum.elim x q) (.inr ()) = true) profile
    CheckedProfileBoot G u pin extBits ib hb sb L.header dst pub mac bank A.count extension bits ok
      ((pinSetup.slots+17*(loc).count+1)+GeometryAdviceRate.ticks (table).size reserve o b W) fresh
      (Allocation.dest fresh reserve (table).size o b) (emittedWords history order fits emit x profile) := by
  intro ok
  obtain ⟨guard,words⟩ := geometry_semantics history order fits emit x profile
  simpa only [guard,words] using wide_table_boot G L table profile decl extra extBits u pin ib hb sb dst pub mac bank A
    pre old fresh off ell D head free strings length common scalar fit count bootRoom space image frameEnd profileEnd
    width positive literalRoom capacity stop inputClear frameClear headerClear pinWidth loopFit

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedMergedEnds

/-! # Merged cell readback on the independently opened cube endpoints

The external vector orders the source end, destination end and exterior
port lanes of this cell. Combining it with the true raw work choice gives
the sparse private contribution on the original network, even when the two
opened packet ends differ. The installed physical tape uses the forced
incidence words, and the checker reads its count operands on that tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing Cube.Physical Cube.Physical.NativeAssignments
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} [DecidableEq C] (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

variable (ports : Ports bits) (ends : Bool → LiveBit N cell → Bool)

private noncomputable def delivered (u : Supplied N cell c) : Fin (suppliedWidth N cell c u) → Bool :=
  match u with
  | .inl e => fun j => ends (decide (cell (N.src e.val.val) ≠ c)) ⟨e.val,j⟩
  | .inr p => ports p.val

/-- Flatten all independently delivered cable endpoints and external ports into the cell's supplied order. -/
noncomputable def endSupply : Fin (suppliedSize N cell c) → Bool :=
  (suppliedWords N cell c edgeID portID).symm (delivered N cell c ports ends)

/-- The per-cell raw vector comprises the original internal cables and only the prior site work bits. -/
abbrev RawWork := ∀ c, Fin (externalBase N cell c (fun u => (state u).work)) → Bool

variable (raw : RawWork N cell state)

private noncomputable abbrev wires (v : C) := privateWires N cell (fun u => (state u).work) v (raw v)

/-- The original shared internal cable values extracted at the exact finite cell addresses. -/
noncomputable def insideOfRaw (v : C) : N.InsideAssignment cell v := guessedWords N cell v edgeID (wires N cell state raw v)

/-- All original per-site choices from the raw work part of this cell. -/
noncomputable def workOfRaw : Work N cell c state :=
  siteWords N cell c siteID (fun u => (state u).work)
    (privateStaging N cell (fun u => (state u).work) c (raw c))

private theorem supplied_at (u : Supplied N cell c) (j : Fin (suppliedWidth N cell c u)) :
    endSupply N cell c edgeID portID ports ends (suppliedOrdinal N cell c edgeID portID u j) =
      delivered N cell c ports ends u j :=
  congrFun (congrFun ((suppliedWords N cell c edgeID portID).apply_symm_apply (delivered N cell c ports ends)) u) j

private theorem wire_ends (v : {v : N.Site // cell v = c}) (e : Incident N v.val) (j : Fin (N.width e.val)) :
    (wire N cell c edgeID portID v e j).elim (wires N cell state raw c) (endSupply N cell c edgeID portID ports ends) =
      siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends j := by
  by_cases hc : cell (N.src e.val) = cell (N.dst e.val)
  · have hsrc : cell (N.src e.val) = c := by
      rcases e.property with h|h
      · exact (congrArg cell h).trans v.property
      · exact hc.trans ((congrArg cell h).trans v.property)
    have transport (f : N.Edge) (c' : C) (h : cell (N.src f) = c') (same : cell (N.src f) = cell (N.dst f)) (k : Fin (N.width f)) :
        insideOfRaw N cell edgeID state raw c' ⟨f,h,same.symm.trans h⟩ k =
        insideOfRaw N cell edgeID state raw (cell (N.src f)) ⟨f,rfl,same.symm⟩ k := by subst c'; rfl
    simp only [wire,siteWord,dite_eq_left hc]
    exact transport e.val c hsrc hc j
  · have dir : cell (N.src e.val) ≠ c ↔ N.src e.val ≠ v.val := by
      constructor
      · intro h he; exact h ((congrArg cell he).trans v.property)
      · intro h he
        rcases e.property with hit|hit
        · exact h hit
        · exact hc (he.trans ((congrArg cell hit).trans v.property).symm)
    simp only [wire,siteWord,dite_eq_right hc,Sum.elim_inr]
    have hr := supplied_at N cell c edgeID portID ports ends (.inl ⟨⟨e.val,hc⟩,
      e.property.imp (fun h => (congrArg cell h).trans v.property) (fun h => (congrArg cell h).trans v.property)⟩) j
    exact hr.trans (congrArg (fun b => ends b ⟨⟨e.val,hc⟩,j⟩) (Bool.decide_congr dir))

/-- The true packed local input vector agrees with the original site's independent
source/destination read at every incidence ordinal. -/
theorem canonical_ends (v : {v : N.Site // cell v = c}) :
    canonical N cell c edgeID portID v (wires N cell state raw c) (endSupply N cell c edgeID portID ports ends) =
    inputWords N edgeID portID v.val (fun e => siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends)
      (fun p => ports p.val) := by
  unfold canonical
  congr 1
  · funext e j
    exact wire_ends N cell c edgeID portID state ports ends raw v e j
  · funext p j
    exact supplied_at N cell c edgeID portID ports ends (.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩) j

variable {K : Type*} [Field K] [Fintype K] (hs : ∀ v, (state v).incoming = incoming N v)
    (loc : ∀ v, (state v).Local) (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)

include loc schema relative in
/-- Full signed packet/scanner result on the installed version of every actual raw work
tape, with independently routed cube ends and the real supplied exterior port bits. -/
theorem checked_raw (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool) :
    let g := wires N cell state raw c
    let x := endSupply N cell c edgeID portID ports ends
    let work := workOfRaw N cell c siteID state raw
    let a := install N cell c siteID edgeID portID state hs g x work
    let b := lookup (bank N cell c (fun v => (state v).size) g a x ++ tail)
    let D := packet N cell c siteID edgeID portID state reports
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : {v : N.Site // cell v = c},
        ((state v.val).observe (Inherited.bits (work v) (fun j => inputWords N edgeID portID v.val
          (fun e => siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends)
          (fun p => ports p.val) (Fin.cast (hs v.val) j)))).elim 0 (fieldWeight (FieldPowers.entry values))
      else 0 := by
  intro g x work a b D
  have eq := checked_install N cell c siteID edgeID portID state hs loc schema relative g x reports values tail work
  refine eq.trans (if_congr Iff.rfl (Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun v _ => ?_)) rfl)
  have h := canonical_ends N cell c edgeID portID state ports ends raw v
  exact congrArg (fun f : Fin (incoming N v.val) → Bool =>
    ((state v.val).observe (Inherited.bits (work v) (f ∘ Fin.cast (hs v.val)))).elim 0 (fieldWeight (FieldPowers.entry values))) h

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedMergedOrdinal

/-! # The checked merged packet is the actual sparse owner-sorted cell directory

The public scan works on padded site slots. Empty slots contain no boxes or
rows. Filtering the owner slots and decoding occupied IDs gives the same
order as sorting the true owned sites. The scanned box prefix is the length
of the original site's preceding one-copy fragments in this order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellSparse
open scoped Classical

variable {D ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → ℕ) (c : ℕ)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (aligned : ∀ v, owner (siteID v) = cell v)

private abbrev Owned := {v : N.Site // cell v = c}

private def name : Owned N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID

private theorem ordered_lt :
    (orderedSites N cell c siteID).Pairwise (fun u v => siteID u.val < siteID v.val) := by
  let _ := LinearOrder.lift' (name N cell c siteID) (name N cell c siteID).injective
  let fin : Fintype (Owned N cell c) := @Subtype.fintype _ (fun v => cell v = c) (fun _ => Classical.propDecidable _) N.finiteSite
  exact (Finset.sortedLT_sort (@Finset.univ _ fin)).pairwise

private theorem padded_lt : (FinalCell.sites siteID owner c).Pairwise (fun u v => siteID u < siteID v) := by
  apply List.Pairwise.filterMap (Function.partialInv siteID) _
    ((List.pairwise_lt_finRange ns).filter (fun i => decide (owner i = c)))
  intro i j hij u hu v hv
  have hi := (siteID.injective.isPartialInv u i).mp hu
  have hj := (siteID.injective.isPartialInv v j).mp hv
  simpa only [hi,hj] using hij

include aligned in
private theorem mem_padded (v : N.Site) : v ∈ FinalCell.sites siteID owner c ↔ cell v = c := by
  constructor
  · exact fun hv => (aligned v).symm.trans (FinalCell.site_owner siteID owner hv)
  · intro hv
    refine List.mem_filterMap.mpr ⟨siteID v,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,
      Function.partialInv_left siteID.injective v⟩
    simp [aligned v,hv]

include aligned in
/-- The ID-ordered real-site list agrees with the actual padded slot filter and decoder. -/
theorem orderedSites_public : (orderedSites N cell c siteID).map Subtype.val = FinalCell.sites siteID owner c := by
  let left := (orderedSites N cell c siteID).map Subtype.val
  have hl : left.Nodup := (Finset.sort_nodup _ _).map Subtype.val_injective
  have perm : left.Perm (FinalCell.sites siteID owner c) := (List.perm_ext_iff_of_nodup hl (FinalCell.sites_nodup siteID owner c)).2 (by
    intro v
    rw [mem_padded N cell c siteID owner aligned v]
    constructor
    · rintro hv
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
      exact u.property
    · intro hv
      exact List.mem_map.mpr ⟨⟨v,hv⟩,by simp [orderedSites],rfl⟩)
  let _ := LinearOrder.lift' siteID siteID.injective
  have hs₁ : left.Pairwise (· ≤ ·) := List.pairwise_map.mpr ((ordered_lt N cell c siteID).imp (fun h => le_of_lt h))
  have hs₂ : (FinalCell.sites siteID owner c).Pairwise (· ≤ ·) := (padded_lt N c siteID owner).imp (fun h => le_of_lt h)
  exact perm.eq_of_pairwise' hs₁ hs₂

private theorem prefix_sum {A : Type*} [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A] (row : A → Fin ns) (xs : List A)
    (nodup : xs.Nodup) (whole : xs.toFinset = Finset.univ) (sorted : xs.Pairwise (fun x y => row x < row y))
    (f : A → ℕ) (v : A) (hv : v ∈ xs) :
    ((xs.take (xs.idxOf v)).map f).sum = ∑ u : A, if row u < row v then f u else 0 := by
  let j := xs.idxOf v
  let pre := xs.take j
  let post := xs.drop (j+1)
  have hj : j < xs.length := List.idxOf_lt_length_iff.mpr hv
  have split : pre ++ v :: post = xs := by
    have h := List.take_append_drop j xs
    rw [List.drop_eq_getElem_cons hj,show xs[j] = v from List.getElem_idxOf hj] at h
    exact h
  have hs := List.pairwise_append.mp (split.symm ▸ sorted)
  have hp (x : A) (hx : x ∈ pre) : row x < row v := hs.2.2 x hx v List.mem_cons_self
  have hq (x : A) (hx : x ∈ post) : ¬row x < row v := lt_asymm ((List.pairwise_cons.mp hs.2.1).1 x hx)
  let val := fun x => if row x < row v then f x else 0
  have prior : pre.map val = pre.map f := List.map_congr_left (fun x hx => ite_eq_left (hp x hx))
  have later : post.map val = post.map (fun _ => 0) := List.map_congr_left (fun x hx => ite_eq_right (hq x hx))
  have total := List.sum_toFinset val nodup
  rw [whole] at total
  change (pre.map f).sum = ∑ u : A, val u
  rw [total,← split,List.map_append,List.sum_append,prior,List.map_cons,List.sum_cons,later]
  simp [val]

variable (state : N.Site → Site)

include aligned in
/-- The public segmented first-box scan computes the precise prefix used by the checked packet. -/
theorem boxBase_public (v : Owned N cell c) :
    boxBase N cell c siteID state v.val = FinalCell.firstBox siteID owner state v.val := by
  let xs := orderedSites N cell c siteID
  let data := fun u : Owned N cell c => (state u.val).boxes.length
  have h₁ : boxBase N cell c siteID state v.val =
      ∑ u : Owned N cell c, if siteID u.val < siteID v.val then data u else 0 := by
    rw [boxBase,dite_eq_left v.property,List.length_flatMap]
    have whole : xs.toFinset = Finset.univ := by ext u; simp [xs,orderedSites]
    exact prefix_sum (name N cell c siteID) xs (Finset.sort_nodup _ _) whole
      (ordered_lt N cell c siteID) data v (by simp [xs,orderedSites])
  refine h₁.trans ?_
  let slot := name N cell c siteID
  unfold FinalCell.firstBox BankBoxOrdinal.base
  apply Fintype.sum_of_injective slot slot.injective
  · intro t ht
    by_cases ho : owner t = owner (siteID v.val)
    · have hnone : Function.partialInv siteID t = none := by
        cases he : Function.partialInv siteID t with
        | none => rfl
        | some u =>
          have hu := (siteID.injective.isPartialInv u t).mp he
          have owned : cell u = c := (aligned u).symm.trans ((congrArg owner hu).trans (ho.trans ((aligned _).trans v.property)))
          exact False.elim (ht ⟨⟨u,owned⟩,hu⟩)
      simp [FinalCell.slots,hnone]
    · simp [ho]
  · intro u
    have ho : owner (slot u) = owner (siteID v.val) := (aligned _).trans (u.property.trans (v.property.symm.trans (aligned _).symm))
    have hv : FinalCell.slots siteID (fun t => (state t).boxes) (slot u) = (state u.val).boxes := by
      change (Function.partialInv siteID (siteID u.val)).elim [] _ = _
      rw [Function.partialInv_left siteID.injective]
      rfl
    simp only [ho,true_and,hv]
    rfl

include aligned in
/-- The real sorted owner packet checked on arbitrary assignments is the final public directory. -/
theorem packet_public [Fintype P] {M np : ℕ} (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
    (reports : List (List ℕ)) :
    packet N cell c siteID edgeID portID state reports =
      FinalCell.directory owner N cell siteID edgeID portID state c reports := by
  let xs := orderedSites N cell c siteID
  have hs := orderedSites_public N cell c siteID owner aligned
  unfold packet FinalCell.directory mergedSiteDirectory Directory.mergeSites
  rw [←hs,List.flatMap_map,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro v _
  have hb := boxBase_public N cell c siteID owner aligned state v
  rcases v with ⟨v,hv⟩
  subst c
  unfold siteRows FinalCell.binding
  rw [hb]

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomWeightedValue

/-! # Ordinary guard value of the weighted original site

Before a final cell checks externally named uses, each private report is
already forced by its selected fine wire. Reindexing the private work sum
therefore counts each passing fine assignment once. All observations in
this immutable box have the positive sign and carry no gadget position.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_right)

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "box₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "idx" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

private def HeadChecks (s : Slab) (read : ℕ → Bool) (u : Fin s.supplied → Bool) (x : Fin s.incoming → Bool) : Prop :=
  (∀ j : Fin s.supplied, read (s.guessed+j.val) = u j) ∧
  (∀ j < s.capFine-(s.guessed+s.supplied), read (s.guessed+s.supplied+j) = false) ∧
  ∀ j : Fin s.incoming, read (s.capFine+j.val) = x j

private theorem heads (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) (work : Fin (copies*(s₀ capFine capReport hf hc).stride) → Bool)
    (boxes : List (List Factor)) :
    let s := s₀ capFine capReport hf hc
    let bank := bits work input
    ((∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid boxes bank) ∧
      ∀ i : Fin copies, ∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
    (∀ i : Fin copies, HeadChecks s (fun j => bank (i.val*s.stride+j)) (fine₀ copies input i) (slice₀ copies input i)) ∧
      ∀ i, pad (slice₀ copies input i) := by
  intro s bank
  have sc : s.capFine = capFine := rfl
  let x := slice₀ copies input
  let qAddr := channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine
  have hx : copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
      copies s.stride bank = x := by funext i k; apply bits_right
  rw [public_ties_iff (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v, hx]
  let bound (i : Fin copies) := ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = x i j
  have row (i : Fin copies) (t : bound i) :
      (∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
      HeadChecks s (fun j => bank (i.val*s.stride+j)) (fine₀ copies input i) (x i) ∧ pad (x i) := by
    simp only [wiring,List.forall_mem_append]
    rw [← List.all_eq_true, fineTies_pass,← List.all_eq_true, fineZeros_pass,← List.all_eq_true]
    have p := GridPadding.factors_pass pack v qAddr
      (fun q k => x i (sourceOrder G channelID groupID v (.inl ⟨q,k⟩))) bank (i.val*s.stride) i.val
      (fun l => by simpa only [qAddr,channelAddress,Nat.add_assoc] using t (sourceOrder G channelID groupID v (.inl ⟨l.1,l.2⟩)))
    rw [p]
    constructor
    · rintro ⟨⟨ft,fz⟩,pd⟩
      refine ⟨⟨fun j => (ft j).trans ?_,fz,fun j => ?_⟩,pd⟩
      · simpa only [scalarFine,Nat.add_assoc] using t (idx j)
      · simpa only [sc,Nat.add_assoc] using t j
    · rintro ⟨⟨ft,fz,_⟩,pd⟩
      refine ⟨⟨fun j => (ft j).trans ?_,fz⟩,pd⟩
      simpa only [scalarFine,Nat.add_assoc] using (t (idx j)).symm
  constructor
  · rintro ⟨hp,hw⟩
    exact ⟨fun i => ((row i (hp i)).mp (hw i)).1,fun i => ((row i (hp i)).mp (hw i)).2⟩
  · rintro ⟨hs,hp⟩
    have hb (i : Fin copies) : bound i := by
      intro j
      simpa only [sc,Nat.add_assoc] using (hs i).2.2 j
    exact ⟨hb,fun i => (row i (hb i)).mpr ⟨hs i,hp i⟩⟩

/-- Ordinary gate checks in a single copy on its original fine wire bank.
The weighted unary locations have already determined their private report. -/
noncomputable def finePass (g : Fin (guessedSize N cell v) → Bool) (u : Fin (suppliedSize N cell v) → Bool) : Prop :=
  ∀ w, (rules w).base (fun l => copyBits N cell v g u (GridBoxes.lane N cell v edgeID portID w l)) = true


/-- Each weighted vertex's actual selected bit, read on the same fine hidden
wire assignment used by every ordinary Boolean guard. -/
noncomputable def selectedUses (g : Fin (guessedSize N cell v) → Bool) (u : Fin (suppliedSize N cell v) → Bool)
    (j : Fin (count fs)) : Bool :=
  copyBits N cell v g u (selectedWire N cell v siteID edgeID portID rules j)

local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules

/-- The unsupplemented native birth site already forces every real report bit
and every padding bit. Its only independent choices are the original fine
wire guesses passing the ordinary Boolean guards. -/
theorem weighted_acceptance (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (work : Fin (copies*(s₀ capFine capReport hf hc).stride) → Bool) :
    let s := s₀ capFine capReport hf hc
    let u := fine₀ copies input
    let x := slice₀ copies input
    let uses := fun (g : Fin copies → Fin s.guessed → Bool) (i : Fin copies) => select₀ (g i) (u i)
    ((birth copies capFine capReport).observe (bits work input)).isSome = true ↔
      s.DynamicChecks copies u x uses work ∧ (∀ i, pad (x i)) ∧
        ∀ i, pass₀ (s.decodeWork copies work i) (u i) := by
  intro s u x uses
  let bank := bits work input
  let g := s.decodeWork copies work
  let box := box₀ capFine capReport
  let row (f : Factor) (i : Fin copies) := (f.observe bank (i.val*s.stride) i.val).isSome = true
  let ties := ∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid [box] bank
  let wire := ∀ (i : Fin copies) f, f ∈ W capFine → row f i
  let staged (i : Fin copies) := ∀ f ∈ stage s.orig fs, row f i
  let zero (i : Fin copies) := ∀ f ∈ reportZeros s.orig s.used capReport, row f i
  have actual : ((birth copies capFine capReport).observe bank).isSome = true ↔
      (ties ∧ wire) ∧ ∀ i, staged i ∧ zero i := by
    have h := BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride box bank
    apply h.trans
    have hmem (i : Fin copies) : (∀ f ∈ box, row f i) ↔
        (staged i ∧ ∀ f ∈ W capFine, row f i) ∧ zero i := by
      simp only [box,stored,List.forall_mem_append]
      rfl
    constructor
    · rintro ⟨ht,hb⟩
      have h₁ (i : Fin copies) := (hmem i).mp (hb i i.isLt)
      exact ⟨⟨ht,fun i => (h₁ i).1.2⟩,fun i => ⟨(h₁ i).1.1,(h₁ i).2⟩⟩
    · rintro ⟨⟨ht,hw⟩,hrest⟩
      exact ⟨ht,fun i hi => (hmem ⟨i,hi⟩).mpr ⟨⟨(hrest ⟨i,hi⟩).1,hw ⟨i,hi⟩⟩,(hrest ⟨i,hi⟩).2⟩⟩
  have hh := heads N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
    copies capFine capReport hf hc input work [box]
  have selected (i : Fin copies) (head : HeadChecks s (fun j => bank (i.val*s.stride+j)) (u i) (x i)) :
      staged i ↔ pass₀ (g i) (u i) ∧
        ∀ j : Fin s.used, bank (i.val*s.stride+(s.orig+j.val)) = uses g i j := by
    have fineRead (k : Fin (GridBoxes.stride N cell v)) :
        bank (i.val*s.stride+k.val) = copyBits N cell v (g i) (u i) k :=
      s.readFine copies work input i (u i) head.1 k
    have h := stage_pass bank (i.val*s.stride) i.val s.orig fs
    refine h.trans (and_congr ?_ ?_)
    · refine (ordinary_grid N cell v siteID edgeID portID rules bank (i.val*s.stride) i.val).trans ?_
      simp only [finePass,fineRead]
    · apply forall_congr'
      intro j
      have w := fineRead (selectedWire N cell v siteID edgeID portID rules j)
      change (bank (i.val*s.stride+s.orig+j.val) = bank (i.val*s.stride+(selectedWire N cell v siteID edgeID portID rules j).val)) ↔ _
      rw [Nat.add_assoc,w]
      rfl
  have ziff (i : Fin copies) : zero i ↔ ∀ j < s.capReport-s.used,
      bank (i.val*s.stride+(s.orig+s.used+j)) = false := by
    change (∀ f ∈ reportZeros s.orig s.used s.capReport, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔ _
    rw [← List.all_eq_true,reportZeros_pass]
  have chk := s.workChecks_bits copies u x work input (uses g)
  constructor
  · intro ha
    obtain ⟨wiring,hrows⟩ := actual.mp ha
    obtain ⟨head,hpad⟩ := hh.mp wiring
    have sel (i : Fin copies) := (selected i (head i)).mp (hrows i).1
    refine ⟨chk.mpr ?_,hpad,fun i => (sel i).1⟩
    intro i
    exact ⟨(head i).1,(head i).2.1,(head i).2.2,(sel i).2,(ziff i).mp (hrows i).2⟩
  · rintro ⟨good,hpad,passing⟩
    have ok := chk.mp good
    have head (i : Fin copies) : HeadChecks s (fun j => bank (i.val*s.stride+j)) (u i) (x i) :=
      ⟨(ok i).1,(ok i).2.1,(ok i).2.2.1⟩
    exact actual.mpr ⟨hh.mpr ⟨head,hpad⟩,fun i =>
      ⟨(selected i (head i)).mpr ⟨passing i,(ok i).2.2.2.1⟩,(ziff i).mpr (ok i).2.2.2.2⟩⟩


private theorem mapM_constant {α β : Type*} (xs : List α) (f : α → Option β) (b : β)
    (h : ∀ x ∈ xs, f x = some b) : xs.mapM f = some (List.replicate xs.length b) := by
  induction xs with
  | nil => rfl
  | cons a «as» ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    simp only [List.mapM_cons,ha,ih ht,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.replicate_succ]

/-- All observations of a passing original box are the same positive untagged
read, one for each of its real private factor occurrences. -/
theorem weighted_observations (copies capFine capReport : ℕ) (bank : ℕ → Bool)
    (passing : ((birth copies capFine capReport).observe bank).isSome = true) :
    (birth copies capFine capReport).observe bank =
      some (List.replicate (copies*(box₀ capFine capReport).length) (false,none)) := by
  let sz := bottomStride (capFine+incoming G v) capReport
  let box := box₀ capFine capReport
  let state := BottomRepeat.bornWith G channelID groupID v copies capFine sz box
  change state.observe bank = _
  obtain ⟨ht,hf⟩ := (BottomRepeat.bornWith_accepts G channelID groupID v copies capFine sz box bank).mp passing
  rw [Site.observe,ite_eq_left ((BottomRepeat.bornWith_rows_valid G channelID groupID v copies capFine sz box bank).mpr ht),
    Directory.observations,BottomRepeat.bornWith_occurrences]
  rw [mapM_constant _ _ (false,none)]
  · simp [List.length_flatMap,box]
  · intro o ho
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp ho
    obtain ⟨f,hmem,rfl⟩ := List.mem_map.mp hm
    have ok := hf i (List.mem_range.mp hi) f hmem
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules capFine capReport f hmem
    change (Factor.truth ws rs).observe bank (i*sz) i = some (false,none)
    unfold Factor.observe at ok ⊢
    split <;> simp_all

/-- The field-valued local table of the unlinked weighted source site sums each
passing tuple of original fine wires once. The report bits are included in the
physical sum and eliminated by their checked bijection. -/
theorem weighted_value {K : Type*} [Field K] (values : ℕ → K) (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) :
    (birth copies capFine capReport).value (fieldWeight values) input =
      if ∀ i, pad (slice₀ copies input i) then ∑ g : Fin copies → Fin (guessedSize N cell v) → Bool,
        ∏ i : Fin copies, if pass₀ (g i) (fine₀ copies input i) then (1:K) else 0 else 0 := by
  let s := s₀ capFine capReport hf hc
  let u := fine₀ copies input
  let x := slice₀ copies input
  let uses (g : Fin copies → Fin s.guessed → Bool) (i : Fin copies) := select₀ (g i) (u i)
  let valid := s.DynamicChecks copies u x uses
  let pass (g : Fin copies → Fin s.guessed → Bool) := ∀ i, pass₀ (g i) (u i)
  let state := birth copies capFine capReport
  have point (work : Fin (copies*s.stride) → Bool) :
      (state.observe (bits work input)).elim 0 (fieldWeight values) =
        if valid work ∧ (∀ i, pad (x i)) ∧ pass (s.decodeWork copies work) then 1 else 0 := by
    have h := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport hf hc input work
    by_cases p : (state.observe (bits work input)).isSome = true
    · rw [ite_eq_left (h.mp p),weighted_observations N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID v rules copies capFine capReport (bits work input) p]
      simp [fieldWeight_eq_prod,fieldEntry]
    · rw [ite_eq_right (fun q => p (h.mpr q))]
      cases e : state.observe (bits work input) with
      | none => rfl
      | some => simp [e] at p
  change (∑ work : Fin (copies*s.stride) → Bool, (state.observe (bits work input)).elim 0 (fieldWeight values)) = _
  simp_rw [point]
  by_cases hp : ∀ i, pad (x i)
  · rw [ite_eq_left hp]
    let read (work : Fin (copies*s.stride) → Bool) : K := if pass (s.decodeWork copies work) then 1 else 0
    have sep (work : Fin (copies*s.stride) → Bool) :
        (if valid work ∧ (∀ i, pad (x i)) ∧ pass (s.decodeWork copies work) then (1:K) else 0) =
        if valid work then read work else 0 := by by_cases hh : valid work <;> simp [hh,hp,read]
    simp_rw [sep]
    rw [← Finset.sum_filter,Finset.sum_subtype (p := valid) _ (fun _ => by simp) read]
    rw [← (s.dynamicGuessEquiv copies u x uses).sum_comp (fun w => read w.val)]
    apply Finset.sum_congr rfl
    intro g _
    change (if pass (s.decodeWork copies ((s.checkedGuessEquiv copies u x (uses g) g).val)) then (1:K) else 0) = _
    refine (congrArg (fun y => if pass y then (1:K) else 0) (s.decode_checked copies u x (uses g) g)).trans ?_
    rw [Fintype.prod_boole]
    by_cases hg : pass g <;> simp only [pass,u] at hg ⊢ <;> simp [hg]
  · rw [ite_eq_right hp]
    simp [hp]

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteBottomGridLocality

/-! # Physical locality and size of the original finite-field boxes

Each fine site is stored once in its immutable box. Its relative lanes fit
the allocated fine slab, its rows lie in the finite scalar alphabet, and its
copied observations depend only on its own site's bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped BigOperators Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner

omit [Fintype C] [Field F] in
/-- Every retained fine site contributes exactly one stored scalar factor,
independently of the number of copies in the public bundle. -/
theorem scalarFactors_length (T : N.Tables F) :
    (scalarFactors N cell v siteID edgeID portID T).length = Fintype.card {z : N.Site // cell z = v} := by
  simp [scalarFactors]

omit [Fintype C] [Field F] in
/-- A fine site of degree at most three stores at most three physical lane
addresses and eight genuine scalar codes, each inside the field alphabet. -/
theorem scalarFactor_size (T : N.Tables F) (z : {i : N.Site // cell i = v})
    (h : Fintype.card (FieldDirectory.Lane N z.val) ≤ 3) :
    (scalarAddresses N cell v edgeID portID z).length ≤ 3 ∧
      (FieldDirectory.rowIds N T z.val).length ≤ 8 ∧
      ∀ j ∈ FieldDirectory.rowIds N T z.val, j < Fintype.card F := by
  refine ⟨by simpa [scalarAddresses] using h,(FieldDirectory.literal_size N T z.val h).2,?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
  exact (Fintype.equivFin F (FieldDirectory.row N T z.val k.val)).isLt

omit [Fintype C] [Field F] in
/-- Each scalar gadget reads only an allocated lane of its own fine site. -/
theorem scalarFactors_within (T : N.Tables F) (stride : ℕ) (h : GridBoxes.stride N cell v ≤ stride) :
    ∀ f ∈ scalarFactors N cell v siteID edgeID portID T, BottomRepeat.FactorWithin stride f := by
  intro f hf
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hf
  intro k hk
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
  exact (GridBoxes.lane N cell v edgeID portID z ((Fintype.equivFin _).symm i)).isLt.trans_le h

omit [Field F] in
/-- The initial concrete finite-field site is local for every copy count and
every fine capacity fitting the original hidden and supplied wires. -/
theorem finiteBorn_local (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    (finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      T copies capFine fit).Local := by
  apply BottomRepeat.bornWith_local
  · exact le_rfl
  · rw [List.forall_mem_append]
    exact ⟨scalarFactors_within N cell siteID edgeID portID v T _ (fit.trans (Nat.le_add_right _ _)),
      wiring_within N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine fit⟩

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTagSubdivision

/-! # Tagged observations through the true endpoint subdivision and relay programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Diagonal.CellEntries Diagonal.ExternalSew Site.Programs
open scoped Classical

variable {D ne nn np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
  (N : Network D P bits) (route : N.WireRoutes) (oldID : N.Edge ↪ Fin ne)
  (newID : (N.subdivide route).Edge ↪ Fin nn) (portID : P ↪ Fin np) (prior : Site.Programs N)
  (tags : N.Tables (Entry Param Gadget)) (num : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)

local notation "G" => N.subdivide route
local notation "next" => subdividePrivatePrograms N route oldID newID portID prior
local notation "carry" => carryPred (Retains.site (Retains.subdivide N route)) pred

/-- Retained sites read exactly their original source-first incidence inputs.
Every new relay has one possible work word and reports no scalar. Its unique
passing condition compares both physical adjacent hops, including width zero. -/
theorem subdivide_tagModels (h : TagModels N oldID portID prior tags num pred) :
    TagModels G newID portID next (N.subdivideTables route tags) num carry := by
  rintro (v | j) z x
  · have original := h v (oldWires N route v z) (oldPorts N route v x)
    have words := read_inputs N route v oldID newID portID z x
    let p := prior v
    have wordEq := congrArg (fun a => p.retention.readInput (a ∘ Fin.cast p.size)) words
    have condition : (fun g : Fin p.birth.work → Bool => carry (.inl v) (extendWork g)) =
        fun g => pred v (extendWork g) := funext fun g =>
      propext (carryPred_old (Retains.subdivide N route).site pred v (extendWork g))
    rw [original_table N route v z x tags]
    change Nonempty (Site.TagRead p.birth
      (p.retention.readInput ((inputWords G newID portID (.inl v) z x ∘ read N route v oldID newID portID) ∘ Fin.cast p.size))
      (fun g => carry (.inl v) (extendWork g)) _ num)
    rw [wordEq,condition]
    exact original
  · let site := relaySite N route newID portID j
    let input := inputWords G newID portID (.inr j) z x
    let test := z (leftHop N route j) = z (rightHop N route j)
    let tag : Entry Param Gadget := if test then 1 else 0
    change Nonempty (Site.TagRead site input (fun g => carry (.inr j) (extendWork g)) tag num)
    refine ⟨⟨Fin.elim0,[],carryPred_new _ _ (fun u e => by change Sum.inl u = Sum.inr j at e; cases e) _,?_,?_⟩⟩
    · intro g os _
      have uniq : g = (Fin.elim0 : Fin 0 → Bool) := funext fun i => Fin.elim0 i
      rw [relay_observe N route newID portID j]
      change (if (relayRecord N route newID portID j).Valid [] (Inherited.bits g
        (inputWords G newID portID (.inr j) z x)) then some [] else none) = some os ↔ _
      have valid := relay_valid_inputs N route newID portID j z x g
      split
      · rename_i ok
        have pass : test := valid.mp ok
        simp [tag,pass,uniq,eq_comm]
        exact fun _ => rfl
      · rename_i bad
        have fail : ¬test := fun h => bad (valid.mpr h)
        simp [tag,fail]
    · intro _ label
      by_cases pass : test <;> simp only [tag,pass,ite_true,ite_false,List.filterMap_nil,List.count_nil] <;> rfl

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end
