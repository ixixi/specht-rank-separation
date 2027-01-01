module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0304
public import OAI.Computability.BorderVNP.PlaneProof.S0305
public import OAI.Computability.BorderVNP.PlaneProof.S0244
public import OAI.Computability.BorderVNP.PlaneProof.S0306
public import OAI.Computability.BorderVNP.PlaneProof.S0301
public import OAI.Computability.BorderVNP.PlaneProof.S0190
public import OAI.Computability.BorderVNP.PlaneProof.S0033
public import OAI.Computability.BorderVNP.PlaneProof.S0303
public import OAI.Computability.BorderVNP.PlaneProof.S0282

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingTeamAgreement

/-! # Agreement of the positive delivery directories reconstructed on different teams

The current-team RAM can contain arbitrary unrelated words. Only actual
occupied private/live placement keys are relevant to the populated directory.
Their owners and within-cell offsets come from the same numbered network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0076 (slot_exists width_eq)

/-- The original processor, field, source offset and width of a candidate are
independent of the RAM values read by the placement tables. -/
private theorem source_parts (d : Layout) (p l p' l' : ℕ → ℕ × ℕ) (i : ℕ) :
    let a := d.row p l i
    let b := d.row p' l' i
    (a.team,a.processor,a.field,a.offset,a.width) = (b.team,b.processor,b.field,b.offset,b.width) := by
  simp only [Layout.row]
  split <;> rfl

/-- The ordered compact row lists agree as soon as all genuine destination
keys agree, including runs where unused final-slice reads differ. -/
theorem Layout.directory_congr_keys (d : Layout) (p l p' l' : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (keys : ∀ k, d.keyPlacement p l k = d.keyPlacement p' l' k) :
    d.directory p l = d.directory p' l' := by
  let z : ℕ → ℕ × ℕ := fun _ => (0,0)
  let positive (i : ℕ) := decide (0 < (d.row z z i).width)
  have same (pp lp : ℕ → ℕ × ℕ) : (fun (r : Row) => decide (0 < r.width)) ∘ d.row pp lp = positive := by
    funext j
    exact congrArg (fun w => decide (0<w)) (width_eq d pp lp j)
  simp only [Layout.directory,List.filter_map,same]
  apply List.map_congr_left
  intro i hi
  obtain ⟨range,h⟩ := List.mem_filter.mp hi
  have inRange := List.mem_range.mp range
  have nonzero : 0 < (d.row z z i).width := of_decide_eq_true h
  obtain ⟨k,_,occ⟩ := slot_exists d bounds ⟨i,inRange⟩ 0 nonzero
  obtain ⟨hc,hs⟩ := occ p l
  obtain ⟨hc',hs'⟩ := occ p' l'
  have cell : (d.row p l i).cell = (d.row p' l' i).cell := hc.trans ((congrArg Prod.fst (keys k.1)).trans hc'.symm)
  have slot : (d.row p l i).slot = (d.row p' l' i).slot := by
    simpa only [Nat.add_zero] using hs.trans ((congrArg (fun v : ℕ × ℕ => v.2+k.2.val) (keys k.1)).trans hs'.symm)
  have src := source_parts d p l p' l' i
  generalize d.row p l i = a at src cell slot ⊢
  generalize d.row p' l' i = b at src cell slot ⊢
  cases a
  cases b
  simpa only [Row.mk.injEq,Prod.mk.injEq] using
    (show _ from by simp only [Prod.mk.injEq] at src; exact ⟨src.1,src.2.1,src.2.2.1,src.2.2.2.1,cell,slot,src.2.2.2.2⟩)

end Packing.Directory

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k w W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

/-- Two actual private placement returns yield the same seven-word directory
at the same selected external network, irrespective of their physical origins. -/
theorem common_directory (dir : Directory.Layout) (bounds : dir.DestinationBounds)
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ i, bits (live i) = dir.block) (gap : ℕ) (head origin : Bool → ℕ) (before after : Bool → ℕ → ℕ)
    (image : ∀ i, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x (origin i) (before i))
    (run : ∀ i, (privateLayout (head i) (origin i) m C dir.entries dir.description gap).Image
      (before i) dir.entries (after i))
    (room : ∀ i, (privateLayout (head i) (origin i) m C dir.entries dir.description gap).Fits W (before i)) :
    let p i := Directory.ISA.placement (after i) (bases (origin i) m C dir.entries).privatePairs
    let l i := Directory.ISA.placement (after i) (bases (origin i) m C dir.entries).livePairs
    dir.directory (p false) (l false) = dir.directory (p true) (l true) := by
  intro p l
  let place (i : Bool) := (image i).networkPlacement N cell aux siteID edgeID portID F net code fit dir original live
    width (head i) (origin i) gap (before i) (after i) (run i) (room i)
  exact dir.directory_congr_keys (p false) (l false) (p true) (l true) bounds
    (fun a => ((place false).entry a).trans ((place true).entry a).symm)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceWideBoot

/-! # The actual all-batch boot supplies the finite team's broadcast snapshot

The joint literal image can carry the field-valued machine prefix. Its serialized
stripe is read from the original physical processor tapes, including at batch size
one. Both boot stages preserve the input region and scalar frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open FiniteBoot GeometryAdvice

/-- The ordinary scalar boot followed by the wide finite-field advice loader. -/
def wideStartup : Code := .seq bootFrame FiniteBoot.installFrame

/-- Charged tick allowance for the deterministic wide startup on a given advice count. -/
def wideStartupBudget (w count : ℕ) : ℕ :=
  126 + (FiniteBoot.setup.slots+count*(copyStripeBit.slots+1)+1 +
    (ExtendedFrame.setup.slots+8*81*(w+1)+8))

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Every actual jointly installed packet yields the post-startup snapshot for
the common-tag theorem and the pin frame for the unit and evaluation branches. -/
theorem wideBootSnapshot_fields (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (a : AdviceLayout) (pre : List (Word w)) (extension : Fin 81 → Word w)
    (D : Packing.Directory.Layout) (start tail : ℕ) (geom : Stripe) (geomBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) :
    let L := G.pinLayout u ibase hbase starbase
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let stripe := bootStripe a f (pre.length+81)
    PacketFrame L f a pre.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val →
    a.count = (pre.length+81)*w → a.offset+width a.count f.processors ≤ f.literal →
    ExtendedFrame.Fits w (pub 0).val a.dst pre.length →
    JointImage D start tail stripe geom (serialized (pre ++ List.ofFn extension)) geomBits strings u.val fields →
    ∃ b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank,
      PacketFrame L f a pre.length w (readings pub) (readings b.mem) ∧
      (∀ i : Fin 81, b.mem ((pub 0).val+31+i.val) = extension i) ∧
      (∀ i : Fin 31, b.mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
      traceCost b.events ≤ wideStartupBudget w a.count := by
  intro L f fields stripe scalar fit count room space joint
  let initial := processorMemory fields w
  let mb := bootMemory pub initial 31
  obtain ⟨bs,b,boot,bc⟩ := bootFrame_run pub mac bank initial (by have := space.frameBound; omega)
  have bootFields : PacketFrame L f a pre.length w (readings pub) (readings mb) :=
    scalar.congr (boot_field pub initial)
  have inputRoom : fields.header.length ≤ (pub 0).val := by
    rw [fields.header_length,scalar.input_extent]
    exact fit.input
  have bootInput : fields.ContainsInput mb := (fields.containsInput_initial w).boot pub 31 inputRoom
  have cap : (serialized (pre ++ List.ofFn extension)).length ≤ L.processors*stripe.width := by
    simp only [serialized_length,List.length_append,List.length_ofFn]
    change (pre.length+81)*w ≤ f.processors*width a.count f.processors
    rw [← count]
    exact capacity a.count f.processors fit.procs
  have same := joint.stripe_install_eq true stripe _ (by simp) (Nat.zero_lt_succ _) cap
  have loaded : (stripe.install fields (serialized (pre++List.ofFn extension))).ContainsInput mb := by rw [same]; exact bootInput
  obtain ⟨fs,z,wide,ct,_⟩ := initialize_run a f pub mac b mb pre extension fields bootFields.broadcast
    bootFields.pins bootFields.advice fit bootFields.extension count room space loaded
  let dest := stripe.image f.stride mb a.count
  let mt := ExtendedFrame.installed dest (pub 0).val extension
  have below (j : ℕ) (hj : j < (pub 0).val+31) : mt j = mb j := by
    apply (ExtendedFrame.installed_outside dest (pub 0).val extension j (.inl hj)).trans
    exact stripe.image_outside mb (.inl (by change j < a.dst; have := space.separate; omega))
  have keep : fields.ContainsInput mt := fun j hj =>
    (below _ (by have := hj.trans_le inputRoom; omega)).trans (bootInput j hj)
  have post : PacketFrame L f a pre.length w (readings pub) (readings mt) :=
    bootFields.congr fun i hi => by
      change (mt ((pub 0).val+i)).val = (mb ((pub 0).val+i)).val
      exact congrArg Fin.val (below _ (by omega))
  let snap : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank :=
    ⟨bs++fs,z,mt,boot.seq wide,keep,post.broadcast,fit⟩
  refine ⟨snap,post,fun i => ExtendedFrame.installed_at ..,fun i => ?_,?_⟩
  · exact (below _ (by have := i.isLt; omega)).trans (by
      simp only [mb,bootMemory,Nat.le_add_right,Nat.add_sub_cancel_left,i.isLt,and_self,dite_true]
      apply congrArg pub; apply Fin.ext
      exact (Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val+1 < 32)).symm)
  · change traceCost (bs++fs) ≤ 126+_
    exact (Transmission.cost_append bs fs).trans_le (Nat.add_le_add bc.le ct)

/-- Every actual jointly installed packet yields the post-startup snapshot for
the common-tag theorem and the pin frame for the unit and evaluation branches. -/
theorem wideBootSnapshot (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (a : AdviceLayout) (pre : List (Word w)) (extension : Fin 81 → Word w)
    (D : Packing.Directory.Layout) (start tail : ℕ) (geom : Stripe) (geomBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) :
    let L := G.pinLayout u ibase hbase starbase
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let stripe := bootStripe a f (pre.length+81)
    PacketFrame L f a pre.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val →
    a.count = (pre.length+81)*w → a.offset+width a.count f.processors ≤ f.literal →
    ExtendedFrame.Fits w (pub 0).val a.dst pre.length →
    JointImage D start tail stripe geom (serialized (pre ++ List.ofFn extension)) geomBits strings u.val fields →
    ∃ b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank,
      Frame L (readings pub) (readings b.mem) ∧ traceCost b.events ≤ wideStartupBudget w a.count := by
  intro L f fields stripe scalar fit count room space joint
  obtain ⟨b,frame,_,_,time⟩ := wideBootSnapshot_fields G u pin ext ibase hbase starbase header dst
    pub mac bank a pre extension D start tail geom geomBits strings scalar fit count room space joint
  exact ⟨b,frame.pins,time⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBottomChoices

/-! # The true original parse-grid hidden choices in the native private bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellAddresses GridPlacement Cover TeamContraction ParseBatch.Prewire
open BorderVNP.Cube.Physical.NativeAssignments BottomReports
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- A leaf and original routed tile name the physical bottom slab inherited
by a final site. Each copy reads all private fine wires in that tile. -/
abbrev OriginalTile (leaves q depth : ℕ) := Fin leaves × (Fin q → Deck (depth+2))

variable {leaves copies rows : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin rows)
    (slabs : OriginalTile leaves q depth → Slab)
    (widths : ∀ j, (slabs j).guessed = guessedSize (W.routedFine position) (cell position W.route) j.2)

/-- The physical flat guessed prefix of one original tile is the named
wire assignment used by the routed private factor semantics. -/
noncomputable def tileGuesses (j : OriginalTile leaves q depth) :
    (Fin (slabs j).guessed → Bool) ≃ (W.routedFine position).InsideAssignment (cell position W.route) j.2 :=
  ((finCongr (widths j)).arrowCongr (Equiv.refl Bool)).trans
    (guessedWords (W.routedFine position) (cell position W.route) j.2 edgeID)

/-- Bijection from the original slabs extracted by the physical private
machine to exactly the independently conditioned fine bits in every batch.
The copy and tile indices are transposed but every named cable remains
at its genuine sparse row and within-word position. -/
noncomputable def bottomChoicesEquiv :
    BottomChoices slabs (fun _ => copies) ≃ (Fin leaves → Fin copies → W.Hidden position) where
  toFun z leaf copy tile := W.tileGuesses position edgeID slabs widths (leaf,tile) (z (leaf,tile) copy)
  invFun z j copy := (W.tileGuesses position edgeID slabs widths j).symm (z j.1 copy j.2)
  left_inv z := by funext j copy; exact (W.tileGuesses position edgeID slabs widths j).symm_apply_apply _
  right_inv z := by funext leaf copy tile; exact (W.tileGuesses position edgeID slabs widths _).apply_symm_apply _

/-- Reading back an original cell's private cable directly from the raw bank,
after cast of the declared guessed width. -/
theorem bottomChoicesEquiv_read (z : BottomChoices slabs (fun _ => copies))
    (leaf : Fin leaves) (copy : Fin copies) (tile : Fin q → Deck (depth+2)) :
    W.bottomChoicesEquiv position edgeID slabs widths z leaf copy tile =
      guessedWords (W.routedFine position) (cell position W.route) tile edgeID
        (fun j => z (leaf,tile) copy (Fin.cast (widths (leaf,tile)).symm j)) := rfl

end Packing.DeckGrid.WiredWitness

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical

variable {D cn cd cb ch cK cs exp : ℕ} {Team Param Gadget Hidden Native : Type}
    [Fintype Team] [Fintype Param] {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (packet : PacketPlacement Team cn cd cb ch cK N) (tags : Hidden → Tracked Team Param Gadget exp N)
    (bank : Ports bits) (pos : TableEntry cn cb ch cK cs → Gadget)
    (decode : Native ≃ Hidden × Physical.Path N packet.cell cn cd packet.blocks cb ch cK cs)

/-- Filter exactly the real local tagged zero-one and padding guards after
reconstructing the original hidden assignments and final cube payloads.
The resulting fiber is the one inside the public row's Assigned.Path. -/
noncomputable def passingEquiv :
    {u : Native // pathTag N packet.cell packet.slot (tags (decode u).1).tags bank (fun _ => pos) (decode u).2 ≠ 0} ≃
      (Σ z : Hidden, packet.Passing (tags z) bank pos) := by
  let test := fun (x : Hidden × Physical.Path N packet.cell cn cd packet.blocks cb ch cK cs) =>
    pathTag N packet.cell packet.slot (tags x.1).tags bank (fun _ => pos) x.2 ≠ 0
  let fiber : {x // test x} ≃ (Σ z : Hidden, packet.Passing (tags z) bank pos) :=
    { toFun := fun x => ⟨x.val.1,x.val.2,x.property⟩
      invFun := fun v => ⟨(v.1,v.2.val),v.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.subtypeEquivOfSubtype (p := test) decode).trans fiber

end Diagonal.CellEntries.PacketPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSignFreeGrid

/-! # Positive sparse factors in the original physically routed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- Every factor physically stored in this site's private boxes has positive sign. -/
def Site.SignFree (s : Site) : Prop := ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.SignFree

/-- Retaining a site for a new cut changes its public wiring and preserves its factors. -/
theorem Site.SignFree.retain {s : Site} (hs : s.SignFree) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).SignFree := hs

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

/-- Replacing each unary source factor with its physical staged-use equality preserves positive sign. -/
theorem stage_signFree (rows : List Factor) (n : ℕ) (h : ∀ f ∈ rows, f.SignFree) :
    ∀ f ∈ stage n rows, f.SignFree := by
  induction rows generalizing n with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    cases f <;> simp only [stage,List.forall_mem_cons]
    all_goals exact ⟨head,ih _ tail⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- The real one-copy grid metadata has positive observations for source gates,
staged use equalities, both kinds of padded incidence, and unused report bits. -/
theorem stored_signFree (capFine capReport : ℕ) :
    ∀ f ∈ stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport,
      f.SignFree := by
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_signFree _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases rule : rules u <;> simp [ruleFactor,Factor.SignFree]
  · intro f hf
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hf
    trivial
  all_goals
    intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    trivial

/-- All copies of the actual bottom grid bank use the same sign-free factor table. -/
theorem born_signFree (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).SignFree := by
  change ∀ fs ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    ∀ f ∈ fs, f.SignFree
  rw [List.forall_mem_singleton]
  exact stored_signFree N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedReportCableTransport

/-! # Reindexing the issued report fields to the native cable rectangle

The geometry export counts the sewn cables in its own sparse array.  The signed
arena reserves that same number of cable rows.  Transport along this equality
preserves the branch representation and the absolute addresses of its output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing CellAddressCircuit CellAddressPhysical VPVNP.VerifierNetwork

variable {s m m' n C d k w : ℕ} {σ : Type*} {F : Fields s m n C d k w σ}

/-- Transport of the cable rectangle preserves the entire embedding of cell codes. -/
@[simp] theorem CellAddressCircuit.Fields.castRect_cells (he : m = m') :
    (F.castRect rfl he).cells = F.cells := by
  subst m'
  rfl

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C} {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s}
    {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n} {x : σ → Bool}

/-- Every actual cable keeps its ordinal and the transported fields represent
the same sites, endpoints, widths and holes. -/
theorem CellAddressPhysical.Represents.castCables (he : m = m')
    (h : Represents N cell aux sites edges ports F x) :
    Represents N cell aux sites (edges.trans (finCongr he).toEmbedding) ports (F.castRect rfl he) x := by
  subst m'
  exact h

namespace RoutingOutputs

open VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

variable [Fintype σ] {J A o W : ℕ} {old : Fin J → Fin s} {live : Fin A → Fin n} {origin : ℕ}

/-- The issued word-addressed RAM image is also the image of the reindexed fields. -/
theorem Image.castCables (he : m = m') {mem : ℕ → ℕ} (h : Image F old live x origin mem) :
    Image (F.castRect rfl he) old live x origin mem := by
  subst m'
  exact h

/-- The report's private staging and internal-wire views form exactly the
same output frame after the cable rectangle is reindexed. -/
theorem castCables_withPrivateViews (he : m = m') (rest : Frame σ (Outputs o w)) :
    withPrivateViews (F.castRect rfl he) old rest = withPrivateViews F old rest := by
  subst m'
  rfl

/-- Reuse the word receipt of the geometry program at every appended output,
including the absolute offset past the original triples and routing arrays. -/
theorem castCables_privateWords (he : m = m') {mem : ℕ → Word W} {rest : Frame σ (Outputs o w)}
    (h : ∀ i : Fin ((C+(J+C))+o),
      mem (origin+m*3+count m C J A+i.val) =
        word W (value fun j => (withPrivateViews F old rest).eval x (.inl (i,j)))) :
    ∀ i : Fin ((C+(J+C))+o), mem (origin+m'*3+count m' C J A+i.val) =
      word W (value fun j => (withPrivateViews (F.castRect rfl he) old rest).eval x (.inl (i,j))) := by
  subst m'
  exact h

end RoutingOutputs

end Packing

end BorderVNP
end Computability
end OAI

end
