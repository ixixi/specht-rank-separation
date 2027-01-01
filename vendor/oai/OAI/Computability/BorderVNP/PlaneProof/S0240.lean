module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0231
public import OAI.Computability.BorderVNP.PlaneProof.S0226
public import OAI.Computability.BorderVNP.PlaneProof.S0234
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0067
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0227

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteLiteral

/-! # The free literal field at a field-valued processor

The literal address uses the encoded size of the program that actually runs.
After that program, the public decoder, role and handoff fields, and the first
advice bit, every following free position reads exactly its assigned bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {pc reg k routines R r w a d : ℕ}

/-- Absolute offset of the first free bit, using the actual field-program length. -/
abbrev freeStartWith (physical : Program) (r k reg w n : ℕ) :=
  FiniteBoot.offset physical k reg r w n

/-- The free literal follows the distributed reference bit of this same physical program. -/
theorem freeStartWith_eq_adviceOffsetWith_succ (physical : Program) (r k reg w n : ℕ) :
    freeStartWith physical r k reg w n = adviceOffsetWith physical r k reg w n + 1 := by
  simp only [freeStartWith,FiniteBoot.offset,adviceOffsetWith,entryLiteral,Nat.add_assoc]

/-- The whole free suffix on the true literal, in its original order. -/
theorem literal_splitWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∃ pref : List Bool, pref.length = freeStartWith physical r k reg w n ∧ F.literal j = pref ++ List.ofFn (S.free u j) := by
  intro G F
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let control := sitePrefix (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
  let first := programPrefix physical ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let cap := prefixCapacity r k reg w n
  refine ⟨first ++ control ++ List.replicate (cap-control.length) false ++ [S.advice u j],?_,?_⟩
  · have hc : control.length ≤ cap := sitePrefix_length_le ..
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,first,
      TeamTapeInput.length_parameters,length_setupBits,freeStartWith,FiniteBoot.offset,entryLiteral]
    dsimp only [cap] at *
    unfold cutWidth
    omega
  · change programPrefix physical ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,control,cap,payload,List.append_assoc]

/-- Read a supplied free bit on the same raw input that reaches the field
accumulator and its native row checker. -/
theorem literal_free_getWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ibase hbase starbase : ℕ) (z : Fin a) :
    let G := wiringWith physical P S d link n e fit
    ((G.processorFields u pin ext ibase hbase starbase).literal j)[freeStartWith physical r k reg w n+z.val]? =
      some (S.free u j z) := by
  intro G
  obtain ⟨pref,hl,eq⟩ := literal_splitWith physical P S link n e fit u j pin ext ibase hbase starbase
  rw [eq,←hl,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  simp

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchWiredSubstitution

/-! # The initial physical team contraction in the residue diagonal

The exterior assignment is shared across both endpoints of each physical link.
Every team's interior handoff and sorter variables are already private to its
placed parse verifier. Reassembling these two classes of indices gives the exact
formal substituted polynomial of Section 11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r t pins link inner k : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner (k+1) Edge)

/-- Reindex the full substituted table contraction as the exterior sum
of the products of independent, interior-summed team query batches. -/
theorem substituted_wired_queries (s : ℕ) (E : Type*) [CommRing E] (pin : Fin pins → Bool) :
    Diagonal.substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1), MvPolynomial.map (Int.castRingHom E)
        (∑ int : Edge → Bool, ∏ j : Fin r, labelQuery (Fin.last k)
          (0 : ParseTable.State (Fin (k+1) × Bool) s) (G.word pin ext int team j)) := by
  let eqv := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let value := fun links : Diagonal.Layout.Wire R r link Edge → Bool =>
    ∏ proc : Fin (R+1) × Fin r, MvPolynomial.map (Int.castRingHom E)
      (ParseTable.table _ k s (Diagonal.pairedQuery G.slot pin links proc))
  trans ∑ links, value links
  · unfold Diagonal.substituted
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro l _
    exact Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  rw [← eqv.sum_comp value, Fintype.sum_prod_type]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  simp only [map_sum,map_prod]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ints _
  dsimp only [value]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro u _
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro j _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  exact (universal_table_query k s (fun i => (G.slot (u,j) i).read pin (assignments ext ints))).trans
    (congrArg (labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s))
      (G.read_eq pin ext ints u j))

/-- Choose the term family on the fixed physical template before selecting
the private literal tails. The routing, hidden assignment type, local tables
and unary locations serve every such tail, simultaneously for all live pins. -/
theorem tagged_before_literals {Gadget : Type} {D a K w e W : ℕ}
    (p : UniversalMachine.Program) (s q depth : ℕ)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+Wires.innerWidth r K w e W ≤ k+1)
    (hr : ((k+1)+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let wire := Wires.ownerSlots (r := r) (k := K) (w := w) (e := e) (W := W)
    let G₀ := tapeWiring p (fun _ _ (_ : Fin a) => false) wire pins link (k+1) fit
    let M := (wiredGrid G₀ q depth order position).repeatGrid (R+1)
    let Param := Diagonal.PairedParameters k s
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin (R+1) × Unit) Param Gadget
        (Nat.clog 2 (r*(2*k+1)+1)) M (term z))) ∧
      ∀ (free : Fin (R+1) → Fin r → Fin a → Bool) (E : Type*) [CommRing E] (values : Gadget → E)
        (pin : Fin pins → Bool),
        let G := tapeWiring p free wire pins link (k+1) fit
        (∑ ext : Exterior R r link → Bool, ∑ z, M.value (fun v b y => interpret values (term z v b y))
          (fun u _ => publicBits G u.1 pin ext u.2)) = Diagonal.substituted E k s G.slot pin := by
  intro wire G₀ M Param
  have hr0 : 0 < r := (Nat.pow_pos (by omega : 0 < (k+1)+s+2)).trans_le hr
  let d := Fin.last k
  let state : ParseTable.State (Fin (k+1) × Bool) s := 0
  obtain ⟨H,inst,term,words,eqv⟩ := tagged_wired_batch_bundle (Gadget := Gadget) G₀ q depth (R+1) d state rfl
    (by simp [Nat.mul_comm]) hr (tape_edges_le r K w e W hr0) order position
  refine ⟨H,inst,term,words,?_⟩
  intro free E _ values pin G
  rw [substituted_wired_queries]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  refine (eqv E values (fun u => publicBits G u pin ext)).trans ?_
  exact Finset.prod_congr rfl fun u _ =>
    congrArg (MvPolynomial.map (Int.castRingHom E)) (wired_queries_actual G d state u pin ext)

/-- On the physical tape wiring and actual sorter/handoff edge type, the sum
over the public exterior links of the repeated grid's hidden contraction equals
the entire substituted row polynomial, for every live pin and coefficient ring. -/
theorem tagged_tapeWiring_contraction {Gadget : Type} {D a K w e W : ℕ}
    (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool) (s q depth : ℕ)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+Wires.innerWidth r K w e W ≤ k+1)
    (hr : ((k+1)+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let G := tapeWiring p free (Wires.ownerSlots (k := K) (w := w) (e := e) (W := W)) pins link (k+1) fit
    let M := (wiredGrid G q depth order position).repeatGrid (R+1)
    let Param := Diagonal.PairedParameters k s
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin (R+1) × Unit) Param Gadget
        (Nat.clog 2 (r*(2*k+1)+1)) M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E) (pin : Fin pins → Bool),
        (∑ ext : Exterior R r link → Bool, ∑ z, M.value (fun v b y => interpret values (term z v b y))
          (fun u _ => publicBits G u.1 pin ext u.2)) = Diagonal.substituted E k s G.slot pin := by
  obtain ⟨H,inst,term,words,eqv⟩ :=
    tagged_before_literals (pins := pins) (Gadget := Gadget) p s q depth fit hr order position
  exact ⟨H,inst,term,words,eqv free⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridRoutedFactors

/-! # Reading the original private rows after equality subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)

/-- At an original site, find the incident endpoint hop of each original lane. A
loop reads its source hop, as in the physical subdivision table. -/
noncomputable def endpointLane (v : N.Site) :
    CellBox.Lane N v → CellBox.Lane (N.subdivide routes) (.inl v)
  | .inl ⟨e,k⟩ =>
    if h : N.src e.val = v then .inl ⟨⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩,k⟩
    else .inl ⟨⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩,k⟩
  | .inr ⟨p,k⟩ => .inr ⟨⟨p.val, congrArg Sum.inl p.property⟩,k⟩

/-- The unchanged original descriptor follows its endpoint hops. At an inserted site
a truth table compares the two adjacent hop words bit for bit. -/
noncomputable def routedRule (original : ∀ v, Rule N v) :
    ∀ v, Rule (N.subdivide routes) v
  | .inl v =>
    match original v with
    | .truth f => .truth (fun b => f (b ∘ endpointLane N routes v))
    | .unary l report => .unary (endpointLane N routes v l) report
  | .inr j => .truth (fun b => decide (∀ k : Fin (N.width j.1),
      b (.inl ⟨⟨⟨j.1,j.2.castSucc⟩,Or.inr (by simp [Network.subdivide])⟩,k⟩) =
        b (.inl ⟨⟨⟨j.1,j.2.succ⟩,Or.inl (by simp [Network.subdivide])⟩,k⟩)))

variable {R : Type*} [Zero R] [One R]

/-- Turn the private rule's physical Boolean response into a guard over any zero-one
coefficient type. Reports are supplied once from the exterior use-bit directory. -/
noncomputable def guardedTable (original : ∀ v, Rule N v) (use : Port → Bool) : N.Tables R :=
  fun v a x => if (original v).passes (fun
    | .inl ⟨e,i⟩ => a e i
    | .inr ⟨p,i⟩ => x p i) use then 1 else 0

/-- The actual table computed by the routed one-copy descriptors agrees at every
local entry with the paper's equality subdivision of the original guarded rows. -/
theorem guarded_routed (original : ∀ v, Rule N v) (use : Port → Bool) :
    guardedTable (R := R) (N.subdivide routes) (routedRule N routes original) use =
      N.subdivideTables routes (guardedTable N original use) := by
  funext v a x
  cases v with
  | inl v =>
    cases hr : original v with
    | truth f =>
      simp only [guardedTable,routedRule,hr,Rule.passes,Network.subdivideTables,Function.comp_def]
      apply congrArg (fun b => if f b then (1:R) else 0)
      funext l
      rcases l with ⟨e,i⟩ | ⟨p,i⟩
      · by_cases h : N.src e.val = v <;> simp [endpointLane,h]
      · rfl
    | unary l report =>
      simp only [guardedTable,routedRule,hr,Rule.passes,Network.subdivideTables]
      apply congrArg (fun b => if b == use report then (1:R) else 0)
      rcases l with ⟨e,i⟩ | ⟨p,i⟩
      · by_cases h : N.src e.val = v <;> simp [endpointLane,h]
      · rfl
  | inr j =>
    simp only [guardedTable,routedRule,Rule.passes,Network.subdivideTables,decide_eq_true_eq]
    split <;> rename_i he
    · exact (ite_eq_left (funext he)).symm
    · exact (ite_eq_right (fun h => he (congrFun h))).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalGridHosts

/-! # Bottom attachment hosts in the actual prewired processor grid

The public input is the processor-major prefix of the full slot envelope.
Its quotient by the grid block width selects the actual deck tile, and
its remainder selects the lane. Bottom copies share that tile but retain
separate lane slices. Different outer groups have separate copies of the tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch.Prewire

/-- Total lookup of an ordinal in the actual tile order. Out-of-range addresses
select the first tile, including for a block with no occupied input slots. -/
def baseHost {S : Type} [Fintype S] [Nonempty S] (order : Fin (Fintype.card S) ≃ S)
    (i : ℕ) : S :=
  if h : i < Fintype.card S then order ⟨i,h⟩ else order ⟨0,Fintype.card_pos⟩

/-- An actual tile number is read directly from the given physical ordering. -/
theorem baseHost_val {S : Type} [Fintype S] [Nonempty S]
    (order : Fin (Fintype.card S) ≃ S) (i : Fin (Fintype.card S)) :
    baseHost order i.val = order i := by simp [baseHost]

variable {R r t pins link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge)

/-- The live processor rows fit inside the full paper slot envelope. -/
theorem publicRoom : r * publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

/-- The processor ordinals fit into the actual rounded number of tile words. -/
theorem gridRoom {V : ℕ} (hV : 0 < V) :
    r * publicWidth G ≤ V * blockWidth (r*n) V :=
  (publicRoom G).trans ((ceilDiv_le_iff_le_mul hV).mp le_rfl)

/-- The exact live-slot embedding of one processor array into the actual grid
words, including all the unused lanes at the end of the full slot envelope. -/
def wiredLane (V : ℕ) (hV : 0 < V) :
    (Fin r × Fin (publicWidth G)) ↪ (Σ _ : Fin V, Fin (blockWidth (r*n) V)) :=
  ((finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (publicRoom G))).trans
    (leafSlot hV (r*n))).trans (Equiv.sigmaEquivProd _ _).symm.toEmbedding

/-- The selected tile and lane are the Euclidean quotient and remainder of
the processor's ordinal, using the full envelope width. -/
theorem wiredLane_coordinates {V : ℕ} (hV : 0 < V) (p : Fin r × Fin (publicWidth G)) :
    let a := wiredLane G V hV p
    a.1.val = (finProdFinEquiv p).val / blockWidth (r*n) V ∧
      a.2.val = (finProdFinEquiv p).val % blockWidth (r*n) V := ⟨rfl,rfl⟩

variable {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The installed input port of the actual wired deck grid is at the tile
containing its live ordinal. -/
theorem wired_attach (p : Fin r × Fin (publicWidth G)) :
    (wiredGrid G q depth order position).attach p =
      baseHost order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) :=
  (baseHost_val order (wiredLane G _ Fintype.card_pos p).1).symm

/-- The actual owner used when packing the input into one word per deck tile. -/
theorem wired_aligned (p : Fin r × Fin (publicWidth G)) :
    order (wiredLane G _ Fintype.card_pos p).1 = (wiredGrid G q depth order position).attach p := rfl

/-- Every bottom copy uses the same original tile for a processor ordinal. -/
theorem repeat_attach (copies : ℕ) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    ((wiredGrid G q depth order position).repeatGrid copies).attach (i,p) =
      baseHost order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) :=
  wired_attach G q depth order position p

/-- Packing repeated inputs puts each real bit in the corresponding copy slice of its
original tile, exactly as in the forward external packing operation. -/
theorem repeat_lane (copies : ℕ) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let V := Fintype.card (Fin q → Deck (depth+2))
    let g := blockWidth (r*n) V
    let a := Network.repeatLane (fun _ : Fin V => g) (wiredLane G V Fintype.card_pos) copies (i,p)
    order a.1 = ((wiredGrid G q depth order position).repeatGrid copies).attach (i,p) ∧
      a.2.val = i.val*g + (finProdFinEquiv p).val%g := by
  refine ⟨rfl,?_⟩
  let V := Fintype.card (Fin q → Deck (depth+2))
  change (finProdFinEquiv p).val % blockWidth (r*n) V + blockWidth (r*n) V * i.val =
    i.val * blockWidth (r*n) V + (finProdFinEquiv p).val % blockWidth (r*n) V
  ac_rfl

/-- Split a team into its outer pack and bottom copy in physical row-major order. -/
def teamBlocks (groups copies : ℕ) (h : groups*copies = R+1) :
    Fin (R+1) ≃ Fin groups × Fin copies :=
  (finCongr h.symm).trans finProdFinEquiv.symm

/-- The two public team coordinates are exactly the quotient and remainder. -/
theorem teamBlocks_coordinates (groups copies : ℕ) (h : groups*copies = R+1) (u : Fin (R+1)) :
    ((teamBlocks groups copies h u).1.val, (teamBlocks groups copies h u).2.val) =
      (u.val / copies,u.val % copies) := rfl

/-- In the initial parallel array the team-major index selects one outer grid.
Within that grid the bottom copy has the processor's physical block host. -/
theorem parallel_attach (groups copies : ℕ) (h : groups*copies = R+1)
    (u : Fin (R+1)) (p : Fin r × Fin (publicWidth G)) :
    let M := (wiredGrid G q depth order position).repeatGrid copies
    let z := teamBlocks groups copies h u
    (Network.parallel (fun _ : Fin groups => M)).attach (z.1,(z.2,p)) =
      ⟨z.1,baseHost (S := Fin q → Deck (depth+2)) order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2))))⟩ :=
  congrArg (Sigma.mk (teamBlocks groups copies h u).1) (repeat_attach G q depth order position copies _ p)

private def groupAddress (groups V W : ℕ) :
    Fin groups × (Σ _ : Fin V, Fin W) ≃ (Σ _ : Fin groups × Fin V, Fin W) where
  toFun a := ⟨(a.1,a.2.1),a.2.2⟩
  invFun a := (a.1.1,⟨a.1.2,a.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The real team, processor and bit input embedded in the public words of
the entire flat array of grouped bottom packs. -/
def groupedLane (V : ℕ) (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1) :
    PublicPort R r (G.program.length+t) link ↪
      (Σ _ : Fin groups × Fin V, Fin (copies * blockWidth (r*n) V)) :=
  let row := Fin r × Fin (publicWidth G)
  let lanes := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies
  ((((teamBlocks groups copies h).prodCongr (Equiv.refl row)).trans
    (Equiv.prodAssoc (Fin groups) (Fin copies) row)).toEmbedding.trans
    ((Function.Embedding.refl _).prodMap lanes)).trans (groupAddress groups V _).toEmbedding

/-- The physical grouped address records the outer team group, the true tile
ordinal and the bottom copy's slice followed by the original lane. -/
theorem groupedLane_coordinates {V : ℕ} (hV : 0 < V) (groups copies : ℕ)
    (h : groups*copies = R+1) (p : PublicPort R r (G.program.length+t) link) :
    let a := groupedLane G V hV groups copies h p
    let g := blockWidth (r*n) V
    a.1.1.val = p.1.val / copies ∧ a.1.2.val = (teamOrdinal p).val / g ∧
      a.2.val = p.1.val % copies * g + (teamOrdinal p).val % g := by
  refine ⟨rfl,rfl,?_⟩
  change (teamOrdinal p).val % blockWidth (r*n) V + blockWidth (r*n) V * (p.1.val % copies) =
    p.1.val % copies * blockWidth (r*n) V + (teamOrdinal p).val % blockWidth (r*n) V
  ac_rfl

/-- The actual parallel grouped networks attach the address of each real
public lane to its outer pack and its original deck tile. -/
theorem grouped_attach (groups copies : ℕ) (h : groups*copies = R+1)
    (p : PublicPort R r (G.program.length+t) link) :
    let V := Fintype.card (Fin q → Deck (depth+2))
    let N := (wiredGrid G q depth order position).groupedRepeat (fun _ : Fin V => blockWidth (r*n) V) order copies
    let a := groupedLane G V Fintype.card_pos groups copies h p
    (Network.parallel (fun _ : Fin groups => N)).attach a.1 =
      ⟨(teamBlocks groups copies h p.1).1,baseHost (S := Fin q → Deck (depth+2)) order
        ((teamOrdinal p).val / blockWidth (r*n) V)⟩ :=
  parallel_attach G q depth order position groups copies h p.1 p.2

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundHistory

/-!
# The actual physical output at a public histogram

The history stores its computed state, which can reindex a pack. The final
motion acts directly on the network produced by the last combining step.
Its tensor and its measured costs agree with the stored state, and its
midpoints satisfy the canonical convention by construction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open BorderVNP.Packing BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch.Round Finset
open scoped Classical

/-- The maximum over the individual input sites of a flat K^b leaf array. -/
noncomputable def maximumLeaf {k b : ℕ} (hk : 0 < k) {A : Type*} (flat : Fin (k^b) → A)
    (cost : A → ℝ) := univ.sup' ⟨⟨0,pow_pos hk _⟩,mem_univ _⟩ (fun i => cost (flat i))

/-- Every physical input leaf is bounded by the maximum over this very tuple. -/
theorem leaf_le_maximum {k b : ℕ} (hk : 0 < k) {A : Type*} (flat : Fin (k^b) → A) (cost : A → ℝ)
    (i : Fin (k^b)) : cost (flat i) ≤ maximumLeaf hk flat cost := le_sup' (fun j => cost (flat j)) (mem_univ i)

/-- A pointwise bound on the original leaf array holds at every nested leaf of the program. -/
theorem allLeaves_of_flat {k : ℕ} {A : Type*} (test : A → Prop) (b : ℕ) (flat : Fin (k^b) → A)
    (hf : ∀ i, test (flat i)) : allLeaves test b (leavesEquiv k A b flat) := by
  induction b with
  | zero => exact hf 0
  | succ n ih => exact fun i => ih (fun j => flat (copyIndex k n (i,j))) (fun j => hf _)

namespace Program

variable {I : Type} [Fintype I] {k b D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

/-- Use the installed physical layout and local tables at the final physical node. -/
noncomputable def executed : (n : ℕ) → (F.system.layer n).Name →
    PlacedPack D (Port k P n) (width bits k n) K I (depth n)
  | 0, z => view 0 z
  | j+1, z => (F.step ⟨j,z.2.1.down⟩ (fun i => (F.system.layer j).state (z.1 i))).result e z.2.2

set_option maxHeartbeats 2000000 in
/-- All measured state coordinates and the tensor survive any reindexing at storage. -/
theorem executed_coordinates (n : ℕ) (z : (F.system.layer n).Name) :
    (F.executed n z).pack.tensor = (view n ((F.system.layer n).state z)).pack.tensor ∧
    (F.executed n z).length = (view n ((F.system.layer n).state z)).length ∧
    (F.executed n z).concentration = (view n ((F.system.layer n).state z)).concentration := by
  cases n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ j =>
    let i : Fin b := ⟨j,z.2.1.down⟩
    let c := fun a => (F.system.layer j).state (z.1 a)
    let x : (F.step i c).Index e := z.2.2
    exact ⟨funext (fun t => (F.tensor i c x t).symm),(F.length i c x).symm,(F.concentration i c x).symm⟩

/-- The actual output at every positive stage has the terminal midpoint convention. -/
theorem executed_canonical {n : ℕ} (hn : 0 < n) (z : (F.system.layer n).Name) : (F.executed n z).canonical := by
  cases n with
  | zero => omega
  | succ j => exact PlacedStep.result_canonical _ e _

/-- Attained terminal profiles for the original flat input tuple. -/
abbrev Hist (flat : Fin (k^b) → A 0) := (F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).Index

/-- Actual final placed network of an attained terminal profile. -/
noncomputable def terminal (flat : Fin (k^b) → A 0) (x : F.Hist flat) :=
  F.executed b ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term x)

/-- Exact tensor expansion at the true final physical pack, with the original flat port ordering. -/
theorem terminal_tensor (flat : Fin (k^b) → A 0) (ports : Ports (fun z : Fin (k^b) × P => bits z.2)) :
    (parallelPacks (fun i => (view 0 (flat i)).pack)).tensor ports =
      ∑ x : F.Hist flat, (flattenPack b (F.terminal flat x).pack).tensor ports := by
  apply (F.system.tensor_flatHistories _ F.exact b le_rfl flat ports).trans
  apply sum_congr rfl
  intro x _
  rw [tensor_flattenPack,tensor_flattenPack]
  exact congrFun (F.executed_coordinates b ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term x)).1.symm (nestedPorts bits k b ports)

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundCatalog

/-!
# A fixed terminal segment catalog determines a uniform return to sites

Preparation of the physical last step supplies finite lifted endpoint pairs
before the input fan-in or the cover depth is specified. Restricting this set
to its permitted lengths gives the finite length list for the site motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Cover BorderVNP.Cover.Frame
open BorderVNP.Crossing Finset
open scoped Classical

/-- Every positive charged segment has its actual length in the fixed terminal catalog. -/
def FitsCatalog {I : Type} [Fintype I] {D l : ℕ} {P : Type} {R : Type*} {bits : P → ℕ}
    (p : PlacedPack D P bits R I l) (V : Set (SegmentType I)) (h : ℝ) : Prop :=
  ∀ e : Wires p.pack p.active,
    dist (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) ≤ h ∧
    ∃ v ∈ V, Realizes (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) v.ends

/-- The result of moving one physical terminal pack and returning its vertices to sites.
The site data refer to the identical underlying algebraic pack. -/
structure SiteOutput {I : Type} [Fintype I] {D l : ℕ} {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
    (p : PlacedPack D P bits R I l) (d : ℕ) (L A Cout : ℝ) (H : ℕ) where
  /-- Integral addresses and allowed nonlocal moves in the final site pack. -/
  routes : SiteRoutes p.pack I d L
  /-- Actual remaining site width. -/
  width_le : routes.nonlocalWidth ≤ A*p.length
  /-- Actual site incidence concentration. -/
  concentration_le : routes.incidenceConcentration ≤ Cout*p.concentration
  /-- Both modes of the record count under this very same realization. -/
  records_le : ∀ (ex : Bool) (prior payload : p.pack.layout.Site → ℕ) (M : ℕ),
    (∀ t, localRecords p.pack.layout ex prior payload (fun v => productAddress l (p.site v) = t) ≤ M) →
    ∀ t, localRecords p.pack.layout ex prior payload (fun v => reduceMove d (routes.origin v) = t) ≤ H*M

/-- The bounded terminal segment population furnished by the last step gives uniform
site bounds with the length coefficient and site budget fixed before the catalog. -/
theorem terminal_catalog_rounding : ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), 4*h ≤ 1 →
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ (V : Set (SegmentType I)), V.Finite → ∃ (a H : ℕ) (Cout : ℝ), 0 ≤ Cout ∧
      ∀ {d l D : ℕ} (_η : l+1 = d+2+2*a) {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
        (p : PlacedPack D P bits R I l), p.canonical → FitsCatalog p V h →
        Nonempty (SiteOutput p (d+1) L (Fintype.card I*C) Cout H) := by
  classical
  obtain ⟨C,hC,round⟩ := final_site_rounding
  refine ⟨C,hC,?_⟩
  intro I _ h h4
  obtain ⟨L,hL,hgen,prep⟩ := round I h
  refine ⟨L,hL,hgen,?_⟩
  intro V hV
  let S := {v : SegmentType I | v ∈ V ∧ dist v.ends.1 v.ends.2 ≤ h}
  have hS : S.Finite := hV.subset (fun _ hv => hv.1)
  let := hS.fintype
  let r (s : S) := dist s.val.ends.1 s.val.ends.2
  obtain ⟨a,m,N,H,u,hu,run⟩ := prep r (fun _ => dist_nonneg) (fun s => by linarith [s.property.2])
    (fun s => s.property.2)
  refine ⟨a,H,2*N,by positivity,?_⟩
  intro d l D η P _ R bits p hcanon hfit
  have htag (e : Wires p.pack p.active) : ∃ j : S,
      dist (levelCast η (p.site (p.pack.layout.src e.val))) (levelCast η (p.site (p.pack.layout.dst e.val))) = r j := by
    obtain ⟨hcap,v,hv,_,_,_,he⟩ := hfit e
    exact ⟨⟨v,hv,he.le.trans hcap⟩,(levelCast_dist η _ _).trans he.symm⟩
  choose tag ht using htag
  obtain ⟨_,s,_,_,hw,hx,hr⟩ := run d p.pack (levelCast η ∘ p.site) p.active tag ht
  obtain ⟨hW,hX⟩ := p.final_coordinates η hcanon
  rw [hW] at hw
  rw [hX] at hx
  refine ⟨⟨s,hw,hx,?_⟩⟩
  intro ex prior payload M hold t
  apply hr ex prior payload M _ t
  have htrans {n : ℕ} (eqn : l+1 = n) : ∀ s,
      localRecords p.pack.layout ex prior payload (fun v =>
        (fun k => addressAt n (by omega) (levelCast eqn (p.site v) k)) = s) ≤ M := by
    subst n; exact hold
  exact htrans η

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenActualTemplate

/-!
# Preparing the physical stage before choosing the epoch fan-in

The common radius is fixed before any round. Each current finite catalog
then determines a finite frame table, relative bins, a depth floor and the
next site catalog. The same stage operates on arbitrary admissible children,
and every histogram branch returns a new admissible placed pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive CombiningStep
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

omit [Field K] in
private theorem PlacedStep.Measurements.withFits {P I U : Type} [Fintype I] [Fintype U]
    {bits : P → ℕ} {k d d' : ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {s : PlacedStep m U d' child} {hk : 0 < k} {h h' ν ν' u v : ℝ}
    (M : PlacedStep.Measurements s hk h ν u v) (hh : h ≤ h') (hn : ν ≤ ν') :
    Nonempty (PlacedStep.Measurements s hk h' ν' u v) :=
  ⟨{M with fits := s.placed.fits_mono _ _ _ _ hh hn M.fits}⟩

/-- One actual stage at the prepared scale. The physical preservation of the
relative site list and radius holds for every possible joint histogram. -/
theorem PreparedBins.stageTemplate {S : Finset (HyperbolicHost (Cube D))} {h H ν θ η : ℝ}
    (B : PreparedBins D S h η) (hh : 0 ≤ h) (hH : h ≤ H) (hθ : θ ≤ ν)
    (hsafe : θ ≤ 4) (hη : η ≤ θ/4) : Nonempty (StageTemplate e (Cube D) h H ν S) := by
  obtain ⟨n,l,u,v,hu,hv,run⟩ := (B.eventually_measured (K := K) hh hη).exists
  refine ⟨{
    Bin := B.Bin
    nextSites := B.successorSites n e
    word := n
    floor := l
    meanFactor := u
    motionFactor := v
    nonneg := ⟨hu,hv⟩
    run := ?_
  }⟩
  intro d hd k hk P bits child prep
  obtain ⟨L,ω,g,hold,hchart,hproject,⟨measure⟩⟩ := run d hd (m := m) hk child
    (fun i => (prep i).sites) (fun i => (prep i).short) (fun i => (prep i).midpoint)
  let step := B.placedStep child L ω g
  refine ⟨step,measure.withFits hH hθ,?_⟩
  intro q
  obtain ⟨s,c⟩ := B.result_catalog child L ω g e (fun i => (prep i).sites) hold hchart hproject hsafe measure.fits q
  exact Catalog.PlacedAt.result e step q _ _ s c

/-- Fix one positive radius cap, at most one eighth, simultaneously for every
catalog that might arise in any later round. This leaves the radius needed for
final site rounding, while the quantitative saving still uses its original scale. -/
theorem exists_stageTemplates {H ν : ℝ} (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ S : Finset (HyperbolicHost (Cube D)),
      Nonempty (StageTemplate e (Cube D) h H ν S) := by
  let θ := min ν 1
  have hθ : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  have hη : 0 < η := div_pos hθ (by norm_num)
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) hη
  let h := min (min H h₀) (1/8)
  have pos : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have hs : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,pos,min_le_right ..,?_⟩
  intro S
  obtain ⟨B⟩ := charts h ⟨pos,hs.trans (min_le_right ..)⟩ S
  exact B.stageTemplate e pos.le (hs.trans (min_le_left ..)) (min_le_left ..)
    ((min_le_right ν (1:ℝ)).trans (by norm_num)) le_rfl

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStageRecords

/-!
# Keeping both physical record bounds on the selected stage path

The record bound quantifies over all prior records and private payloads
on the actual child sites and over both counting modes. One joint choice
of motion and placement supplies the analytic measurements, successor
catalog membership and physical record update for every histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Epoch Crossing Adaptive
open scoped Classical

variable {D m k b d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P B : Type} [Fintype I]
    [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}

/-- A uniform bound on descriptor count and expanded weight at every
output tile, for arbitrary input site data on this exact chosen step. -/
def PlacedStep.RecordFactor (s : PlacedStep m B d' child) (e : PaidIdentity K D m) (C : ℕ) : Prop :=
  ∀ [Fintype P] (q : s.Index e) (ex : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
    (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
      (fun v => productTileName d ((child i).site v) = t) ≤ M) →
    ∀ o, 1 + s.resultLocalRecords e q ex prior payload o ≤ C*k*(1+M)

namespace Adaptive

variable {e : PaidIdentity K D m} {hCap hSaving ν : ℝ} {S : Finset (HyperbolicHost I)}

/-- A stage's jointly realizable record factor. All future table entries,
fan-ins, quotient levels, and histograms use the same C. -/
def StageTemplate.HasRecordFactor (t : StageTemplate e I hCap hSaving ν S) (C : ℕ) : Prop :=
  ∀ (d : ℕ), t.floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*t.word)), (∀ i, Catalog.PlacedAt S hCap (child i)) →
    ∃ s : PlacedStep m t.Bin d child,
      Nonempty (PlacedStep.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q)

/-- Transport the joint record and motion certificate along a scheduled level equality. -/
theorem StageTemplate.HasRecordFactor.atLevel {t : StageTemplate e I hCap hSaving ν S} {C : ℕ}
    (cert : t.HasRecordFactor C) {old next : ℕ} (heq : old = next+2*t.word) (hf : t.floor ≤ next)
    (hk : 0 < k) (child : Fin k → PlacedPack D P bits K I old) (valid : ∀ i, Catalog.PlacedAt S hCap (child i)) :
    ∃ s : PlacedStep m t.Bin next child,
      Nonempty (PlacedStep.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact cert next hf hk child valid

/-- One actual program carries both its measurements and a uniform record
factor for each selected step. All stored sites, wires and payload slots
are the physical output of that same selected histogram. -/
theorem StagePath.program_at_start_records (path : StagePath b e I hCap hSaving ν)
    (C : Fin b → ℕ) (hc : ∀ i, (path.pattern i).HasRecordFactor (C i))
    (last lastFloor high : ℕ) (hh : path.threshold last lastFloor ≤ high) (hk : 0 < k) :
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val),
      (∀ i c, Nonempty (PlacedStep.Measurements (F.step i c) hk hSaving ν
        (path.pattern i).meanFactor (path.pattern i).motionFactor)) ∧
      (∀ i c, (F.step i c).RecordFactor e (C i)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let word := fun i => (path.pattern i).word
  let terminal := high - Levels.totalDrop word last
  obtain ⟨_,_,floor⟩ := Levels.of_start word last lastFloor (fun i => (path.pattern i).floor) hh
  apply path.exists_program_with last high hk (fun i _ s => s.RecordFactor e (C i))
  intro i c
  obtain ⟨s,meas,records,closed⟩ := (hc i).atLevel (Levels.step_depth word terminal last i)
    (floor i) hk (fun j => (c j).val) (fun j => (c j).property)
  exact ⟨s,meas,records,fun q => path.next i ▸ closed q⟩

end Adaptive
end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseFitted

/-!
# Canonical crossings on the publicly sorted disjoint input

The public allocator sorts the merged input cables by occupied stable rows.
Only the endpoint data and bin tags are transported from the original
cables. The physical placement is rebuilt on the resulting interval
partition, so its hooks refer to precisely the slots selected in that order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive Hecke Packing CombiningStep PackMotions
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

namespace CanonicalPlacement

variable {D : ℕ} [NeZero D] {S T P : Type} [Fintype S] [Fintype T]
    {bits : P → ℕ} {K Q : Type*} [PseudoMetricSpace Q] {window : Set (HyperbolicHost (Cube D))}
    {rows : ℕ} (r : S → ℝ) (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin rows)
    (data : p.layout.Edge → Option (Segment T S window)) (old : p.layout.Site → Q)
    (project : T → HyperbolicHost (Cube D) → Q)

omit [NeZero D] [Fintype S] [Fintype T] in
/-- Relabeling every physical cable transports its two exact endpoint
realizations and true length, before selecting any sorted interval. -/
theorem Realizes.dense (realized : Realizes r p data old project) :
    Realizes r (DirectoryCircuit.densePack p slot) (data ∘ (Names.denseSlot p.layout slot).symm) old project := by
  let ep := Names.denseSlot p.layout slot
  have src (x : p.layout.Edge) : (Names.denseLayout p.layout slot).src (ep x) = p.layout.src x :=
    Names.src_slot p.layout _ _ x
  have dst (x : p.layout.Edge) : (Names.denseLayout p.layout slot).dst (ep x) = p.layout.dst x :=
    Names.dst_slot p.layout _ _ x
  constructor
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.src (ep x) = p.layout.src x from src x]
    exact realized.src x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.dst (ep x) = p.layout.dst x from dst x]
    exact realized.dst x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.src (ep x) = p.layout.src x from src x,
      show (DirectoryCircuit.densePack p slot).layout.dst (ep x) = p.layout.dst x from dst x]
    exact realized.length x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)

end CanonicalPlacement

namespace PreparedBins

variable {D m d n k rows : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows)

/-- Carried tags from the actual sampled children, before stable row sorting. -/
noncomputable abbrev publicBin :=
  jointBin (fun i => (child i).pack)
    (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω

/-- Exact type of the installation on the publicly reordered merged pack. -/
abbrev DensePlacement (m : ℕ) := Placement (m := m) (DirectoryCircuit.densePack (raw child) slot)
  (CutCircuit.denseBin (raw child).layout slot (B.publicBin child L ω))
  (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))

/-- The physical stage selected by the public motion and the actual stable
input row injection. The permutation ranks the entire merged pack. -/
noncomputable def densePlacedStep (g : B.DensePlacement child L ω slot m) :
    Stage m B.Bin d child where
  rowCount := rows
  slot := slot
  bin := B.publicBin child L ω
  perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart
  positive := fun _ => true
  placed := g

omit [Field K] in
set_option maxHeartbeats 1000000 in
/-- At every sufficiently deep quotient and every sampled motion, the
actually sorted interval allocator has a fitted physical placement. Its
endpoint lifts are constructed from its own selected edges. -/
theorem dense_fitted {θ : ℝ} (hh : 0 ≤ h) (hη : η ≤ θ/4) :
    ∃ floor : ℕ, ∀ d ≥ floor, ∀ {n m k rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows), ∃ g : B.DensePlacement child L ω slot m,
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) ∧
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
      g.project = (fun a => tileProject a.1) ∧
      let s := B.densePlacedStep child L ω slot g
      g.fits s.input s.label s.perm s.orient h θ := by
  obtain ⟨floor,realizes⟩ := parallel_realizes (D := D) (K := K) (S := B.types) (2*h) (by linarith)
  refine ⟨floor,?_⟩
  intro d hd n m k rows P bits child L ω slot
  let input := fun i => (child i).pack
  let active := fun i => (child i).active
  let shape := fun w : Active input active => (L.kind w).val
  let r := fun t : B.types => t.val.radius
  let old := movedOld input ω (childSites child)
  let data := parallelData input active L.kind shape L.lift ω
  let p := raw child
  let ep := Names.denseSlot p.layout slot
  have re := realizes (d+1) (by omega) n k input active L.kind shape L.lift ω r (childSites child)
    (fun _ => rfl) (fun w => mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num))
    L.src L.dst
  have rd := re.dense r p slot data old tileProject
  have hbin : CanonicalPlacement.bin r B.chart (DirectoryCircuit.densePack p slot) (data ∘ ep.symm) =
      CutCircuit.denseBin p.layout slot (B.publicBin child L ω) :=
    congrArg (fun tag => tag ∘ ep.symm) (parallel_bin input active L.kind shape L.lift ω r B.chart)
  have fitted := CanonicalPlacement.exists_placement (m := m) r B.chart (DirectoryCircuit.densePack p slot)
    (data ∘ ep.symm) old tileProject tileProject_nonexpanding rd
    (fun t => ⟨t.val.positive.le,B.short _ t.property⟩) hη
  rw [hbin] at fitted
  obtain ⟨g,hg,hc,hp,hfit⟩ := fitted
  exact ⟨g,hg,hc,hp,hfit⟩

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseTemplates

/-!
# Prepared geometry on the stable public cable order

Every possible sparse row embedding names the merged input before interval
allocation. A prepared stage returns its actual matched crossing, including
the given row capacity and names. The next relative catalog also survives
reindexing the attained output by the public storage directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {I P : Type} [Fintype I] {bits : P → ℕ} {e : PaidIdentity K D m}

/-- Finite geometric constants and motion tables at one publicly sorted stage. -/
structure StageTemplate (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ)
    (S : Finset (HyperbolicHost I)) where
  /-- Relative bin names inside one tile. -/
  Bin : Type
  /-- All such names have a fixed finite enumeration. -/
  [finite : Fintype Bin]
  /-- The uniformly valid next list of relative sites. -/
  nextSites : Finset (HyperbolicHost I)
  /-- Hecke word cutoff for this round. -/
  word : ℕ
  /-- Lowest admissible output level. -/
  floor : ℕ
  /-- Bound for the normalized ideal bin mean. -/
  meanFactor : ℝ
  /-- Bound for the chosen whole-pack motion deviation. -/
  motionFactor : ℝ
  /-- Both quantitative coefficients are nonnegative. -/
  nonneg : 0 ≤ meanFactor ∧ 0 ≤ motionFactor
  /-- Realize the stage on any actual ordered input, with closure on every histogram. -/
  run : ∀ (d : ℕ), floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*word)), (∀ i, PlacedAt S hCap (child i)) →
    ∀ (rows : ℕ) (slot : (raw child).layout.Edge ↪ Fin rows),
      ∃ s : Stage m Bin d child, s.rowCount = rows ∧ (∀ x, (s.slot x).val = (slot x).val) ∧
        Nonempty (Stage.Measurements s hk hSaving ν meanFactor motionFactor) ∧
        ∀ q : s.Index e, PlacedAt nextSites hCap (s.result e q)

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ}

/-- Ordered sequence of preparations, fixed before the fan-in and absolute level. -/
abbrev StagePath (b : ℕ) (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ) :=
  Adaptive.PreparedPath b (StageTemplate e I hCap hSaving ν) (fun _ t => t.nextSites)

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

/-- Cover level at stage j, including the final site-rounding drop. -/
def depth (last high j : ℕ) :=
  let word := fun i => (path.pattern i).word
  Adaptive.Levels.level word (high - Adaptive.Levels.totalDrop word last) last j

/-- A sufficient uniform starting depth for all rounds. -/
def threshold (last lastFloor : ℕ) :=
  Adaptive.Levels.totalDrop (fun i => (path.pattern i).word) last + (lastFloor + ∑ i, (path.pattern i).floor)

/-- The physical states, each accompanied by its prepared geometric validity. -/
abbrev State (P : Type) (bits : P → ℕ) (k last high j : ℕ) :=
  {p : PlacedPack D (Adaptive.Port k P j) (Adaptive.width bits k j) K I (path.depth last high j) //
    PlacedAt (path.catalog j) hCap p}

end StagePath

variable {d : ℕ} (p : PlacedPack D P bits K I d)

omit [NeZero D] [Field K] in
/-- Reindexing all cables at their public stored row preserves the geometric
input predicate, including every distinct charged midpoint and the common cap. -/
theorem placedAt_dense {S : Finset (HyperbolicHost I)} (hp : PlacedAt S hCap p)
    {rows : ℕ} (slot : p.pack.layout.Edge ↪ Fin rows) : PlacedAt S hCap (p.dense slot) := by
  let f := Names.denseSlot p.pack.layout slot
  refine ⟨hp.sites,?_,?_⟩
  · intro e he
    obtain ⟨x,rfl⟩ := f.surjective e
    have hs := p.dense_endpoints slot x
    have ha := (p.dense_marks slot x).1
    rw [hs.1,hs.2]
    exact hp.short x (ha ▸ he)
  · intro e he
    obtain ⟨x,rfl⟩ := f.surjective e
    have hs := p.dense_endpoints slot x
    have ha := p.dense_marks slot x
    obtain ⟨hc,hne⟩ := ((p.dense slot).active_iff _).mp he
    rw [hs.1,hs.2] at hne
    rw [ha.2,hs.1,hs.2]
    exact hp.midpoint x ((p.active_iff x).mpr ⟨ha.1 ▸ hc,hne⟩)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedTieCount

/-! # Exact tie count at an inherited site of a selected crossing

Old incident cable–band pairs are in bijection with the live successor wires
read by the old table. A cut self-loop uses its source hook. Every attached
external port contributes one additional tie.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
  (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (v : p.layout.Site)

private noncomputable abbrev L := (output e p bin perm positive first q).layout
private noncomputable abbrev selected := (partition p.layout bin perm m).selected

/-- The live wire IDs tied to the inherited slab at this old site. -/
abbrev TiedWires := {c : (L e p bin perm positive first q).Edge //
  gathered e p bin perm positive first q (.inl v) c ∧
    ((L e p bin perm positive first q).src c = .inl v ∨ (L e p bin perm positive first q).dst c = .inl v)}

private noncomputable def toTie (z : Incident p.layout v × Band D) :
    TiedWires e p bin perm positive first q v :=
  let wire := oldBandWire e p bin perm positive first q v z.1 z.2
  ⟨wire.val,by
    dsimp only [wire]
    unfold oldBandWire
    split
    · split
      · exact trivial
      · assumption
    · exact trivial,wire.property⟩

/-- Every distinct old cable–band pair names exactly one tied physical successor
wire at this site, including empty bands and the source side of a cut loop. -/
noncomputable def tiedWiresEquiv : (Incident p.layout v × Band D) ≃ TiedWires e p bin perm positive first q v := by
  apply Equiv.ofBijective (toTie e p bin perm positive first q v)
  constructor
  · intro s t h
    apply oldBandWire_injective e p bin perm positive first q v
    exact Subtype.ext (congrArg (fun z : TiedWires e p bin perm positive first q v => z.val) h)
  · rintro ⟨wire,hok,hat⟩
    rcases wire with (c | c) | c | z
    · have hs : p.layout.src c.val.1 = v := by
        rcases hat with hs | hd
        · exact Sum.inl.inj hs
        · cases hd
      refine ⟨(⟨c.val.1,Or.inl hs⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∈ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_left hmem,dite_eq_left hs]
      rfl
    · have hd : p.layout.dst c.val.1 = v := by
        rcases hat with hd | h
        · exact Sum.inl.inj hd
        · cases h
      have hs : p.layout.src c.val.1 ≠ v := hok
      refine ⟨(⟨c.val.1,Or.inr hd⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∈ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_left hmem,dite_eq_right hs]
      rfl
    · have hinc : p.layout.src c.val.1 = v ∨ p.layout.dst c.val.1 = v :=
        hat.imp Sum.inl.inj Sum.inl.inj
      refine ⟨(⟨c.val.1,hinc⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∉ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_right hmem]
      rfl
    · exact False.elim hok

/-- Exact number of inherited band ties and external-port ties charged at the
old site, expressed in terms of its original local packet. -/
theorem old_tieRows [Fintype P] :
    tieRows (L e p bin perm positive first q) (gathered e p bin perm positive first q (.inl v)) (.inl v) =
      Fintype.card (Incident p.layout v) * Fintype.card (Band D) + Fintype.card {t : P // p.layout.attach t = v} := by
  let G := L e p bin perm positive first q
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  have hw := Fintype.card_congr (tiedWiresEquiv e p bin perm positive first q v)
  rw [Fintype.card_prod] at hw
  exact congrArg₂ (· + ·) hw.symm (Fintype.card_congr ports)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end
