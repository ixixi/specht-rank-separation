module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0237
public import OAI.Computability.BorderVNP.PlaneProof.S0202
public import OAI.Computability.BorderVNP.PlaneProof.S0317
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0320

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryRecordPositions

/-! # Positional public operands for every frozen sparse row constructor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open CellSparse Word Inherited
variable {I : Type*}

private def portAt (f : ℕ → WidthExpr I) (i : ℕ) : PortCode I := ⟨f i,f (i+1),f (i+2)⟩

private def routeAt (f : Fin 8 → WidthExpr I) : RouteCode I :=
  ⟨f 0,f 1,⟨f 2,f 3,f 4⟩,⟨f 5,f 6,f 7⟩⟩

/-- Each stored scalar is connected at its literal packet ordinal. In a
profile the histogram starts at seven and each complete route has eight fields. -/
def Shape.code (s : Shape) (f : ℕ → WidthExpr I) : RecordCode I :=
  match s with
  | .zero => .zero (f 1) (f 2) (portAt f 3)
  | .equal => .equal (f 1) (f 2) (portAt f 3) (portAt f 6)
  | .box => .box (f 1) (f 2) (f 3) (f 4)
  | .profile h n => .profile (f 1) (portAt f 2) (f 5) (List.ofFn fun j : Fin h => f (7+j.val))
      (List.ofFn fun i : Fin n => routeAt (fun j => f (8+h+i.val*8+j.val)))

private theorem routeAt_read (f : Fin 8 → WidthExpr I) (x : I → ℕ) (r : Route)
    (h : ∀ j, (f j).eval x = (Packet.route r)[j.val]?.getD 0) : (routeAt f).read x = r := by
  simp only [routeAt,RouteCode.read,PortCode.read,h]
  cases r with
  | mk t l a b => cases a; cases b; rfl

private theorem block_field {A B : Type*} (xs : List A) (block : A → List B) (n : ℕ)
    (size : ∀ a, (block a).length=n) (i : Fin xs.length) (j : Fin n) :
    (xs.flatMap block)[i.val*n+j.val]? = (block xs[i.val])[j.val]? := by
  induction xs with
  | nil => exact i.elim0
  | cons a xs ih =>
    refine Fin.cases ?_ (fun b => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [size]; exact j.isLt)]
    · simp only [Fin.val_succ,List.flatMap_cons,List.getElem_cons_succ,Nat.succ_mul]
      rw [List.getElem?_append_right (by rw [size]; omega),size]
      convert ih b using 2; omega

/-- The positional wire template reconstructs the complete true row from its
canonical scalar fields, in particular every histogram and both ports of each route. -/
theorem code_read (r : Record) (f : ℕ → WidthExpr I) (x : I → ℕ)
    (fields : ∀ j, (f j).eval x = (Packet.record r)[j]?.getD 0) :
    ((shape r).code f).read x = r := by
  cases r with
  | zero n w p => simp only [shape,Shape.code,portAt,RecordCode.read,PortCode.read,fields]; cases p; rfl
  | equal n w a b => simp only [shape,Shape.code,portAt,RecordCode.read,PortCode.read,fields]; cases a; cases b; rfl
  | box i b n d => simp only [shape,Shape.code,RecordCode.read,fields]; rfl
  | profile n p w hist rs =>
    let r := Record.profile n p w hist rs
    let lead := [3,n,p.base,p.copyStride,p.laneStride,w,hist.length]
    have data : Packet.record r = lead++hist++([rs.length]++rs.flatMap Packet.route) := by
      simp [r,lead,Packet.record,Packet.port,Packet.vector,Packet.fieldList]
    have hHist (i : Fin hist.length) : (f (7+i.val)).eval x = hist[i.val] := by
      rw [fields]
      change ((Packet.record r)[7+i.val]?).getD 0 = _
      rw [data,List.append_assoc,List.getElem?_append_right (by simp [lead]),show 7+i.val-lead.length=i.val by simp [lead],
        List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt,Option.getD_some]
    have histogram : (List.ofFn fun j : Fin hist.length => f (7+j.val)).map (WidthExpr.eval x) = hist := by
      apply List.ext_getElem
      · simp
      · intro j hj h; simp only [List.getElem_map,List.getElem_ofFn]; exact hHist ⟨j,h⟩
    have hRoute (i : Fin rs.length) (j : Fin 8) :
        (f (8+hist.length+i.val*8+j.val)).eval x = (Packet.route rs[i.val])[j.val]?.getD 0 := by
      rw [fields]
      change ((Packet.record r)[8+hist.length+i.val*8+j.val]?).getD 0 = _
      rw [data,List.getElem?_append_right (by simp [lead]; omega)]
      have ix : 8+hist.length+i.val*8+j.val-(lead++hist).length = 1+(i.val*8+j.val) := by simp [lead]; omega
      rw [ix,List.getElem?_append_right (by simp),show 1+(i.val*8+j.val)-[rs.length].length=i.val*8+j.val by simp,
        block_field rs Packet.route 8 (fun _ => rfl) i j]
    have routes : (List.ofFn fun i : Fin rs.length => routeAt (fun j => f (8+hist.length+i.val*8+j.val))).map
        (RouteCode.read x) = rs := by
      apply List.ext_getElem
      · simp
      · intro j hj h; simp only [List.getElem_map,List.getElem_ofFn]; exact routeAt_read _ x rs[j] (hRoute ⟨j,h⟩)
    simp only [shape,Shape.code,RecordCode.read,portAt,PortCode.read,fields,histogram,routes]
    cases p
    rfl

/-- A fixed physical scalar pin of the immutable tagged row, with zero outside
its public extent. -/
def fieldOf (ts : List Kind) (pin : Fin ts.length → I) (n : ℕ) : WidthExpr I :=
  if h : n<ts.length then .field (pin ⟨n,h⟩) else .const 0

/-- A complete schema for a row coming from the chronological native history
tape. It depends only on immutable relocation tags and the actual stored pins. -/
def fromTags (ts : List Kind) (pin : Fin ts.length → I) : RecordCode I :=
  (decodeShape ts).code (fieldOf ts pin)

/-- Any stored array with the real tagged scalar sequence of a mathematical
row yields exactly that row, including when different roles have equal values. -/
theorem fromTags_read (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ) (r : Record)
    (trueRow : List.ofFn (fun i : Fin ts.length => (ts[i.val],x (pin i))) = marked r) :
    (fromTags ts pin).read x = r := by
  have tagged := congrArg (List.map Prod.fst) trueRow
  simp only [List.map_ofFn,Function.comp_def,marked_tags,List.ofFn_getElem] at tagged
  have hwords : (marked r).map Prod.snd = Packet.record r := by
    have h := marked_move 0 0 r
    have move (a : Kind × ℕ) : a.1.move 0 0 a.2 = a.2 := by cases a with | mk t v => cases t <;> simp [Kind.move]
    rw [show (fun a : Kind × ℕ => a.1.move 0 0 a.2) = Prod.snd from funext move] at h
    have zero : (r.shift 0).rebaseBox 0=r := by
      cases r with
      | zero n w p => cases p; simp [Record.shift,Port.shift,Record.rebaseBox]
      | equal n w p q => cases p; cases q; simp [Record.shift,Port.shift,Record.rebaseBox]
      | box => simp [Record.shift,Record.rebaseBox]
      | profile n p w h rs =>
        cases p
        have rt (u : Route) : u.shift 0 = u := by cases u; simp [Route.shift,Port.shift]
        simp [Record.shift,Record.rebaseBox,Port.shift,rt]
    simpa only [zero] using h
  have vals := congrArg (List.map Prod.snd) trueRow
  simp only [List.map_ofFn,Function.comp_def,hwords] at vals
  unfold fromTags
  rw [(congrArg decodeShape tagged).trans (decode_tags (shape r))]
  apply code_read
  intro j
  have hv := congrArg (fun xs : List ℕ => xs[j]?.getD 0) vals
  by_cases h : j<ts.length <;> simpa [fieldOf,h,WidthExpr.eval,List.getElem?_ofFn] using hv

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalRoutingFields

/-! # Final site, edge, and port fields read from the retained history

The current edge pointers and widths are the actual sparse wires of the
returned route table. The owner is obtained by the product-deck ordinal
lookup. Grouped external ports refer to retained original site IDs. The
additional site-width wires can be produced by the retained computation
alongside the site route.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.CellAddressPhysical
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0154 (storedSite_occupied)
open scoped Classical

/-- One original site number per bottom bundle and tile, in row-major order. -/
def groupRow {groups tiles : ℕ} (offset : Fin groups → ℕ) (j : Fin (groups*tiles)) : ℕ :=
  let z : Fin groups × Fin tiles := finProdFinEquiv.symm j
  offset z.1+z.2.val

theorem groupRow_pair {groups tiles : ℕ} (offset : Fin groups → ℕ) (z : Fin groups × Fin tiles) :
    groupRow offset (finProdFinEquiv z) = offset z.1+z.2.val := by simp [groupRow]

/-- The static selector for an original private description. The clipping
case makes the table total on arbitrary schedules. True bundle/tile pairs
are always within the terminal rectangle by retained-row ancestry. -/
def originalPins {groups tiles V : ℕ} (pos : 0<V) (offset : Fin groups → ℕ) (i : Fin (groups*tiles)) : Fin V :=
  if h : groupRow offset i < V then ⟨groupRow offset i,h⟩ else ⟨0,pos⟩

/-- A genuine original description selects the physical row of its surviving
site on every branch, independently of the intermediate motions. -/
theorem originalPin_value {groups tiles V : ℕ} (pos : 0<V) (offset : Fin groups → ℕ)
    (z : Fin groups × Fin tiles) (row : Fin V) (name : offset z.1+z.2.val = row.val) :
    originalPins pos offset (finProdFinEquiv z) = row := by
  have within : groupRow offset (finProdFinEquiv z) < V := (groupRow_pair offset z).trans name ▸ row.isLt
  exact Fin.ext (by rw [originalPins,dite_eq_left within]; exact (groupRow_pair offset z).trans name)

variable {D q d V E n C w b : ℕ} {I : Type} {Move σ : Type*} [Fintype I] [Fintype Move] [Fintype σ]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)

/-- Routed input, retained site widths, decoded cell ordinals, and the two constant references. -/
abbrev Wires (Move : Type*) (q d V E w b : ℕ) :=
  ((RouteRows.Pins Move q (d+1) V E w ⊕ (Fin V × Fin w)) ⊕ (Fin V × Fin b)) ⊕ Bool

/-- One pass through the history output and the cell catalog, retaining every sparse row. -/
noncomputable def boundFrame (cf : C ≤ 2^b) (route : Frame σ (RouteRows.Pins Move q (d+1) V E w))
    (aux : Frame σ (Fin V × Fin w)) : Frame σ (Wires Move q d V E w b) :=
  let raw := parallelFrame route aux
  let pick := Frame.initial (Sum.inl : RouteRows.Pins Move q (d+1) V E w → _ ⊕ (Fin V × Fin w))
  let compute := ((frame enum number cf Move).subst pick).withInput.subst raw
  (constants _).subst compute

private def routed (i : RouteRows.Pins Move q (d+1) V E w) : Wires Move q d V E w b := .inl (.inl (.inl i))

/-- Fixed port pointers and lengths read through the two constant wires. All cable
and site values read the shared history computation. -/
def fields (vf : V ≤ 2^w) (cf : C ≤ 2^b) (portHost : Fin n → ℕ) (portBits : Fin n → ℕ) :
    Fields V E n C w b w (Wires Move q d V E w b) where
  sites := Fin.castLEEmb vf
  cells := Fin.castLEEmb cf
  owner i j := .inl (.inr (i,j))
  ptr
    | .inl (.inl i),j => routed (.inr (.inr (.inr (i,.inr (true,j)))))
    | .inl (.inr i),j => routed (.inr (.inr (.inr (i,.inr (false,j)))))
    | .inr i,j => .inr ((portHost i).testBit (w-1-j.val))
  edgeWidth i j := routed (.inr (.inr (.inr (i,.inl j))))
  auxWidth i j := .inl (.inl (.inr (i,j)))
  portWidth i j := .inr ((portBits i).testBit (w-1-j.val))

/-- The named old cable pointers, widths, holes, and dynamic final cell are obtained
from the returned route table; the auxiliary frame runs on the same assignment. -/
theorem route_represents {P K : Type*} {bits : P → ℕ} (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L)
    {S : Shape} (rows : Rows S N.layout) (dummy : Fin S.edges → N.layout.Site) (portID : P ↪ Fin n)
    (vf : S.sites ≤ 2^w) (cf : C ≤ 2^b) (portHost : Fin n → ℕ) (portBits : Fin n → ℕ)
    (portAddr : ∀ p, portHost (portID p) = (rows.site (N.layout.attach p)).val)
    (portWidth : ∀ p, portBits (portID p) = bits p) (portRoom : ∀ p, portBits p < 2^w)
    (portHole : ∀ i ∉ Set.range portID, portBits i = 0)
    (route : Frame σ (RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w))
    (aux : Frame σ (Fin S.sites × Fin w)) (x : σ → Bool)
    (ready : RouteRows.Ready enum N r rows dummy (route.eval x)) (size : N.layout.Site → ℕ)
    (atSite : ∀ v, value (fun j => aux.eval x (rows.site v,j)) = size v)
    (empty : ∀ i ∉ Set.range rows.site, value (fun j => aux.eval x (i,j)) = 0) :
    Packing.CellAddressPhysical.Represents N.layout (fun v => number (reduceMove d (r.origin v))) size
      rows.site rows.edge portID (fields vf cf portHost portBits)
      ((boundFrame enum number cf route aux).eval x) := by
  let Y := (boundFrame enum number cf route aux).eval x
  have raw (a : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w) :
      Y (routed a) = route.eval x a := by simp [Y,boundFrame,routed,constants_eval]
  have stage (i : Fin S.sites) (j : Fin w) : Y (.inl (.inl (.inr (i,j)))) = aux.eval x (i,j) := by
    simp [Y,boundFrame,constants_eval]
  have con (a : Bool) : Y (.inr a) = a := by simp [Y,boundFrame,constants_eval]
  have owners (i : Fin S.sites) (j : Fin b) :
      Y (.inl (.inr (i,j))) = (frame enum number cf (allowedMoves I L)).eval (route.eval x) (i,j) := by
    have selected : (Frame.initial (Sum.inl : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w →
        _ ⊕ (Fin S.sites × Fin w))).eval ((parallelFrame route aux).eval x) = route.eval x := by
      funext a; simp
    simp [Y,boundFrame,constants_eval,selected]
  change Packing.CellAddressPhysical.Represents N.layout _ size rows.site rows.edge portID _ Y
  have loc (e : N.layout.Edge) (side : Bool) :
      value (fun j => route.eval x (.inr (.inr (.inr (rows.edge e,.inr (side,j)))))) =
        (rows.site (if side then N.layout.src e else N.layout.dst e)).val :=
    (ready.names.addresses _ _).trans (congrArg Fin.val (storedSite_occupied ..))
  have edge (e : N.layout.Edge) :
      value (fun j => route.eval x (.inr (.inr (.inr (rows.edge e,.inl j))))) = N.layout.width e :=
    (ready.names.widths _).trans (Packing.Names.width_slot ..)
  constructor
  · intro v
    simpa only [fields,Function.comp_def,owners,Fin.castLEEmb_apply,Fin.val_castLE] using owner_value enum number cf N r rows dummy (route.eval x) ready v
  · intro e; simpa [fields,Function.comp_def,raw] using loc e true
  · intro e; simpa [fields,Function.comp_def,raw] using loc e false
  · intro p
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [portAddr,Nat.mod_eq_of_lt ((rows.site (N.layout.attach p)).isLt.trans_le vf)]
  · intro e; simpa only [fields,Function.comp_def,raw] using edge e
  · intro v; simpa only [fields,Function.comp_def,stage] using atSite v
  · intro p
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (portRoom (portID p)),portWidth]
  · intro i hi
    have val := (ready.names.widths i).trans (Packing.Names.unused_row N.layout rows.edge dummy i hi).2.2
    simpa only [fields,Function.comp_def,raw] using val
  · intro i hi; simpa only [fields,Function.comp_def,stage] using empty i hi
  · intro i hi
    simp only [fields,Function.comp_def,con,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (portRoom i),portHole i hi]

omit [Fintype I] in
/-- The sparse cell lookup is shared across all current endpoints. -/
theorem boundFrame_size (cf : C ≤ 2^b) (route : Frame σ (RouteRows.Pins Move q (d+1) V E w))
    (aux : Frame σ (Fin V × Fin w)) :
    (boundFrame enum number cf route aux).size ≤ route.size+aux.size+(frame (V:=V) (E:=E) (w:=w) enum number cf Move).size+2 := by
  simp only [boundFrame,Frame.subst_size,Frame.withInput_size,parallelFrame_size,Frame.initial_size,Nat.zero_add]
  exact Nat.add_le_add_left (constants_size _) _

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingCompiled

/-! # Native routing export on the output of the actual compressed history

The public geometry history runs once, followed by the two hardwired sewing
constants and the full routing/placement frame. Only the underlying profile
pins of the history are inputs to the native advice interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort CellAddressCircuit

variable {s m n C d k w J A o u W : ℕ} {σ γ : Type*} [Fintype σ] [Fintype γ]
    (F : Fields s m n C d k w σ)

/-- Select the precise compiled image from all native result words. -/
theorem of_packed_words (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (y : σ → Bool) (origin : ℕ) (mz : Memory W)
    (raw : ∀ i : Fin (m*3+(count m C J A+o)), mz (origin+i.val) =
      word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j)))) :
    Image F old ports y origin (readings mz) ∧
      ∀ i : Fin o, mz (origin+m*3+count m C J A+i.val) = word W (value fun j => rest.eval y (.inl (i,j))) := by
  have convert (v : Fin w → Bool) : (word W (value v)).val = value v :=
    word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i c
    have a := raw ((CableTriples.index i c).castAdd _)
    simp only [full,GeometryOutput.prepend_first,Fin.val_castAdd,CableTriples.index_val] at a
    simpa only [readings,Nat.add_assoc] using ((congrArg Fin.val a).trans (convert _)).trans
      (CableTriples.frame_value F hk le_rfl y i c)
  · intro col
    have a := raw (Fin.natAdd (m*3) ((order col).castAdd o))
    simp only [full,GeometryOutput.prepend_rest,GeometryOutput.prepend_first,Fin.val_castAdd,Fin.val_natAdd] at a
    simpa only [readings,bases,Nat.add_assoc] using ((congrArg Fin.val a).trans (convert _)).trans
      (tail_value F hk old ports y col)
  · intro i
    simpa only [full,GeometryOutput.prepend_rest,Fin.val_natAdd,Nat.add_assoc] using
      raw (Fin.natAdd (m*3) (Fin.natAdd (count m C J A) i))

/-- Run the selected sparse history and every downstream routing word in the same
native gate program. The history's output fields are derived from its profile bits. -/
theorem history_export_runs (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (history : Frame γ σ) (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let program := (full F hk old ports rest).subst history
    let t := compile program pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let y := history.eval input
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval y (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(count m C J A+o)) w ∧
      Image F old ports y l.dest (readings mz) ∧
      (∀ i : Fin o, mz (l.dest+m*3+count m C J A+i.val) = word W (value fun j => rest.eval y (.inl (i,j)))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro program t input y place phys valid
  have good : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = true := by
    rw [GeometryOutput.compiled_valid]
    simpa only [program,Frame.subst_eval,full,GeometryOutput.prepend_valid] using valid
  obtain ⟨es,z,mz,run,ct,_,out⟩ := reconstruct_runs pub mac s0 m0 f st L P l base start src t x fit space place phys good
  have raw (i : Fin (m*3+(count m C J A+o))) : mz (l.dest+i.val) =
      word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j))) := by
    apply (out.words i).trans
    apply congrArg (word W)
    apply congrArg value
    funext j
    exact (bit_eval program pins i j _).trans (Frame.subst_eval ..)
  obtain ⟨image,remaining⟩ := of_packed_words F hk width old ports rest y l.dest mz raw
  exact ⟨es,z,mz,run,ct,image,remaining,fun addr ha hb hc hd he =>
    (out.outside addr (Or.inl ha) (Or.inl hb) (Or.inl hc) (Or.inl hd)).trans (st.image_outside m0 (Or.inl he))⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeArena

/-! # One length-only address allocation for the public and routed cube computation

The secondary header starts at the end of the emitted geometry. The packet and
singleton bits and the directory of owned vertex triples precede all public
tables and ordered pair views. The sparse receiving cell banks follow the
transmission directory and the pair views. Reservation of an unused word
incurs no time cost in the sparse RAM model.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Length-only cube, geometric directory, and physical receiving-bank dimensions. -/
structure Layout where
  /-- Secondary header placed by the geometry allocator. -/
  header : CubeHeaderInstall.Inputs
  /-- One fewer than the fixed cube dimension. -/
  n : ℕ
  /-- Physical base demand width. -/
  b : ℕ
  /-- Number of edge slots in the fixed identity. -/
  h : ℕ
  /-- Fixed library of cube selectors. -/
  K : ℕ
  /-- Fixed relative supply width. -/
  s : ℕ
  /-- Number of allocated packed cell rows. -/
  cells : ℕ
  /-- Number of geometric cable slots, including empty rows. -/
  cables : ℕ
  /-- Capacity for emitted data and shared-range descriptors. -/
  maxRows : ℕ
  /-- Number of actual communicating teams. -/
  teams : ℕ
  /-- Spacing between the physical cell-input banks. -/
  cellStride : ℕ

/-- Product alphabet cardinality. -/
def Layout.alphabet (l : Layout) := l.header.d^(l.n+1)

/-- The high-water word of the native packet bank, including unused trials. -/
def Layout.packetEnd (l : Layout) :=
  CubeHeaderInstall.bankStop l.header l.n (bankWidth l.n l.b l.h l.K l.s)

/-- Raw singleton bits begin after the row checker’s descriptor and its edge-digit workspace. -/
def Layout.singleBank (l : Layout) := l.packetEnd+8+l.h

/-- Address of the directory of local packet vertices. -/
def Layout.vertexBase (l : Layout) :=
  l.singleBank+l.alphabet^2*(l.header.blocks*(l.h*l.b))

/-- The directory reserves every packet candidate at each outer role and
every binary corner. The accepted traversal writes only owned, valid triples. -/
def Layout.vertexCap (l : Layout) :=
  l.header.d^2*Physical.Owned.packetTrials l.n l.header.d l.header.blocks*2^(l.n+1)

/-- Base of the native label chooser's six arrays, after the vertex triples. -/
def Layout.publicBase (l : Layout) := l.vertexBase+3*l.vertexCap

/-- Head pointers in the public sparse cable incidence lists. -/
def Layout.heads (l : Layout) := l.publicBase+l.cells

/-- Two four-word adjacency nodes per cable slot. -/
def Layout.nodes (l : Layout) := l.heads+l.cells

/-- Delivery totals at each actual receiving cell. -/
def Layout.demands (l : Layout) := l.nodes+8*l.cables

/-- Ordered-pair mean accumulators used in the label chooser. -/
def Layout.cableMean (l : Layout) := l.demands+l.cells

/-- One mean for incoming literal width per label. -/
def Layout.dataMean (l : Layout) := l.cableMean+l.alphabet^2

/-- Directed label-pair widths computed from the chosen labels and physical cables. -/
def Layout.widthBase (l : Layout) := l.dataMean+l.alphabet

/-- One ordinal within a directed pair per geometric cable. -/
def Layout.ordinalBase (l : Layout) := l.widthBase+l.alphabet^2

/-- Little-endian digit place values for each axis. -/
def Layout.powerBase (l : Layout) := l.ordinalBase+l.cables

/-- Team-load histogram starts after the powers. -/
def Layout.groupWeights (l : Layout) := l.powerBase+(l.n+1)

/-- Accumulated group weights for each team. -/
def Layout.teamTotals (l : Layout) := l.groupWeights+l.header.d

/-- Greedy owner numbers for each grouping symbol. -/
def Layout.ownerBase (l : Layout) := l.teamTotals+l.teams

/-- Classification and packet family index of every ordered pair of product labels. -/
def Layout.pairDirectory (l : Layout) := l.ownerBase+l.header.d

/-- Two-word rows giving each cell's assigned team and absolute physical bank. -/
def Layout.hostDirectory (l : Layout) := l.pairDirectory+3*l.alphabet^2

/-- Seven-word transmission rows begin after the physical receiving-cell directory. -/
def Layout.records (l : Layout) := l.hostDirectory+2*l.cells

/-- View of the actual routing table at a particular realized row count. -/
def Layout.table (l : Layout) (frame count : ℕ) :=
  TableLayout.reserve frame l.records l.teams l.maxRows count

/-- Pair views start after all four compiled routing-address arrays. -/
def Layout.pairBase (l : Layout) := TableLayout.reserveEnd l.records l.teams l.maxRows

/-- Each oriented group-pair view has room for its entire transmitted selector
prefix and the largest legal declared crossing suffix. -/
def Layout.pairStride (l : Layout) :=
  l.header.volume l.n (selectorWidth l.n l.K l.h)+l.header.cap+1

/-- First opaque receiving-cell bank. -/
def Layout.cellBank (l : Layout) := l.pairBase+l.header.d^2*l.pairStride

/-- First free address available for the static cube tables or subsequent tasks. -/
def Layout.stop (l : Layout) := l.cellBank+l.cells*l.cellStride

/-- The bounds between the actual computation, singleton bits, vertex triples,
public tables, and ordered streams hold for all dimensions and lengths. -/
theorem Layout.separated (l : Layout) :
    l.packetEnd+8+l.h = l.singleBank ∧ l.singleBank ≤ l.vertexBase ∧
    l.vertexBase+3*l.vertexCap = l.publicBase ∧ l.publicBase ≤ l.pairBase ∧
    l.pairBase+l.header.d^2*l.pairStride = l.cellBank ∧ l.cellBank ≤ l.stop := by
  refine ⟨rfl,Nat.le_add_right ..,rfl,?_,rfl,Nat.le_add_right ..⟩
  simp only [pairBase,TableLayout.reserveEnd,records,hostDirectory,pairDirectory,ownerBase,teamTotals,
    groupWeights,powerBase,ordinalBase,widthBase,dataMean,cableMean,demands,nodes,heads,Nat.add_assoc]
  exact Nat.le_add_right ..

/-- The true routing allocation uses exactly the announced pointers and lies
completely below every ordered pair view. -/
theorem Layout.table_allocated (l : Layout) {w frame count : ℕ} (R : 2 < l.teams)
    (low : frame+31 ≤ l.records) (rows : count ≤ l.maxRows) (high : l.stop < 2^w) :
    (l.table frame count).Allocated w ∧
      (l.table frame count).ordinals+(l.table frame count).count ≤ l.pairBase := by
  have near : l.pairBase ≤ l.stop := by unfold stop cellBank; omega
  exact ⟨TableLayout.reserve_allocated R low rows (near.trans_lt high),TableLayout.reserve_extent rows⟩

/-- Upper bound for every bit in a valid ordered pair view, including a
selector-length prefix and a declared crossing count. -/
theorem Layout.view_lt_cellBank (l : Layout) (x y : Fin l.header.d) {j : ℕ}
    (hj : j < l.pairStride) :
    l.pairBase+l.pairStride*(x.val*l.header.d+y.val)+j < l.cellBank := by
  have ix := x.isLt
  have iy := y.isLt
  have row : x.val*l.header.d+y.val < l.header.d^2 := by
    calc
      _ < (x.val+1)*l.header.d := by rw [Nat.add_mul]; omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ ix
  have step := Nat.mul_le_mul_left l.pairStride row
  unfold cellBank
  rw [Nat.mul_comm (l.header.d^2) l.pairStride]
  rw [Nat.mul_succ] at step
  omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedReconstructionClock

/-! # A single public tick budget for geometry and the two delivery scans

The public history interpreter, private-site prefix pass, and seven-word directory
writer traverse their actual sparse capacities. The same bound also pays for the
serialized geometry packet and the broadcast profile reservation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork TeamContraction TeamScales GeometryAdvice GeometryAdviceRate Filter
open Packing

/-- Combined certified time for placing the original descriptions and emitting all
private, literal and optional extra-pin candidates. The table writer visits empty
candidates as well. -/
def deliveryScanTicks (original teams sites : ℕ) :=
  (RoutingISA.PrivatePlacement.setup.slots+(original*15+1)) +
    (Directory.ISA.setup.slots+(Directory.ISA.candidate.slots+19)*(8*(teams*sites))+8)

private theorem scan_bound (J R V : ℕ) (cap : J ≤ R*V) :
    deliveryScanTicks J R V ≤ (RoutingISA.PrivatePlacement.setup.slots+Directory.ISA.setup.slots+
      8*Directory.ISA.candidate.slots+200)*(R*V+1) := by
  unfold deliveryScanTicks
  nlinarith only [Nat.mul_le_mul_right 15 cap,
    Nat.zero_le (RoutingISA.PrivatePlacement.setup.slots*(R*V)),
    Nat.zero_le (Directory.ISA.setup.slots*(R*V)),Nat.zero_le Directory.ISA.candidate.slots,Nat.zero_le (R*V)]


/-- Full native clock and literal fit for any admitted gate count, including the
public fixed reservation used when the circuit emits its own absolute addresses. -/
theorem eventually_numeric_reconstruction_clock (D E : ℕ) {α τ : ℝ} {K : ℕ} (hα : 0 < α)
    (hsmall : α < 1/1000) (hτ : 0 ≤ τ) (hk : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ {g k reserve o b : ℕ} (r W V J : ℕ),
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → 1 ≤ W → k ≤ 4*g →
      ((g+reserve+o*b : ℕ):ℝ) ≤
        A*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D → (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → J ≤ teams α τ K n * V →
      let bits := packetWords k reserve o b*W
      let scans := deliveryScanTicks J (teams α τ K n) V
      ((ticks k reserve o b W + bits + reserve + scans : ℕ):ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
        entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
        bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
        literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  obtain ⟨ω,hω,pay⟩ := eventually_fits_exponent D E (by norm_num : (0:ℝ) ≤ 92/100)
    (by norm_num : (92/100:ℝ) < 925/1000) (by linarith : (925/1000:ℝ)<1-α/3)
  let c : ℕ := RoutingISA.PrivatePlacement.setup.slots+Directory.ISA.setup.slots+8*Directory.ISA.candidate.slots+200
  let γ : ℝ := 2*α+9/10
  have hg : γ < 93/100 := by dsimp [γ]; linarith
  refine ⟨ω,hω,fun A B hA hB p args regs => ?_⟩
  filter_upwards [pay A B hA hB p args regs, eventually_rpow_gap hg (8*c:ℝ),
    eventually_rpow_gap (by norm_num : (925/1000:ℝ) < 93/100) 8,
    eventually_ge_atTop 1] with n geometry gap small hn
  intro g k reserve o b r W V J hr range hb hw gates size words hV hJ bits scans
  have stage := geometry r g k reserve o b W hr range hb gates size words
  have reserveFit : reserve ≤ bits := by
    have hh : reserve ≤ packetWords k reserve o b := by unfold packetWords; omega
    exact hh.trans (Nat.le_mul_of_pos_right _ hw)
  let R := teams α τ K n
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hR := teams_le hk hn hτ growth
  have prod : (R*V:ℕ) ≤ (r:ℝ)*(n:ℝ)^γ := calc
    ((R*V:ℕ):ℝ) ≤ (n:ℝ)^(2*α)*(r*(n:ℝ)^(9/10:ℝ)) := by push_cast; gcongr
    _ = _ := by rw [Real.rpow_add hn0 (2*α) (9/10)]; ring
  have pos : 1 ≤ (r:ℝ)*(n:ℝ)^γ := one_le_mul_of_one_le_of_one_le hr1
    (Real.one_le_rpow hn1 (by dsimp [γ]; positivity))
  have sr : (scans:ℝ) ≤ 2*r*(c:ℝ)*(n:ℝ)^γ := calc
    _ ≤ (c:ℝ)*((R*V:ℕ)+1) := by exact_mod_cast scan_bound J R V hJ
    _ ≤ (c:ℝ)*(2*(r*(n:ℝ)^γ)) := mul_le_mul_of_nonneg_left (by linarith only [prod,pos]) (Nat.cast_nonneg c)
    _ = _ := by ring
  have times : (ticks k reserve o b W+bits+reserve : ℕ) ≤ 2*(r*width n (925/1000)) := by
    have h := stage.1
    change ticks k reserve o b W + bits ≤ r*width n (925/1000) at h
    omega
  have raw : ((ticks k reserve o b W+bits+reserve : ℕ):ℝ) ≤ 2*r*(n:ℝ)^(925/1000:ℝ) := calc
    _ ≤ (2:ℝ)*(r*width n (925/1000)) := by exact_mod_cast times
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
  refine ⟨?_,stage.2⟩
  rw [Nat.cast_add]
  have a := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) r)
  have b' := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) r)
  nlinarith only [a,b',sr,raw,mul_pos (zero_lt_one.trans_le hr1) (Real.rpow_pos_of_pos hn0 (93/100))]

/-- At the scales of Proposition 7.2, one team pays strictly fewer than
`r * n ^ 0.93` ticks for the concrete geometry and delivery programs together.
The count includes the bits of the full geometry packet and the profile reservation.
The payload of a private box enters the data delivery width, while its public prefix
pass makes only one directory visit per original site. -/
theorem eventually_reconstruction_clock (D E : ℕ) {α τ : ℝ} {K : ℕ} (hα : 0 < α)
    (hsmall : α < 1/1000) (hτ : 0 ≤ τ) (hk : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S], ∀ {active reserve o b : ℕ} (r W V J : ℕ)
      (history : Frame (X ⊕ Y) (S ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
      (emit : Frame ((X ⊕ Fin reserve) ⊕ S) (Fin o × Fin b)) (x : X → Bool),
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → 1 ≤ W →
      ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b : ℕ):ℝ) ≤
        A*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D → (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → J ≤ teams α τ K n * V →
      let t := geometryTable history order fit emit x
      let bits := packetWords t.size reserve o b*W
      let scans := deliveryScanTicks J (teams α τ K n) V
      ((ticks t.size reserve o b W + bits + reserve + scans : ℕ):ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
        entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
        bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
        literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  obtain ⟨ω,positive,charge⟩ := eventually_numeric_reconstruction_clock D E hα hsmall hτ hk growth
  refine ⟨ω,positive,fun A B hA hB p args regs => ?_⟩
  filter_upwards [charge A B hA hB p args regs] with n clock
  intro X Y S _ _ _ active reserve o b r W V J hist order fit emit x hr range hb hw size words hV hJ
  exact clock r W V J hr range hb hw (exportRows_size hist order fit emit x) size words hV hJ

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryPrefixBudget

/-! # Clock for the selected stretch reader's physical history prefix

The packet decoder, repeated broadcast reads, local pin guess, and guarded history
circuit share one team clock. The header length is bounded by the actual unordered
link allocation. The width of each guessed pin field is the complete literal size of
the wired program. The stretch exponent is fixed before the chart and the public frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP BurstRAM VerifierNetwork Filter
open TeamContraction TeamContraction.ProcessorSlots TeamScales RoutingISA RoutingISA.Pins
open GeometryAdvice PackedHistoryCircuit

private theorem rounded_exterior_clock {ξ : ℝ} (hx : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2000 * exterior ξ r n ≤ TeamScales.ticks ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1-ξ < 1-ξ/2 by linarith) 2000] with n gap
  intro r
  apply Nat.le_floor
  have floor := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)) (1-ξ))
  change ((width n (1-ξ)):ℝ) ≤ _ at floor
  simp only [exterior,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = (r:ℝ) * (2000 * (width n (1-ξ):ℝ)) := by ring
    _ ≤ (r:ℝ) * (2000 * (n:ℝ)^(1-ξ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)

private theorem width_positive {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : 1 ≤ logWidth r n := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have two : 2 ≤ 2*(n:ℝ)*r := by nlinarith
  have log : (1:ℝ) ≤ Real.logb 2 (2*(n:ℝ)*r) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr two
  exact_mod_cast (show (1:ℝ) ≤ logWidth r n from log.trans (Nat.le_ceil _))

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K dim labels} {aux : ι → K} {q : ℕ}
variable {pc reg routines m g : ℕ} {Q Γ : Type} [Fintype Q]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5500000 in
/-- On the polylogarithmic word schedule, every sufficiently large stretch input fits
the genuine processor geometry and every charged terminal profile uses strictly less
than a quarter of the rounded team clock. All private chart and frame choices are made
after the common input-length threshold. -/
theorem eventually_chosen_profile_clock (D E : ℕ) {α ξ : ℝ} (hα : (95/100:ℝ)<1-α/3)
    (hx : 0<ξ) (order : ξ<α/3) :
    ∃ ω : ℝ, 0<ω ∧ ∀ (sched : StretchSchedule), sched.ρ ≤ ω →
      ∀ (f : ℕ → ℕ), PolynomiallyBounded f → ∀ (A C : ℕ) (H : ℝ), 0 ≤ H →
      ∀ (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, let r := stretch sched.ρ n
      let T := f (adviceScale sched.σ sched.ρ n)
      let teams := sched.teamsPred n
      let W := sched.word n
      let link := TeamScales.link ξ (teams+1) n
      let free := siteFree P lib α r W n
      let e := Wires.sortExponent (block ξ n)
      W = logWidth r n ^ (E+1) →
      ∃ geom : SiteGeometry P lib α ξ r n teams W e,
      ∀ {k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
        {R : CommonField G aux q k s ord} (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
        (reader : ChosenReader chart (teams+1) r (sched.multBits n) (sched.tally n) W (T+6)),
        reader.charge ≤ A*(T+1)^C →
        ∀ (L : Routing.WireLayout (teams+1) r link), 0 < L.header →
        ∀ {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V], ∀ {active reserve o b : ℕ} (history : Frame (X ⊕ Y) (V ⊕ Unit))
          (profile : Y ≃ Fin active) (fit : active ≤ reserve)
          (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool),
        1 ≤ b → b ≤ W →
        ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b : ℕ):ℝ) ≤
          H*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
        let arena := reader.startupArena (n := n) P lib free link L.header
        let table := geometryTable history profile fit emit x
        reader.packetBitCount ≤ r ∧ Allocation.stop arena.next reserve table.size o b W < 2^W ∧
        ∀ (S : SiteData teams r reg 32 W free) (valuation entry totals : Fin (teams+1) → ℕ)
          (ext : Fin (teams+1) → Fin 81 → Word W) (u : Fin (teams+1)),
        let places := fun v => ReaderPlacement.inArena arena (valuation v) (entry v) (totals v) (ext v)
        let B := reader.siteOperands P lib S places geom.fits L.header u
        let packet := reader.packetAt (places u)
        4*(jointBudget packet.bits.length W+B.broadcast.readTicks+2+
          (pinSetup.slots+17*B.layout.count+1+GeometryAdviceRate.ticks table.size reserve o b W)) <
          TeamScales.ticks ξ r n := by
  obtain ⟨wg,hg,geometry⟩ := eventually_profile_geometry D (E+1) hα
  have xa : ξ ≤ α := by linarith
  obtain ⟨ws,hs,sites⟩ := eventually_siteGeometry E (show α<3 by linarith)
    hx (show ξ<3/2 by linarith) xa
  refine ⟨min wg ws,lt_min hg hs,?_⟩
  intro sched rho f poly A C H hH P lib
  filter_upwards [sites P lib,geometry H 1 hH (by norm_num) (TeamSite.Processor.machine P lib) 32 reg,
    sched.eventually_nativePackets (G := G) (aux := aux) (q := q) f poly A C 1,
    sched.eventually_chosenArena (G := G) (aux := aux) (q := q) f poly A C hx xa P lib,
    eventually_literals_le order 17,rounded_exterior_clock hx,eventually_ge_atTop 1] with
    n site pay packets space literals clock hn
  intro r T teams W link free e word
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have floor := Nat.floor_le (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) ((n:ℝ)^sched.ρ))
  change (r:ℝ) ≤ 2^((n:ℝ)^sched.ρ) at floor
  have small (a : ℝ) (ha : sched.ρ ≤ a) : (r:ℝ) ≤ 2^((n:ℝ)^a) :=
    floor.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le nn ha))
  have hr : 1 ≤ r := Nat.le_floor (by
    norm_cast
    exact Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _))
  have geom : SiteGeometry P lib α ξ r n teams W e := word ▸ site r hr (small ws (rho.trans (min_le_right _ _))) teams
  refine ⟨geom,?_⟩
  intro k s ord R chart _ _ reader charge L hdr X Y V _ _ _ active reserve o b history profile fit emit x hb _ size arena table
  have wide : logWidth r n ≤ W := by rw [word,pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos (width_positive hn hr) _)
  have hw : 1 ≤ W := (width_positive hn hr).trans wide
  have space' := space chart reader charge L e hdr geom wide
  have arenaRoom : arena.next+r*n < 2^W := space'.2.2
  have ceiling : arena.next < 2^W := (Nat.le_add_right _ _).trans_lt arenaRoom
  have pub := pay r W arena.next history profile fit emit x hr (small wg (rho.trans (min_le_left _ _))) hb hw
    size (by rw [word,Nat.cast_pow,one_mul])
  have stop : Allocation.stop arena.next reserve table.size o b W ≤ arena.next+r*n := pub.2.1
  refine ⟨space'.1,stop.trans_lt arenaRoom,?_⟩
  intro S valuation entry totals ext u places B packet
  have runs := reader.arena_fits P lib S geom.fits valuation entry totals ext L u hdr space'.1 ceiling
  have reads := B.broadcast.readTicks_le_exterior runs.2.1 ξ n rfl
  change B.broadcast.readTicks ≤ 90*(exterior ξ r n+(teams+1)+1) at reads
  let loc := places u
  have jp := packets chart reader charge loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*(packet.bits.length+jointBudget packet.bits.length W+_+1+_) < r at jp
  have pin : B.layout.count = r * literal α n := by
    change (reader.siteOperands P lib S places geom.fits L.header u).layout.count = _
    rw [reader.siteOperands_arena P lib S geom.fits valuation entry totals ext L u]
    change r * arena.literal = _
    rw [show arena.literal = literal α n from geom.literalSize]
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by have := L.three; omega⟩,⟨1,by have := L.three; omega⟩),Nat.zero_lt_one⟩
  have blockFit : L.header ≤ r*link := by have := L.fits edge; omega
  have peers : 0 < link := Nat.pos_of_mul_pos_left (hdr.trans_le blockFit)
  have count : teams+1 ≤ width n (1-ξ) := (Nat.div_pos_iff.mp peers).2
  have xr : r ≤ exterior ξ r n := Nat.le_mul_of_pos_right _ (by omega)
  have xt : teams+1 ≤ exterior ξ r n := count.trans (Nat.le_mul_of_pos_left _ hr)
  have once : 17*B.layout.count ≤ exterior ξ r n := by rw [pin,← Nat.mul_assoc]; exact literals r
  have hg' : width n (95/100:ℝ) ≤ width n (1-ξ) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le nn (by linarith))
  have gc : GeometryAdviceRate.ticks table.size reserve o b W ≤ exterior ξ r n :=
    (Nat.le_add_right _ _).trans (pub.1.trans (Nat.mul_le_mul_left r hg'))
  have fixed : pinSetup.slots ≤ 100 := by decide
  have target := clock r
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskAllocation

/-! # Allocated scratch, burst and source intervals of the owned task scan

Scratch and burst addresses use fixed strides indexed by the original global
cell. Only the live spans are written. The proofs also apply to a packet whose
reserved descriptor rows are updated by the supplemental sidecar prepass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellDispatch

variable (l : Layout) (mem : ℕ → ℕ)

/-- The order of the compact local table is strictly increasing in the global cell ID. -/
theorem global_strict {i j : ℕ} (ij : i < j) (hj : j < l.before mem l.cells) :
    globalCell l mem i < globalCell l mem j := by
  obtain ⟨_,oi,bi⟩ := global_spec l mem (ij.trans hj)
  obtain ⟨_,oj,bj⟩ := global_spec l mem hj
  by_contra! h
  rcases h.eq_or_lt with eqn|lt
  · rw [eqn] at bj; omega
  · have := l.before_strict mem lt oj; omega

/-- An actual read-only source lies before the scratch arena and outside the call table. -/
structure Layout.SourceRange (base len : ℕ) : Prop where
  /-- End of the supplied input. -/
  end_le : base+len ≤ l.scratch
  /-- This source cannot coincide with a call's published pointer or count. -/
  calls : base+len ≤ l.calls ∨ l.calls+3*l.cells ≤ base

/-- Scalar allocation bounds sufficient for all tasks in their actual ownership order. -/
structure Layout.Arenas (w : ℕ) (tasks : ℕ → TypedBatch.Task) : Prop where
  /-- The global owner table fits below the first scratch word. -/
  calls : l.calls+3*l.cells ≤ l.scratch
  /-- The compact task headers fit below the first scratch word. -/
  table : l.tasks+7*l.cells ≤ l.scratch
  /-- All allocated scratch windows end before the retained bursts. -/
  scratch : l.scratch+l.scratchStride*l.cells ≤ l.bursts
  /-- The seven scalar words retain the allocated starts, including after a supplemental update. -/
  starts : ∀ j < l.before mem l.cells,
    (tasks j).callRow=l.call (globalCell l mem j) ∧
    (tasks j).cell.scratchBase=l.scratch+l.scratchStride*globalCell l mem j ∧
    (tasks j).cell.burstBase=l.bursts+l.burstStride*globalCell l mem j
  /-- Every descriptor range used by a real task. -/
  descriptors : ∀ j < l.before mem l.cells, l.SourceRange (tasks j).cell.descriptorBase (3*(tasks j).cell.chunks.length)
  /-- Every actual external input span, including its compact report/use suffix. -/
  external : ∀ j < l.before mem l.cells, l.SourceRange (tasks j).cell.externalBase (tasks j).cell.external.length
  /-- Actual public and private chunk source ranges. -/
  chunks : ∀ j < l.before mem l.cells, ∀ chunk ∈ (tasks j).cell.chunks,
    chunk.endSource ≤ l.scratch ∧ (chunk.endSource ≤ l.calls ∨ l.calls+3*l.cells ≤ chunk.base)
  /-- A sparse task writes only its actual bit length and actual packed word length. -/
  widths : ∀ j < l.before mem l.cells,
    (tasks j).cell.payload.length ≤ l.scratchStride ∧ ((tasks j).cell.burst w).length ≤ l.burstStride

variable {w : ℕ} {tasks : ℕ → TypedBatch.Task} (room : l.Room mem w) (ar : l.Arenas mem w tasks)

include ar in
/-- A source address below scratch and outside the call table survives every task. -/
theorem below {i a : ℕ} (hi : i < l.before mem l.cells) (ha : a < l.scratch)
    (call : a < l.calls ∨ l.calls+3*l.cells ≤ a) : (tasks i).Outside w a := by
  obtain ⟨cr,sr,br⟩ := ar.starts i hi
  have hc := (global_spec l mem hi).1
  have := ar.scratch
  simp only [TypedBatch.Task.Outside,cr,sr,br,Layout.call]
  rcases call with h|h <;> exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩

include ar room

/-- All reads of a later task survive every earlier packet, and all earlier published
output words survive every later task. No copies of unused stride cells are required. -/
theorem allocated : TypedBatch.Allocated w l.tasks (l.before mem l.cells) tasks := by
  have total := l.before_le mem l.cells
  constructor
  · intro i j hij hj a ha
    have hi := hij.trans hj
    rcases ha with h|h|h|⟨u,hu,h⟩
    · apply below l mem ar hi (by have := ar.table; omega)
      rcases room.ownerTasks with z|z
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · have src := ar.descriptors j hj
      apply below l mem ar hi (by have := src.end_le; omega)
      rcases src.calls with z|z <;> omega
    · have src := ar.external j hj
      apply below l mem ar hi (by have := src.end_le; omega)
      rcases src.calls with z|z <;> omega
    · obtain ⟨end',apart⟩ := ar.chunks j hj u hu
      apply below l mem ar hi (by omega)
      rcases apart with z|z <;> omega
  · intro i hi k hk
    obtain ⟨cr,_,br⟩ := ar.starts i hi
    have hc := (global_spec l mem hi).1
    have := ar.calls; have := ar.scratch
    rw [cr,br,Layout.call]
    omega
  · intro i j hij hj a ha
    obtain ⟨ci,si,bi⟩ := ar.starts i (hij.trans hj)
    obtain ⟨cj,sj,bj⟩ := ar.starts j hj
    have ord := global_strict l mem hij hj
    have ciFit := (global_spec l mem (hij.trans hj)).1
    have cjFit := (global_spec l mem hj).1
    have wi := (ar.widths i (hij.trans hj)).2
    have wj := (ar.widths j hj).1
    have sjFit := Nat.mul_le_mul_left l.scratchStride (show globalCell l mem j+1 ≤ l.cells from cjFit)
    have ordered := Nat.mul_le_mul_left l.burstStride (show globalCell l mem i+1 ≤ globalCell l mem j from ord)
    simp only [Nat.mul_succ] at sjFit ordered
    have := ar.scratch; have := ar.calls
    simp only [bi,ci,Layout.call] at ha
    simp only [TypedBatch.Task.Outside,sj,bj,cj,Layout.call]
    rcases ha with h|h|h
    · exact ⟨Or.inr (by omega),Or.inl (by omega),by omega,by omega⟩
    · exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩
    · exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩

/-- Each native initializer obeys its local memory room conditions. -/
theorem task_room {i : ℕ} (hi : i < l.before mem l.cells) : (tasks i).cell.Room w := by
  have hc := (global_spec l mem hi).1
  obtain ⟨_,sr,br⟩ := ar.starts i hi
  obtain ⟨hp,hb⟩ := ar.widths i hi
  have ext := (ar.external i hi).end_le
  have desc := (ar.descriptors i hi).end_le
  have sFit := Nat.mul_le_mul_left l.scratchStride (show globalCell l mem i+1 ≤ l.cells from hc)
  have bFit := Nat.mul_le_mul_left l.burstStride (show globalCell l mem i+1 ≤ l.cells from hc)
  simp only [Nat.mul_succ] at sFit bFit
  have := ar.scratch; have := room.scratch; have := room.bursts
  refine ⟨?_,fun u hu => (ar.chunks i hi u hu).1.trans (by rw [sr]; omega),desc.trans (by rw [sr]; omega),
    Or.inl (ext.trans (by rw [sr]; omega)),Or.inl (by rw [sr,br]; omega),by omega,by rw [sr]; omega,
    by rw [br]; omega,by omega⟩
  by_contra! hn; have hw := Nat.eq_zero_of_le_zero hn; subst w
  have := room.frame
  norm_num at this

/-- Private packet preparation preserves all dispatch fields and every global owner word. -/
theorem control {pub : Arg → Word w} {after : Memory w} (hp : (pub 0).val=l.frame)
    (f : CellDispatch.Frame.ofMemory pub after=⟨l.team,l.calls,l.cells⟩) :
    TypedBatch.ControlLayout pub after tasks (l.before mem l.cells) := by
  constructor
  · intro j hj k hk
    have small : k < 112 := by simp at hk; omega
    have := room.outputs.1
    apply below l mem ar hj (by rw [hp]; have := ar.calls; omega) (Or.inl (by rw [hp]; omega))
  · intro j hj i hi
    rw [f] at hi ⊢
    obtain ⟨cj,sj,bj⟩ := ar.starts j hj
    have hc := (global_spec l mem hj).1
    have := ar.calls; have := ar.scratch
    change i < l.cells at hi
    simp only [CellDispatch.Frame.address,TypedBatch.Task.Outside,sj,bj,cj,Layout.call]
    refine ⟨Or.inl (by omega),Or.inl (by omega),?_,?_⟩ <;> omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end
