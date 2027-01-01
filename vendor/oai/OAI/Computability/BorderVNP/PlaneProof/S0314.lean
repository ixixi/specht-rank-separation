module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0304
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0022
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0244
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0300
public import OAI.Computability.BorderVNP.PlaneProof.S0255

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTieFrame

/-! # Sparse final incidence bindings from the physical cell and site directories

The site prefix lookup reads the output of the same cell allocation scan that
provides the wire and port starts. Each live endpoint has one fixed record
slot, independently of the number of lanes in its word. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (zero_value)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord eqWord_eval eqWord_size)

/-- Endpoint candidates, with the exterior ports following both sides of each cable. -/
abbrev Row (m np : ℕ) := Subdivision.Gates.Old m np

/-- Shared virtual starts, physical starts, and looked-up private work widths. -/
abbrev Front (σ : Type*) (s m np C w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s m np s × Fin w) ⊕
    ((CellAddressViews.View s m np C × Fin w) ⊕ (End m np × Fin w)))

/-- The shared geometry and the physical site prefix selected by each endpoint. -/
abbrev Pins (σ : Type*) (s m np C w : ℕ) := Front σ s m np C w ⊕ (End m np × Fin w)

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s m np C d k w σ) (work : Fin s → Fin w → σ)

/-- The two allocation scans and the endpoint lookup of the private work width. -/
noncomputable def front : Frame σ (Front σ s m np C w) :=
  (parallelFrame (Views.frame F) (parallelFrame (CellAddressViews.frame F) (Layer.prefixFrame F work))).withInput

/-- Read each endpoint's site prefix from the physical allocation scan. -/
noncomputable def sitePrefixes : Frame (Front σ s m np C w) (End m np × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (End m np)) F.sites
    (fun v j => .input (.inr (.inr (.inl (.inr (.inl v),j))))) (fun u j => .input (.inl (F.ptr u j)))

/-- Raw and computed pins consumed by the row selector. -/
noncomputable def pins : Frame σ (Pins σ s m np C w) := (sitePrefixes F).withInput.subst (front F work)

variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

private def ptr (u : End m np) (j : Fin d) : Expr (Pins σ s m np C w) := .input (.inl (.inl (F.ptr u j)))

private def different (i : Fin m) : Expr (Pins σ s m np C w) :=
  .not (eqWord (ptr F (Layer.edgeEnd i true)) (ptr F (Layer.edgeEnd i false)))

private def active : Row m np → Expr (Pins σ s m np C w)
  | .inl (i,true) => .input (.inl (.inl (occupied i)))
  | .inl (i,false) => .and (.input (.inl (.inl (occupied i)))) (different F i)
  | .inr p => .const (portUsed p)

/-- Source wires of the nine scalar field expressions. The cell prefix belongs
to the staged site side only. The canonical endpoint already has a cell address. -/
private def operand (r : Row m np) (j : Fin w) : Layer.Arg → Expr (Pins σ s m np C w)
  | .work => .input (.inr (Subdivision.Gates.oldEnd r,j))
  | .oldBase => .input (.inl (.inr (.inr (.inr (Subdivision.Gates.oldEnd r,j)))))
  | .clip => .input (.inl (.inr (.inl (.inl (Subdivision.Gates.oldEnd r),j))))
  | .extent => .const false
  | .newBase => .input (.inl (.inr (.inr (.inl (.inl (Subdivision.Gates.oldEnd r),j)))))
  | .width => .input (.inl (.inl (r.elim (fun t => F.edgeWidth t.1 j) (fun p => F.portWidth p j))))

private def select : Row m np × Layer.Column d w → Expr (Pins σ s m np C w)
  | (r,.inl ()) => active F occupied portUsed r
  | (r,.inr (.inl j)) => ptr F (Subdivision.Gates.oldEnd r) j
  | (r,.inr (.inr (a,j))) => operand F r j a

/-- Fixed final binding rows on the raw geometry, including actual live zero-width words. -/
noncomputable def inputs : Frame σ (Row m np × Layer.Column d w) :=
  (pins F work).step (select F occupied portUsed)

/-- Number of gates charged to the row selectors after computing both scans and lookups. -/
theorem inputs_size : (inputs F work occupied portUsed).size ≤
    (Views.frame F).size+((CellAddressViews.frame F).size+(Layer.prefixFrame F work).size)+
      (sitePrefixes F).size + (2*m+np)*(1+d+6*w)*(30*d+8) := by
  have hd (i : Fin m) : (different F i).size ≤ 30*d+4 := by
    have h := eqWord_size (ptr F (Layer.edgeEnd i true)) (ptr F (Layer.edgeEnd i false))
      (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [different,StatementCircuit.Expr.size]; omega
  have hs (a : Row m np × Layer.Column d w) : (select F occupied portUsed a).size ≤ 30*d+8 := by
    rcases a with ⟨⟨i,side⟩ | p,c⟩
    all_goals rcases c with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals first | cases side <;> cases a | cases side | cases a | skip
    all_goals simp only [select,active,operand,ptr,StatementCircuit.Expr.size]
    all_goals first | omega | have h := hd i; omega
  have h := Frame.step_size_le (pins F work) (select F occupied portUsed) (30*d+8) hs
  have ha : Fintype.card Layer.Arg = 6 := by decide
  simp only [inputs,pins,Frame.subst_size,Frame.withInput_size,front,parallelFrame_size,Row,
    Subdivision.Gates.Old,Layer.Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_unit,ha] at *
  simpa only [Nat.mul_comm m 2,Nat.add_assoc] using h

/-- The native enable test uses the true live flag and suppresses only a second endpoint of a loop. -/
theorem input_flag (x : σ → Bool) (r : Row m np) :
    (inputs F work occupied portUsed).eval x (r,.inl ()) = true ↔
    r.elim (fun p => x (occupied p.1) = true ∧ (p.2 = true ∨
      value (x ∘ F.ptr (Layer.edgeEnd p.1 true)) ≠ value (x ∘ F.ptr (Layer.edgeEnd p.1 false))))
      (fun p => portUsed p = true) := by
  have diff (i : Fin m) : (different F i).eval ((pins F work).eval x) = true ↔
      value (x ∘ F.ptr (Layer.edgeEnd i true)) ≠ value (x ∘ F.ptr (Layer.edgeEnd i false)) := by
    simp only [different,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
    apply not_congr
    rw [eqWord_eval]; simp [wordValue,ptr,pins,front,StatementCircuit.Expr.eval,Function.comp_def]
  rcases r with ⟨i,side⟩ | p
  · have read : (pins F work).eval x (.inl (.inl (occupied i))) = x (occupied i) := by simp [pins,front]
    cases side <;> simp [inputs,select,active,StatementCircuit.Expr.eval,diff,read]
  · simp [inputs,select,active,StatementCircuit.Expr.eval]

/-- The owner field is the actual site pointer, retained for stable site-major ordering. -/
theorem input_owner (x : σ → Bool) (r : Row m np) :
    value (fun j => (inputs F work occupied portUsed).eval x (r,.inr (.inl j))) =
      value (x ∘ F.ptr (Subdivision.Gates.oldEnd r)) := by
  simp [inputs,select,ptr,pins,front,StatementCircuit.Expr.eval,Function.comp_def]

/-- Scalar operands before the final address additions. -/
noncomputable def args (x : σ → Bool) (r : Row m np) (a : Layer.Arg) : ℕ :=
  value (fun j => (inputs F work occupied portUsed).eval x (r,.inr (.inr (a,j))))

/-- The computed site prefix at a real endpoint reads the same physical scan as its canonical word. -/
theorem stage_read (x : σ → Bool) (r : Row m np) (v : Fin s)
    (hv : value (x ∘ F.ptr (Subdivision.Gates.oldEnd r)) = (F.sites v).val) :
    args F work occupied portUsed x r .work =
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl v),j)) := by
  let u := Subdivision.Gates.oldEnd r
  have h := PackedLookup.lookup_value (layout (Fin s) (End m np)) F.sites
    (fun (v : Fin s) (j : Fin w) => StatementCircuit.Expr.input (.inr (.inr (.inl (.inr (.inl v),j)))))
    (fun u j => .input (.inl (F.ptr u j))) ((front F work).eval x) (Subdivision.Gates.oldEnd r) v
  have hp : wordValue ((front F work).eval x) (fun j => .input (.inl (F.ptr u j))) = (F.sites v).val := by
    simpa [front,wordValue,StatementCircuit.Expr.eval,Function.comp_def,u] using hv
  simpa only [args,inputs,Frame.step_eval,select,operand,StatementCircuit.Expr.eval,pins,Frame.subst_eval,
    Frame.withInput_eval_inr,sitePrefixes,wordValue,front,parallelFrame_eval_inr,parallelFrame_eval_inl] using h hp

/-- Reading the five remaining inputs uses the work lookup and the two shared
scans. No per-lane circuit appears in this row. -/
theorem other_reads (x : σ → Bool) (r : Row m np) :
    let a := args F work occupied portUsed x r
    let u := Subdivision.Gates.oldEnd r
    a .oldBase = value (fun j => (Layer.prefixFrame F work).eval x (u,j)) ∧
    a .clip = value (fun j => (Views.frame F).eval x (.inl u,j)) ∧
    a .extent = 0 ∧
    a .newBase = value (fun j => (CellAddressViews.frame F).eval x (.inl u,j)) ∧
    a .width = value (fun j => x (r.elim (fun t => F.edgeWidth t.1 j) (fun p => F.portWidth p j))) := by
  simp only [args,inputs,select,operand,pins,front,Frame.step_eval,Frame.subst_eval,
    StatementCircuit.Expr.eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr,parallelFrame_eval_inl,
    parallelFrame_eval_inr,zero_value,true_and]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomReportFields

/-! # Numeric and static bounds on the original-weight report supplement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

set_option maxRecDepth 12000

/-- Supplemental rows are exactly wiring tests, with no new table traversal. -/
def Wiring : Record → Prop
  | .zero .. | .equal .. => True
  | _ => False

private theorem links_wiring (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    ∀ r ∈ links base stride copies cursor ps, Wiring r := by
  induction ps generalizing cursor with
  | nil => simp [links]
  | cons a ps ih =>
    rcases a with ⟨p,rel⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · trivial
    · exact ih _ r hr

/-- Only equality and zero rows appear in the final appended list. -/
theorem supplements_wiring (start : ℕ) (bs : List Bundle) : ∀ r ∈ supplements start bs, Wiring r := by
  induction bs generalizing start with
  | nil => simp [supplements]
  | cons x bs ih =>
    intro r hr
    rcases List.mem_append.mp hr with hx | ht
    · rcases List.mem_append.mp hx with hl | hz
      · exact links_wiring _ _ _ _ _ r hl
      · rw [List.mem_singleton] at hz
        subst r
        trivial
    · exact ih _ r ht

/-- Each extra test contributes a fixed public record cost, regardless of its
copy count, local stride or original gadget position. -/
theorem wiring_nodes (rs : List Record) (h : ∀ r ∈ rs, Wiring r) :
    Directory.recordNodes rs = 1025*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hm : r.guardMassBound = 1024 := by
      have hw := h r List.mem_cons_self
      cases r <;> first | rfl | cases hw
    have t := ih (fun x hx => h x (.tail _ hx))
    simp only [Directory.recordNodes,List.length_cons,List.map_cons,List.sum_cons,hm] at t ⊢
    omega

/-- The largest supplemental record has nine scalar fields. -/
theorem wiring_words {r : Record} (h : Wiring r) : (Packet.record r).length ≤ 9 := by
  cases r with
  | zero => exact (by decide : 6 ≤ 9)
  | equal => exact le_refl 9
  | _ => cases h

theorem wiring_profile {r : Record} (h : Wiring r) : r.ProfileWidthOK := by
  cases r <;> trivial

private theorem links_fields (base stride copies cursor V : ℕ) (ps : List (Port × ℕ)) (h₁ : 1 ≤ V)
    (hstride : stride ≤ V) (hcopies : copies ≤ V) (hcursor : cursor+ps.length*copies ≤ V)
    (hrel : ∀ p ∈ ps, base+p.2 ≤ V) : ∀ r ∈ links base stride copies cursor ps, Packet.RecordFields r V := by
  induction ps generalizing cursor with
  | nil => simp [links]
  | cons p ps ih =>
    rcases p with ⟨p,rel⟩
    rw [List.length_cons,Nat.succ_mul] at hcursor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨⟨hcopies,h₁,⟨hrel _ List.mem_cons_self,hstride,h₁⟩,⟨show cursor ≤ V by omega,h₁,h₁⟩⟩,trivial⟩
    · exact ih (cursor+copies) (by omega) (fun p hp => hrel p (.tail _ hp)) _ hr

private theorem report_fields (x : Bundle) (start V : ℕ) (one : 1 ≤ V) (end_ : start+x.useBits ≤ V)
    (hc : count x.factors ≤ x.header.cap) (hcopies : x.header.copies ≤ V)
    (hbox : x.header.boxBase+x.header.orig+x.header.cap ≤ V) :
    ∀ r ∈ reportRows x.header.boxBase x.header.orig x.header.cap x.header.copies start x.factors,
      Packet.RecordFields r V := by
  intro r hr
  rcases List.mem_append.mp hr with hl | hz
  · apply links_fields _ _ _ _ _ _ one (by dsimp only [bottomStride]; omega) hcopies _ _ r hl
    · rw [sidecar_length]; exact end_
    · intro a ha
      have hmem : a.2 ∈ List.range' x.header.orig (count x.factors) := by
        rw [← sidecar_ranks]
        exact List.mem_map.mpr ⟨a,ha,rfl⟩
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp hmem
      simp only [Nat.one_mul] at he
      omega
  · rw [List.mem_singleton] at hz
    subst r
    exact ⟨⟨hcopies,by omega,⟨by dsimp only [stagedPort,padding]; omega,
      by dsimp only [stagedPort,padding,bottomStride]; omega,one⟩⟩,trivial⟩

/-- Every actual native supplemental scalar, including the unused suffix
address at a zero-width or zero-copy box, satisfies the local numeric bound.
The hypotheses separately bound the one-copy allocation and the true compact
external-use cursor. -/
theorem supplements_recordFields (start : ℕ) (bs : List Bundle) (V : ℕ) (one : 1 ≤ V)
    (end_ : nextCursor start bs ≤ V)
    (h : ∀ x ∈ bs, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ V ∧
      x.header.boxBase+x.header.orig+x.header.cap ≤ V) :
    ∀ r ∈ supplements start bs, Packet.RecordFields r V := by
  induction bs generalizing start with
  | nil => simp [supplements]
  | cons x bs ih =>
    obtain ⟨hc,hcopy,hbox⟩ := h x List.mem_cons_self
    rw [nextCursor_cons] at end_
    have hstart : start+x.useBits ≤ V := (Nat.le_add_right _ _).trans end_
    intro r hr
    rcases List.mem_append.mp hr with hrow|ht
    · exact report_fields x start V one hstart hc hcopy hbox _ hrow
    · exact ih _ end_ (fun y hy => h y (.tail _ hy)) _ ht

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionCoverWorkspace

/-! # Demand and geometry scratch for the actual rounded initial product cover -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing
open GeometryAdviceRate (packetWords)

/-- The unfiltered demand rows are placed at the true startup end. The subsequent
geometry packet and its outputs therefore stay addressable at the actual initial
cover depth and ceiling block width. The estimate uses the full count of occupied
processor slots, including at least all literal slots. -/
theorem eventually_cover_workspace (I : Type) [Fintype I] [Nonempty I]
    {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100)
    {K : ℕ} (hK : 1 ≤ K) (fan : τ*Real.logb 2 K ≤ α) (factor : ℕ) (positive : 0 < factor) :
    ∀ᶠ n : ℕ in atTop, ∀ (r header copied w slots u k o b : ℕ) (D : Directory.Layout),
      0 < r → 0 < slots → r*literal α n ≤ slots → slots ≤ r*n →
      let N := teams α τ K n
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let arena : StartupArena := ⟨N,r,literal α n,link (τ/5) N n,header,copied⟩
      D.teams = N → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      D.block = blockWidth slots V → D.literal = literal α n →
      header ≤ r*arena.link → copied ≤ r*block (τ/5) n → logWidth r n ≤ w → 1 ≤ b → 1 ≤ w →
      packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let fresh := arena.next+7*D.candidates
      let stop := GeometryAdvice.Allocation.stop fresh u k o b w
      arena.frame+112 ≤ arena.next ∧ arena.next+7*D.candidates = fresh ∧
      factor*(stop-arena.next) ≤ r*n ∧ stop < 2^w := by
  have cover := eventually_rpow_gap (by norm_num : (0:ℝ) < 9/10) (CoverScale.sites I 1)
  have stages := eventually_geometry_stop ha ha' ht.le hK fan 1 factor
  have blocks := Diagonal.ExternalSew.eventually_block_fields I ha ha' ht.le hts hK fan
  have arenas := StartupArena.eventually_fits (by linarith : 0<τ/5) (by linarith : τ/5≤α)
  filter_upwards [cover,stages,blocks,arenas,eventually_many_teams ha τ hK 3] with n cn ns nb na three
  intro r header copied w slots u k o b D hr hs enough short N V arena team procs entries fields width lit
    hdr packet wide hb hw data fresh stop
  have ci : (CoverScale.sites I 1 : ℝ) ≤ (r:ℝ)*(n:ℝ)^(9/10:ℝ) := by
    rw [Real.rpow_zero,mul_one] at cn
    exact cn.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr))
  have cap := (CoverScale.initial_sites I ci).2
  obtain ⟨gpos,blockFits,_,_⟩ := nb r hr slots hs short
  have a := na r N header copied w hr three hdr packet wide
  have cost := ns r V arena.next u k o b w D team procs entries fields (width ▸ gpos)
    (lit ▸ (enough.trans (width ▸ blockFits))) (by simpa only [one_mul] using cap) hb hw data
  refine ⟨?_,rfl,cost.1,cost.2 positive a.2⟩
  dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingChooserHeader

/-! # The sparse chooser decodes its actual frame after the two placement passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Cube.LabelIndex

/-- The private placement writes after the cable triples, so it preserves the
public frame and the entire triple array at their original addresses. -/
theorem private_before_ends {head origin m C J desc gap i : ℕ} {before after : ℕ → ℕ}
    (run : (privateLayout head origin m C J desc gap).Image before i after) (a : ℕ)
    (lt : a < (bases origin m C J).ends) : after a = before a := by
  apply run.outside
  · intro j _
    dsimp [privateLayout,bases] at *
    omega
  · left
    dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at *
    omega

/-- Frame 6 is the actual geometry result, 7 the full physical cable count, 8 the
demand base, 9 its populated length, and 11 the true cell count after publication. -/
theorem chooser_header {W head origin m C J desc gap base : ℕ} (before : ℕ → ℕ)
    (after : Memory W) (rows : List Directory.Row) (initial : Header head origin m C J before)
    (f8 : before (head+8) = base) (headGeom : head+11 < origin) (headDemand : head+11 < base)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings after))
    (fit : rows.length < 2^W) :
    let mem := readings (Directory.ISA.publish after head base rows)
    let l := Cube.LabelIndex.layout head mem
    l.cables = origin ∧ l.cableCount = m ∧ l.deliveries = base ∧
      l.deliveryCount = rows.length ∧ l.cells = C := by
  intro mem l
  have kept (i : ℕ) (hi : i ≤ 11) (ne : i ≠ 9) : mem (head+i) = before (head+i) := by
    have d := CableTriples.published_outside after head base rows (head+i) (by omega) (Or.inl (by omega))
    have p := private_before_ends run (head+i) (by dsimp [bases]; omega)
    exact (congrArg Fin.val d).trans p
  have cnt := (Directory.ISA.publish_read after head base rows (by omega)).1
  exact ⟨(kept 6 (by decide) (by decide)).trans initial.cables,
    (kept 7 (by decide) (by decide)).trans initial.edges,
    (kept 8 (by decide) (by decide)).trans f8,(congrArg Fin.val cnt).trans (word_val _ _ fit),
    (kept 11 (by decide) (by decide)).trans initial.cells⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionReceivedFields

/-! # Private site strings, programmed literals and substituted live pins at their actual receivers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- The actual prepared substitution array, including every zero padding position. -/
def SubstitutionAt {w : ℕ} (L : Layout) (guess : ℕ → Bool) (m : Memory w) : Prop :=
  ∀ x < L.count, m (L.ibase+x) = if L.active x then Fin.ofNat _ (guess x).toNat else 0

/-- Recover the substitute array from an actual native pin return. Only the
substitution cells must survive the following public-table writes. -/
theorem substitution_of_return {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0+24 < 2^w) (teams : 0 < L.teams) (stride : L.stride < 2^w)
    (count : L.count < 2^w) (width : L.width ≤ L.count) (fits : LoopFits w L) (sep : Separated L)
    (z : Return pub macros s m) (current : Memory w)
    (keep : ∀ x < L.count, current (L.ibase+x) = z.val.2.2 (L.ibase+x)) :
    ∃ b : Fin L.guessWidth → Bool, z.val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      SubstitutionAt L (extendGuess b) current := by
  obtain ⟨E,eff⟩ := preparePins_exact L pub macros m s frame hframe teams stride count width fits
  obtain ⟨b,rfl⟩ := E.surjective z
  refine ⟨b,(eff b).1,fun x hx => ?_⟩
  rw [keep x hx,(eff b).2.2.2.2]
  exact preparedMemory_substitute L (extendGuess b) m sep le_rfl hx

end RoutingISA.Pins

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing.Directory (Row)

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "F" => ReturnedDelivery G pin ext wire D pp lp owner origin stride H PL

/-- The physical processor input at a native return's entry, independent of the
three private scratch pointers that the caller uses to interpret the pin layout. -/
theorem ReturnedDelivery.loaded (f : F) (u : Fin (R+1)) :
    (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (H u).initial := by
  let A := (f.bank u).initial
  rw [← (f.bank u).memory]
  exact A.physical

/-- A live field-zero bit in the consumer's native memory equals the programmed
literal at the true source processor. -/
theorem ReturnedDelivery.live_literal (f : F) (block : 0 < D.block) (fields : 0 < D.fields)
    (u : Fin (R+1)) (team : Fin D.teams) (tu : team.val = u.val) (p : Fin D.processors) (b : Fin D.literal) :
    let pos := p.val*D.stride+b.val
    let dst := lp (team.val*D.sites+pos/D.block)
    (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+pos%D.block) =
      TeamTapeInputEmit.headerWord w ((G.processorFields u pin ext (ib u) (hb u) (sb u)).literal
        (p.cast (f.dimensions u).1)) b.val := by
  let pos := p.val*D.stride+b.val
  let dst := lp (team.val*D.sites+pos/D.block)
  obtain ⟨row,mem,e,he,ht,hp,hf,ho,hc,hs⟩ := D.live_delivered pp lp team p ⟨0,fields⟩ block b
  simp only [Nat.zero_mul,Nat.add_zero] at hc hs
  change row.cell = dst.1 at hc
  change row.slot+e = dst.2+pos%D.block at hs
  have read := (f.receipt row mem e he u (ht.trans tu)).read
  have addr : row.sourceBase (PL u)+e = p.val*(PL u).stride+b.val := by
    change row.field = 0 at hf
    rw [Row.sourceBase,ite_eq_left hf,Nat.add_assoc,ho,hp]
  rw [addr] at read
  have result := read.trans ((f.loaded u).literal (p.cast (f.dimensions u).1) (b.cast (f.dimensions u).2))
  rw [hc,Nat.add_assoc (origin+dst.1*stride),hs,← Nat.add_assoc (origin+dst.1*stride)] at result
  exact result

/-- The live field-one lane is the guessed substituted index on the active team,
and zero in every clamped slot, after the actual receiver has returned. -/
theorem ReturnedDelivery.live_substitute (f : F) (block : 0 < D.block) (fields : 1 < D.fields)
    (u : Fin (R+1)) (team : Fin D.teams) (tu : team.val = u.val) (p : Fin D.processors) (b : Fin D.literal)
    (guess : ℕ → Bool) (subst : SubstitutionAt (PL u) guess (H u).initial) :
    let pos := p.val*D.stride+(D.literal+(D.teams-1)*D.link)+b.val
    let dst := lp (team.val*D.sites+pos/D.block)
    let x := p.val*D.literal+b.val
    (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+pos%D.block) =
      if (PL u).active x then Fin.ofNat _ (guess x).toNat else 0 := by
  let pos := p.val*D.stride+(D.literal+(D.teams-1)*D.link)+b.val
  let dst := lp (team.val*D.sites+pos/D.block)
  obtain ⟨row,mem,e,he,ht,hp,hf,ho,hc,hs⟩ := D.live_delivered pp lp team p ⟨1,fields⟩ block b
  simp only [Nat.one_mul] at hc hs
  change row.cell = dst.1 at hc
  change row.slot+e = dst.2+pos%D.block at hs
  change row.field = 1 at hf
  have addr : row.sourceBase (PL u)+e = (PL u).ibase+(p.val*D.literal+b.val) := by
    simp only [Row.sourceBase,hf,ite_eq_right (by decide : (1 : ℕ) ≠ 0),Nat.add_assoc,hp,ho,(f.dimensions u).2]
  have read := (f.receipt row mem e he u (ht.trans tu)).read
  rw [addr] at read
  have lim : p.val*D.literal+b.val < (PL u).count := by
    change p.val*D.literal+b.val < (PL u).processors*(PL u).literal
    rw [← (f.dimensions u).1,← (f.dimensions u).2]
    exact (Nat.add_lt_add_left b.isLt _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right _ p.isLt)
  have result := read.trans (subst _ lim)
  rw [hc,Nat.add_assoc (origin+dst.1*stride),hs,← Nat.add_assoc (origin+dst.1*stride)] at result
  exact result

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPlacedRoute

/-! # Complete native routes entering and returning from the allocated cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission Packing.Directory Function
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0224 (index_covered)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0232 (route_iff)

variable {w : ℕ}

/-- Resource conditions for the native route follow from the true populated
literal/pin rows, appended symbol pairs, and separated fitted address arenas.
The proof is available before constructing any transmission return. -/
theorem RouteRanges.of_banks {tab : TableLayout} {row : ℕ → TableRow} {before src : ℕ → ℕ}
    {m : Memory w} (pub : Arg → Word w) (image : tab.Image row before (readings m)) (al : tab.Allocated w)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns (tableRange tab m) d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns (tableRange tab m) d pp lp pins)
    (processors : d.processors = pins.processors) (literal : d.literal = pins.literal)
    (input : pins.processors*pins.stride ≤ origin) (substitute : pins.ibase+pins.count ≤ origin)
    {g : Cube.SharedRows.Layout} (shared : g.Emitted src before) (fit : g.Fits w src)
    (records : tab.records = g.records) (count : (d.directory pp lp).length = g.dataCount)
    (total : tab.count = g.dataCount+g.groups.choose 2) (after : tab.ordinals+tab.count ≤ origin)
    (sharedAfter : tab.ordinals+tab.count ≤ g.banks) (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    RouteRanges tab pub m := by
  have sharedFields := Cube.SharedRows.Layout.LastWriteFields.of_scheduled image al fit records total shared.rows
  constructor
  · intro k hk r self mode sel reg dest
    by_cases data : k < (d.directory pp lp).length
    · obtain ⟨lo,hi⟩ := data_destination_bounds placement bound origin stride room hw cols ⟨k,data⟩
        (directoryFrame pub m 0) mode sel reg dest
      exact ⟨after.trans lo,hi.trans dataRoom⟩
    · obtain ⟨lo,hi⟩ := shared_destination_bounds sharedFields capacity k (by omega) (total ▸ hk)
        (directoryFrame pub m 0) mode reg dest
      exact ⟨sharedAfter.trans lo,hi⟩
  · intro k hk r _
    by_cases data : k < (d.directory pp lp).length
    · let i : Fin (d.directory pp lp).length := ⟨k,data⟩
      let r := (d.directory pp lp)[i.val]
      have pos : 0 < r.width := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt :
        r ∈ d.directory pp lp)).2
      have hi := d.source_below pp lp (List.getElem_mem i.isLt) bound.processors
        (Nat.sub_lt pos (by decide : 0 < 1)) pins processors literal origin input substitute
      change (tableRange tab m i).source.val+(tableRange tab m i).width.val ≤ 2^w
      rw [sources.source i,cols.width i]
      change r.sourceBase pins+(r.width-1) < origin at hi
      change r.sourceBase pins+r.width ≤ _
      omega
    · obtain ⟨t,ht,s,hs,rfl⟩ := index_covered g (by omega : g.dataCount ≤ k) (total ▸ hk)
      have zero := (g.shared_range_fields image al records total shared.rows hs ht).2.2.2.2.1
      rw [zero,Nat.zero_add]
      exact (tableRange tab m _).width.isLt.le

/-- The data-first physical placement specializes the independent bank bounds. -/
theorem RouteRanges.of_placed {tab : TableLayout} {row : ℕ → TableRow} {before src : ℕ → ℕ}
    {m : Memory w} (pub : Arg → Word w) (image : tab.Image row before (readings m)) (al : tab.Allocated w)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns (tableRange tab m) d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns (tableRange tab m) d pp lp pins)
    (processors : d.processors = pins.processors) (literal : d.literal = pins.literal)
    (input : pins.processors*pins.stride ≤ origin) (substitute : pins.ibase+pins.count ≤ origin)
    {g : Cube.SharedRows.Layout} (shared : g.Emitted src before) (fit : g.Fits w src)
    (records : tab.records = g.records) (count : (d.directory pp lp).length = g.dataCount)
    (total : tab.count = g.dataCount+g.groups.choose 2) (after : tab.ordinals+tab.count ≤ origin)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    RouteRanges tab pub m :=
  of_banks pub image al placement bound origin stride room hw cols sources processors literal input substitute
    shared fit records count total after (by omega) (by omega) capacity

/-- An arbitrary return of the complete native route supplies a true transmission
history at exactly the memory produced by scheduling, successful relay and padding
checks, and precisely the same final words and chronological guesses. -/
theorem route_history_of_return (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (safe : ∀ mt, l.Image row (readings m) (readings mt) → RouteRanges l pub mt)
    (z : Returns route pub mac s m) :
    ∃ h : TeamHistory w, h.pub = pub ∧ h.macros = mac ∧ h.rows = tableRange l h.initial ∧
      h.count = l.count ∧ l.Image row (readings m) (readings h.initial) ∧ routingChecks l row f pub fit teams h.initial ∧
      h.history.val.2 = z.val.2 ∧ h.history.val.1.flatMap TeamRAM.Event.choices = z.val.1.flatMap TeamRAM.Event.choices ∧
      ∃ log t, Runs pub mac scheduleTable s m log t h.initial := by
  obtain ⟨⟨log,endBank,endMem⟩,full⟩ := z
  obtain ⟨start,entry,pre,tail,rfl,setup,transmit⟩ := Runs.seq_iff.mp (route_iff.mp full)
  obtain ⟨mid,scheduled,ss,cc,rfl,sched,chk⟩ := Runs.seq_iff.mp setup
  obtain ⟨_,_,_,canonical,_,_,image⟩ := scheduleTable_image pub mac s m l row al rowsFit hf loaded initial
  obtain ⟨rfl,rfl,rfl⟩ := sched.unique_of_deterministic (by decide) canonical
  change l.Image row (readings m) (readings scheduled) at image
  have checked := (route_checks pub mac mid scheduled image al ordered rowsFit hf loaded f im fit teams capacity).sound chk
  obtain ⟨rfl,pass⟩ := checked
  have ranges := safe _ image
  obtain ⟨E,eff⟩ := image_sender_equiv image al rowsFit initial pub mac start hf loaded f
    (image.broadcast_of_ordered ordered hf im) fit teams capacity
    (fun i hi => Range.directorySeparated_of_ordered ordered _ _ (ranges.destinations i hi))
    (fun i hi => teams ▸ Range.scheduleSeparated_of_ordered image ordered pub hf loaded _ _ (ranges.destinations i hi))
    ranges.sources
  have ct := image_count image al pub hf loaded
  let h := TeamHistory.ofEquiv (tableRange l entry) pub mac entry start E
    (fun b => ⟨(eff b).1,((eff b).2.1).trans (congrArg (tableMemory _ _ _ _ _) ct.symm)⟩) ⟨(tail,endBank,endMem),transmit⟩
  refine ⟨h,rfl,rfl,rfl,ct,image,pass,rfl,?_,⟨_,_,sched⟩⟩
  change tail.flatMap TeamRAM.Event.choices = ((ss++cc)++tail).flatMap TeamRAM.Event.choices
  rw [List.flatMap_append,Pins.noChoices (sched.seq chk) (by decide),List.nil_append]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCubeRawGrid

/-! # The field diagonal sum on the physical evaluator's complete raw choices

The owner schedule for a profile depends on the minimum cut of its selected
packets, the actual incoming data, and their public product labels. Each
term retains its own routed payloads and all bits of each cell's flat private
vector, before filtering any checks or combining any signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F}

/-- The public numbered site rows and the incoming deliveries used by the
actual greedy assignment of groups to teams. -/
structure FieldRawLayout (L : FieldPacketPlan N F) (S : FieldSiteDirectory N T) where
  /-- Number of site slots in the public frame. -/
  sites : ℕ
  /-- Real public ordering of the inherited work regions. -/
  siteID : N.Site ↪ Fin sites
  /-- The operands delivered to cells after the incoming index checks. -/
  Operand : Type
  finiteOperand : Fintype Operand
  /-- The cell receiving each operand. -/
  recv : Operand → L.Cell
  /-- Number of incoming bits for each delivered operand. -/
  dataWidth : Operand → ℕ

attribute [instance] FieldRawLayout.finiteOperand

namespace FieldRawLayout

variable {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T} (V : FieldRawLayout L S)

/-- Team owner computed by the real first-minimum-cut and greedy group schedule. -/
def owners (R : ℕ) (select : Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) :
    Fin L.alphabet → Fin (R+1) :=
  greedyOwner R L.bitWidth L.supply L.label V.recv V.dataWidth select

/-- Raw routed payload choices and the complete private wire and work bits. -/
abbrev Raw (R : ℕ) := S.RoutedRaw L (V.owners R)

/-- Each full raw choice array reconstructs its work bits and physical cube assignment. -/
noncomputable def read (R : ℕ) : V.Raw R ≃ (S.Work × L.Path) :=
  S.routedRawEquiv L V.siteID (V.owners R)

end FieldRawLayout
end FiniteDiagonal

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
  {F : Type*} [Field F] [Fintype F]
  (G : Wiring R r t d link inner n Edge)
  (teams : PackPorts Unit b K h ≃ Fin (R+1))
  (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth G) => 1) b K h)))
  (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
  (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
  (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i))

/-- Each complete raw term has one exterior assignment, one adaptive history
and the data choices of that history's real cell and cube layout. -/
abbrev GridRawTerm (R r link : ℕ) {P : Type} [Fintype P] {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
    (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
    (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (frames i).Raw R

/-- Product of every scalar/sign observation and every selected cube vertex on these literal bits. -/
noncomputable def rawValue (pin : Fin d → Bool) (raw : GridRawTerm R r link H plans dirs frames) : F :=
  let i := raw.2.1
  let a := (frames i).read R raw.2.2
  (dirs i).pathValue (plans i) (historyPorts G teams pin raw.1) a.2 a.1

omit [Fintype Edge] [Fintype F] in
/-- Summing all raw private bits contracts the real sparse tables at the
independently opened host ends, then sums the ordinary cube expansion. -/
theorem sum_rawValue (pin : Fin d → Bool) :
    (∑ raw : GridRawTerm R r link H plans dirs frames, rawValue G teams H plans dirs frames pin raw) =
      ∑ a : GridAssignedTerm R r link H, gridAssignedWeight G teams H pin a := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ext _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun i _ => ?_
  exact ((dirs i).value_eq_raw_sum (plans i) (frames i).siteID ((frames i).owners R)
    (historyPorts G teams pin ext)).symm

/-- The substituted tensor is the field sum on the actual layout's raw
assignments, including the complete, possibly nondeterministic private tapes. -/
theorem field_contraction_eq_raw_values
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth G) => 1)) (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits G team pin ext p) = fieldValue G F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction G F pin = ∑ raw : GridRawTerm R r link H plans dirs frames,
      rawValue G teams H plans dirs frames pin raw :=
  (field_contraction_eq_grid_assignments G teams H B pin computes expand).trans
    (sum_rawValue G teams H plans dirs frames pin).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsStep

/-! # Native transition for each actual populated delivery or cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

set_option maxHeartbeats 3000000 in
/-- Emit one positive interval precisely when its row points into the supplied
bank. Private-description deliveries are skipped at their actual offset. -/
theorem data_step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < l.count)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac dataStep r m dataStep.slots
      (StepResult l (readings m) i used (l.liveRow before i)) := by
  have hreg (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : readings r j = l.regValue j.val := ready j hj
  have atRow (j : ℕ) (hj : j < 7) : readings m (l.deliveries+7*i+j) = before (l.deliveries+7*i+j) :=
    freeze _ (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have t4 := atRow 4 (by decide)
  have t5 := atRow 5 (by decide)
  have t6 := atRow 6 (by decide)
  have cFit : before (l.deliveries+7*i+4) < l.cells := fit.dataCell i hi
  have supplied := freeze (l.supplied+before (l.deliveries+7*i+4)) (Or.inr (Or.inr (Or.inl ⟨by
    dsimp [Layout.supplied]; omega,by omega⟩)))
  have absBase := freeze (l.host.cells+2*before (l.deliveries+7*i+4)+1) (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))
  have ends := fit.dataEnd
  have capacity := fit.quadEnd
  have supEnd := fit.relativeEnd
  have bankEnd := fit.cellEnd
  by_cases small : before (l.deliveries+7*i+5) < before (l.supplied+before (l.deliveries+7*i+4))
  · by_cases zero : before (l.deliveries+7*i+6) = 0
    · apply run_step_of_eval pub mac r m l .data i used _ ready
      · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
          Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t4,t5,t6,supplied,small,zero]
        omega
      · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
          NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,t6,supplied,small,zero,
          Layout.liveRow,live,Layout.row,Packing.BottomReports.Writer.write]
    have pos : 0 < before (l.deliveries+7*i+6) := Nat.pos_of_ne_zero zero
    let q : Quad := ⟨before (l.deliveries+7*i+4),before (l.deliveries+7*i+5),
      before (l.host.cells+2*before (l.deliveries+7*i+4)+1)+before (l.deliveries+7*i+5),
      before (l.deliveries+7*i+6)⟩
    have src := fit.dataSource i hi q (by simp [q,Layout.liveRow,live,Layout.row,small,pos])
    dsimp only [q] at src
    apply run_step_of_eval pub mac r m l .data i used _ ready
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,cnt,
        t4,t5,t6,supplied,small,zero,absBase,appendQuad]
      omega
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,t6,supplied,small,zero,pos,absBase,
        appendQuad,Layout.liveRow,live,Layout.row,Quad.words,Packing.BottomReports.Writer.write]
  · apply run_step_of_eval pub mac r m l .data i used _ ready
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t4,t5,supplied,small]
      omega
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,supplied,small,Layout.liveRow,
        live,Layout.row,Packing.BottomReports.Writer.write]

/-- One verified iteration of any of the three fixed native passes. -/
theorem step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (p : Pass) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < p.count l)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac p.step r m p.step.slots (StepResult l (readings m) i used (p.row l before i)) := by
  cases p with
  | cable side => exact cable_step_run pub mac r m l before side i used fit ready freeze idx cnt hi room
  | data => exact data_step_run pub mac r m l before i used fit ready freeze idx cnt hi room

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionChosenPhysical

/-! # The chosen reader starts on the actual physical program table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "indexWidth" => (h+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a)

section Operands
variable (places : Fin (teams+1) → ReaderPlacement W) (fit : fitsWith physical reg 32 r W a teams link n e)

/-- Concrete ordinary operand bank which points to precisely the chosen reader's packet,
actual pin arrays and the real layout of its processor tapes. -/
noncomputable def ChosenReader.siteOperandsWith (header : ℕ) (u : Fin (teams+1)) : PacketOperands :=
  let p := reader.packetAt (places u)
  let G := wiringWith physical P S indexWidth link n e fit
  let A : AdviceLayout := ⟨adviceOffsetWith physical r 32 reg W n,p.bits.length,(places u).dense⟩
  operandsAtSite G u (places u).row (places u).column (A.dst+p.offset)
    (places u).frame header (places u).broadcast A p

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStartWith physical r 32 reg W n
local notation "packs" => fun v : Fin (teams+1) => reader.packetAt (places v)
local notation "operands" => reader.siteOperandsWith physical P S places fit

/-- Install all ordinary operands, the chosen reader packet, the two wider advice stripes
and the actual original private descriptions in a single signed wiring. -/
noncomputable def ChosenReader.startupSitesWith (header : ℕ) : SiteData teams r reg 32 W a :=
  (S.withOperands (operands header)).joint D start packs boot geom bootBits geomBits strings

variable {Q Γ : Type} [Fintype Q] {m g : ℕ} (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- The first free bit in the ordinary interpreter is the actual physical offset
of that interpreter's complete fixed prefix. -/
theorem freeStartWith_ordinary : freeStartWith (TeamSite.Processor.machine P lib) r 32 reg W n =
    freeStart P lib r W n := (freeStart_eq P lib n).symm

/-- The original signed site data is recovered on the original interpreter. -/
theorem ChosenReader.startupSitesWith_ordinary (fit₀ : Fits P lib r W a teams link n e) (header : ℕ) :
    reader.startupSitesWith (TeamSite.Processor.machine P lib) P S places fit₀ D boot geom bootBits geomBits strings header =
      reader.startupSites P lib S places fit₀ D boot geom bootBits geomBits strings header := by
  unfold ChosenReader.startupSitesWith ChosenReader.startupSites
  rw [freeStartWith_ordinary P lib]
  rfl

end Operands

variable (fit : fitsWith physical reg 32 r W a teams link n e)

/-- The literal size includes the program prefix, all initialization parameters,
the distributed advice bit and the entire free region. -/
noncomputable def ChosenReader.startupArenaWith (free peers header : ℕ) : StartupArena :=
  ⟨teams+1,r,entryLiteral physical (W+1) n (prefixCapacity r 32 reg W n+1+free),
    peers,header,reader.packetBitCount⟩

variable (valuation entry totals : Fin (teams+1) → ℕ) (extension : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)

local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "off" => adviceOffsetWith physical r 32 reg W n
local notation "operands" => reader.siteOperandsWith physical P S place fit L.header

/-- The allocator's tuple is the ordinary operand bank actually encoded on each processor. -/
theorem ChosenReader.siteOperands_arenaWith (u : Fin (teams+1)) :
    operands u = (arena).operands u off (reader.packetAt (place u)) := by
  let A := arena
  let G := wiringWith physical P S indexWidth link n e fit
  let p := reader.packetAt (place u)
  change operandsAtSite G u A.ibase A.hbase (A.dense+p.offset) A.frame L.header A.broadcastBase
    ⟨off,p.bits.length,A.dense⟩ p = A.operands u off p
  rw [show p.bits.length = A.copied from reader.packetAt_length (place u)]
  rfl

/-- The nonempty broadcast fits into an actual unordered block and the chosen packet
fits on its physical processors. The single allocation ceiling now bounds all addresses
used by the broadcast, advice decoder, pin substitution, and identity checker. -/
theorem ChosenReader.arena_fitsWith (u : Fin (teams+1)) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let B := operands u
    let p := reader.packetAt (place u)
    B.Fits W ∧ B.broadcast.Fits W B.frameBase ∧ B.advice.Fits B.broadcast W B.frameBase ∧
      ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length ∧
      LoopFits W B.layout ∧ IdentityFits B.layout W ∧ B.layout.width ≤ B.layout.count := by
  have three := L.three
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have block : L.header ≤ link*r := by
    have load := L.fits edge
    rw [Nat.mul_comm]; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_left (hdr.trans_le block)
  have peers : 0 < link := Nat.pos_of_mul_pos_right (hdr.trans_le block)
  have slot : off < (arena).literal := by
    change _ < entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a)
    unfold adviceOffsetWith entryLiteral
    omega
  intro B p
  have all := (arena).fits u off p three procs (Nat.zero_le _ |>.trans_lt slot) peers hdr block slot
    (reader.packetAt_length (place u)).le copies ceiling
  dsimp only [B]
  rw [reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u]
  exact all

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header

set_option maxRecDepth 3500 in
/-- On the actual signed site, arbitrary nonheader wires are allowed during the initial packet and header copy. -/
theorem ChosenReader.arena_header_startupCommonWith (bits : List Bool) (length : bits.length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits bits length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let T := sites
    let B := operands u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let ext := wire
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  have bounds := reader.arena_fitsWith physical P S fit valuation entry totals extension L u hdr copies ceiling
  intro T B p pub G ext F f initial
  have scalar := B.packetFrame (S.publicWords u) bounds.1
  have base : (pub 0).val = B.frameBase := B.frameBase_word (S.publicWords u) bounds.1
  obtain ⟨es,z,mz,run,cost,events,post⟩ := JointHeader.packet_header_runCommonWith physical P T
    (fun v => reader.packetAt (place v)) link n e fit u pin L bits length wire common
    B.layout.ibase B.layout.hbase B.layout.starbase B.broadcastBase pub mac bank B.advice
    scalar (base.symm ▸ bounds.2.1) (base.symm ▸ bounds.2.2.1) (base.symm ▸ bounds.2.2.2.1)
    rfl le_rfl rfl (base.symm ▸ Nat.le_add_right _ _) (Or.inl (by
      change (arena).dense+(reader.packetAt (place u)).bits.length ≤ (arena).dense+reader.packetBitCount
      rw [reader.packetAt_length]))
  exact ⟨es,z,mz,run,cost,events,post,joint_image_with physical P (S.withOperands operands)
    D (fun v => reader.packetAt (place v)) boot geom bootBits geomBits strings fit
    u pin ext B.layout.ibase B.layout.hbase B.layout.starbase regions⟩

/-- The real signed processor executes the jointly allocated chosen-reader and broadcast
startup on every team. All machine fit and copy disjointness obligations follow from the
physical packet count, a nonempty broadcast and the contiguous arena ceiling. -/
theorem ChosenReader.arena_header_startupWith (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let T := sites
    let B := operands u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let ext := JointHeader.exterior L bits length payload
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  exact reader.arena_header_startupCommonWith physical P S fit valuation entry totals extension L D boot geom
    bootBits geomBits strings bits length (JointHeader.exterior L bits length payload)
    (JointHeader.exterior_header L bits length payload) u pin mac bank regions hdr copies ceiling

end Diagonal

end BorderVNP
end Computability
end OAI

end
