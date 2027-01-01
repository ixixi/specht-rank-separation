module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0300
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0351
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0352
public import OAI.Computability.BorderVNP.PlaneProof.S0242

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalEmitterCost

/-! # Cost of the terminal deck and routing emitter

The final catalog lookup uses one sparse table and one query per reserved
site. The same frame then supplies all cable, delivery, address and public
control words. The original history is read once by wire selection.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0293 (padded lookup_poly)

variable {I X Y Move : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Move]
    {q d V E C b w L R n J o v reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b)

omit [Fintype I] in
/-- Linear-in-rows cubic-in-word-length cost of the finite cover lookup. -/
theorem owner_cost (rows : C+V ≤ R) (hr : 0<R) (word : keyWidth q (d+1) ≤ L)
    (bits : b ≤ L) (logs : Nat.clog 2 R ≤ L) :
    (frame (V:=V) (E:=E) (w:=w) enum number cf Move).size ≤ 1000*R*(L+1)^3 := by
  have h := frame_size (V:=V) (E:=E) (w:=w) enum number cf Move
  have ord := (Nat.clog_mono_right 2 rows).trans logs
  exact h.trans ((Nat.mul_le_mul (padded rows hr) (lookup_poly word bits ord)).trans (by ring_nf; rfl))

omit [Fintype I] in
/-- Both immutable field bits and all dynamic source arrays contribute their
actual gate counts. The three slot-marker arrays and length-only control
fields are included. All remaining packet outputs contribute through rest. -/
theorem emitter_cost (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ)
    (name : ℕ → ℕ → ℕ) (hb : b ≤ w) (old : Fin J → Fin V)
    (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w)) (read : RouteRows.Pins Move q (d+1) V E w → Y)
    (controls : Fin v → Fin (2^w)) (rest : Frame (Wires Move q d V E w b ⊕ Bool) (Outputs o w))
    (rows : 1+CellAddressCircuit.count V (E+p.slots) ((p.R+1)*p.sites) C + J + ((p.R+1)*p.sites) ≤ R)
    (word : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let src := boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
    let F := TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width
    let B := FieldExport.fields F p name
    let em := terminalEmitter B hb old id (withPrivateViews B old (withControls controls rest)) (withSewnFields src)
    em.size ≤ aux.size + rest.size + 16000*R*(L+1)^3 + 4 := by
  intro src F B em
  have base : 1+(((E+p.slots+C)+(V+C))+(((E+p.slots+(E+p.slots))+(p.R+1)*p.sites)+C))+J+(p.R+1)*p.sites ≤ R := rows
  have lookup := owner_cost (V:=V) (E:=E) (w:=w) (Move:=Move) enum number cf
    (show C+V ≤ R by omega) (by omega) word widths.1 widths.2.2
  have source := boundFrame_size enum number cf
    (Frame.initial (Sum.inr ∘ read) : Frame ((X ⊕ Fin reserve) ⊕ Y) _) aux
  have total := sewn_export_size p F src name hb old (withControls controls rest) rows
    ⟨widths.2.1,widths.1,widths.2.1,widths.2.2⟩
  simp only [Frame.initial_size,Nat.zero_add] at source
  simp only [terminalEmitter,Frame.subst_size,Frame.select_size,em]
  simp only [Frame.subst_size,withControls_size] at total
  change (withSewnFields src).size+(full B hb old id (withPrivateViews B old (withControls controls rest))).size ≤
    src.size+2+rest.size+15000*R*(L+1)^3 at total
  change src.size ≤ aux.size+_+2 at source
  have both : 1000*R*(L+1)^3+15000*R*(L+1)^3 = 16000*R*(L+1)^3 := by ring
  omega

/-- The actual interpreter output-word count includes the cable triples,
placement pairs, private-size views, immutable controls, and remaining
packet words. Its routing contribution is bounded by the same rectangle. -/
theorem output_count {s m n C J A v o R : ℕ}
    (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R) :
    3*m+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))) ≤ 3*R+v+o := by
  unfold CellAddressCircuit.count at rows
  unfold RoutingOutputs.count
  omega

/-- The actual quaternion-word key and both pointer widths are polylogarithmic
in the selected team parameters, even when most reserved site rows are vacant. -/
theorem sorting_width (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] {r n R d : ℕ} (hr : 1≤r) (hn : 1≤n)
    (tiles : Fintype.card (I → Deck (d+1)) ≤ R) (space : R ≤ r*n) :
    let H := TeamScales.logWidth r n
    let K := (360*Fintype.card I+60)*H
    keyWidth (Fintype.card I) (d+1) ≤ K ∧ 60*H ≤ K ∧ Nat.clog 2 R ≤ K := by
  classical
  intro H K
  have budget : Nat.clog 2 R ≤ H := by
    change Nat.clog 2 R ≤ TeamScales.logWidth r n
    rw [Shortening.PublicCapacity.public_logWidth]
    exact Nat.clog_mono_right 2 (space.trans (by nlinarith only [Nat.zero_le (r*n)]))
  have hH : 1≤H := by
    change 1 ≤ TeamScales.logWidth r n
    rw [Shortening.PublicCapacity.public_logWidth]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hr hn]))
  have hdepth := Shortening.PublicPopulation.depth_le_clog_tiles I (d+1)
  have hsort := (Nat.clog_mono_right 2 tiles).trans budget
  have hd : d+2 ≤ 4*H := by omega
  have hkey := Nat.mul_le_mul_left (90*Fintype.card I) hd
  have eq : keyWidth (Fintype.card I) (d+1) = 90*Fintype.card I*(d+2) := by
    dsimp [keyWidth,Cover.AddressCircuit.width]; ring
  have base : 60*H ≤ K := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have tail : H ≤ 60*H := Nat.le_mul_of_pos_left H (by decide)
  refine ⟨?_,base,budget.trans (tail.trans base)⟩
  rw [eq]
  exact hkey.trans (by dsimp only [K]; rw [Nat.add_mul]; nlinarith only [Nat.zero_le H])

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalRetainedEmitter

/-! # Terminal routing and packet output with the separately retained chronological tape

The canonical routing outputs depend on the terminal field bus. The complete cell
packet also reads the saved public history. Both buses are evaluated on the same
native input before the routing fields and packet programs are joined.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Z H Γ A : Type*} [Fintype Z] [Fintype H] [Fintype Γ] [Fintype A]
variable {s m n C d k w J P o u v : ℕ}

/-- Lift a field computation by wiring all its primary inputs to the first
part of the common terminal bus. This adds no gates. -/
noncomputable def lift (f : Frame Z A) : Frame (Z ⊕ H) A := f.subst (Frame.initial Sum.inl)

@[simp] theorem lift_size (f : Frame Z A) : (lift (H := H) f).size = f.size := by simp [lift]

@[simp] theorem lift_eval (f : Frame Z A) (z : Z → Bool) (h : H → Bool) (i : A) :
    (lift f).eval (Sum.elim z h) i = f.eval z i := by
  have eqn : (Frame.initial (Sum.inl : Z → Z ⊕ H)).eval (Sum.elim z h) = z := by funext j; simp
  simp only [lift,Frame.subst_eval,eqn]

/-- Hold only the additional pins fixed in the evaluation lemma. The emitted
program itself always reads them from its actual separately retained tape. -/
noncomputable def atExtra (f : Frame (Z ⊕ H) A) (h : H → Bool) : Frame Z A :=
  f.subst ((Frame.initial (id : Z → Z)).step (Sum.elim StatementCircuit.Expr.input (StatementCircuit.Expr.const ∘ h)))

@[simp] theorem atExtra_eval (f : Frame (Z ⊕ H) A) (h : H → Bool) (z : Z → Bool) (i : A) :
    (atExtra f h).eval z i = f.eval (Sum.elim z h) i := by
  have eqn : ((Frame.initial (id : Z → Z)).step (Sum.elim StatementCircuit.Expr.input (StatementCircuit.Expr.const ∘ h))).eval z = Sum.elim z h := by
    funext p; cases p <;> simp [StatementCircuit.Expr.eval]
  simp only [atExtra,Frame.subst_eval,eqn]

private theorem prepended {l : ℕ} (f : Frame Z (Fin l × Fin w)) (rest : Frame (Z ⊕ H) (Outputs o w))
    (r : Frame Z (Outputs o w)) (z : Z → Bool) (h : H → Bool)
    (same : ∀ j, rest.eval (Sum.elim z h) j = r.eval z j) (i : Outputs (l+o) w) :
    (GeometryOutput.prepend (lift f) rest).eval (Sum.elim z h) i = (GeometryOutput.prepend f r).eval z i := by
  rcases i with ⟨i,j⟩ | ⟨⟩
  · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [same]
  · exact (GeometryOutput.prepend_valid ..).trans ((same _).trans (GeometryOutput.prepend_valid ..).symm)

/-- Insert control words as aliases of the two shared constant input wires.
The packet's gate table does not depend on any chosen control address. -/
noncomputable def joinedControls (controls : Fin v → Fin (2^w))
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) : Frame ((Z ⊕ Bool) ⊕ H) (Outputs (v+o) w) :=
  packet.withInput.select (Sum.elim (fun p => Fin.addCases
    (fun i => Sum.inl (.inl (.inr ((ParseBatchCounts.numberWords w).symm (controls i) p.2))))
    (fun i => Sum.inr (.inl (i,p.2))) p.1) (fun j => Sum.inr (.inr j)))

@[simp] theorem joinedControls_first (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (z : Z ⊕ Bool → Bool) (h : H → Bool) (i : Fin v) (j : Fin w) :
    (joinedControls controls packet).eval (Sum.elim z h) (.inl (i.castAdd o,j)) = (controlWords controls).eval z (i,j) := by
  simp [joinedControls,controlWords]

@[simp] theorem joinedControls_rest (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (x : (Z ⊕ Bool) ⊕ H → Bool) (i : Fin o) (j : Fin w) :
    (joinedControls controls packet).eval x (.inl (Fin.natAdd v i,j)) = packet.eval x (.inl (i,j)) := by simp [joinedControls]

@[simp] theorem joinedControls_valid (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (x : (Z ⊕ Bool) ⊕ H → Bool) :
    (joinedControls controls packet).eval x (.inr ()) = packet.eval x (.inr ()) := by simp [joinedControls]

/-- Public addresses and the length-only control words precede the joined
private packet. The packet can read both current fields and retained rows. -/
noncomputable def privateControls (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) :
    Frame ((Z ⊕ Bool) ⊕ H) (Outputs ((C+(J+C))+(v+o)) w) :=
  GeometryOutput.prepend (lift (privateViews F old)) (joinedControls controls packet)

theorem privateControls_size (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) :
    (privateControls F old controls packet).size = (privateViews F old).size+packet.size := by
  simp [privateControls,joinedControls]

theorem privateControls_eval (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (z : Z ⊕ Bool → Bool) (h : H → Bool) (i : Outputs ((C+(J+C))+(v+o)) w) :
    (privateControls F old controls packet).eval (Sum.elim z h) i =
      (withPrivateViews F old (withControls controls (atExtra packet h))).eval z i := by
  apply prepended
  intro col
  rcases col with ⟨i,j⟩ | ⟨⟩
  · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
  · exact (joinedControls_valid ..).trans ((atExtra_eval ..).symm.trans (withControls_valid ..).symm)

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame Γ Z) (keep : Frame Γ H)

/-- One fixed native emitter on the original branch. The retained program is
compiled once alongside the terminal fields, before all numeric outputs are selected. -/
noncomputable def emitter : Frame Γ (Fin (m*3+(RoutingOutputs.count m C J P+o)) × Fin w) :=
  let f := GeometryOutput.prepend (lift (CableTriples.frame F hk le_rfl))
    (GeometryOutput.prepend (lift (tail F hk old ports)) rest)
  (f.select Sum.inl).subst (parallelFrame src keep)

theorem emitter_size : (emitter F hk old ports rest src keep).size =
    src.size+keep.size+(CableTriples.frame F hk le_rfl).size+(tail F hk old ports).size+rest.size := by
  simp [emitter]
  omega

/-- The native retained emitter has the ordinary routing prefix and exactly
the new packet suffix evaluated on the same branch's real historical outputs. -/
theorem emitter_eval (y : Γ → Bool) (i : Fin (m*3+(RoutingOutputs.count m C J P+o)) × Fin w) :
    (emitter F hk old ports rest src keep).eval y i =
      (full F hk old ports (atExtra rest (keep.eval y))).eval (src.eval y) (.inl i) := by
  have joined : (parallelFrame src keep).eval y = Sum.elim (src.eval y) (keep.eval y) := by
    funext z; cases z <;> simp
  simp only [emitter,Frame.subst_eval,Frame.select_eval,joined,full]
  apply prepended
  intro c
  apply prepended
  intro j
  exact (atExtra_eval ..).symm

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingWorkspace

/-! # Placement workspace for the actual selected geometry output

The one-field and two-field instances reserve the true candidate count before
the selected circuit's scratch. Both placement-table bases and all thirty-seven
indirect controls lie within that allocation. The site block width is the
ceiling obtained from the actual number of occupied verifier slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing RoutingOutputs
open GeometryAdviceRate (packetWords)

/-- Uniform room for the real directory and geometry, including a verifier
whose occupied slots use just one live field. -/
theorem eventually_cover_workspace_fields (I : Type) [Fintype I] [Nonempty I]
    {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100)
    {K : ℕ} (hK : 1 ≤ K) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r header copied w slots u k o b : ℕ) (D : Directory.Layout),
      0 < r → 0 < slots → r*literal α n ≤ slots → slots ≤ r*n →
      let N := teams α τ K n
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let arena : StartupArena := ⟨N,r,literal α n,link (τ/5) N n,header,copied⟩
      D.teams = N → D.processors = r → D.entries = K^epochs τ n*V → D.fields ≤ 2 →
      D.block = blockWidth slots V → D.literal = literal α n →
      header ≤ r*arena.link → copied ≤ r*block (τ/5) n → logWidth r n ≤ w → 1 ≤ b → 1 ≤ w →
      packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let fresh := arena.next+7*D.candidates
      let stop := GeometryAdvice.Allocation.stop fresh u k o b w
      arena.frame+112 ≤ arena.next ∧ stop ≤ 2*r*n ∧ stop < 2^w := by
  have base := eventually_cover_workspace I ha ha' ht hts hK fan 1 (by decide)
  have arenas := StartupArena.eventually_fits (by linarith : 0<τ/5) (by linarith : τ/5≤α)
  filter_upwards [base,arenas,eventually_many_teams ha τ hK 3] with n cut asize three
  intro r header copied w slots u k o b D hr hs litSlots slotCap N V arena nt nr ne nf nb nl hH hC hw hb hw' cap fresh stop
  let two := { D with fields := 2 }
  have x := cut r header copied w slots u k o b two hr hs litSlots slotCap nt nr ne rfl nb nl hH hC hw hb hw' cap
  let top := GeometryAdvice.Allocation.stop (arena.next+7*two.candidates) u k o b w
  change arena.frame+112 ≤ arena.next ∧ _ ∧ 1*(top-arena.next) ≤ r*n ∧ top < 2^w at x
  have counts : D.candidates ≤ two.candidates := by
    change 2*D.entries+D.teams*D.processors*D.fields*(D.literal/D.block+2) ≤
      2*D.entries+D.teams*D.processors*2*(D.literal/D.block+2)
    gcongr
  have le : stop ≤ top := by
    dsimp only [stop,top,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense,
      GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,fresh]
    omega
  have arenaRoom := (asize r N header copied w hr three hH hC hw).1
  change arena.next < r*n at arenaRoom
  have diff := x.2.2.1
  rw [one_mul] at diff
  exact ⟨x.1,by rw [Nat.mul_assoc]; omega,le.trans_lt x.2.2.2⟩

/-- Concrete placement room obtained from the real evaluator's output count
and the end of its allocated scratch, on each selected network. -/
theorem output_directory_room {n r W base u k o b gap m C slots : ℕ} {α ξ : ℝ}
    (D : Directory.Layout) (hn : 1 ≤ n) (hr : 1 ≤ r) (ha : 0 ≤ α) (hx : 0 ≤ ξ)
    (teams : D.teams ≤ n) (procs : D.processors = r) (fields : D.fields ≤ 2)
    (lit : D.literal = literal α n) (linkEq : D.link = link ξ D.teams n)
    (sites : r ≤ D.sites) (cover : D.sites ≤ r*n) (block : D.block = blockWidth slots D.sites)
    (pos : 0 < slots) (supply : r*D.literal ≤ slots) (slotCap : slots ≤ r*n)
    (desc : D.description ≤ D.literal/2) (entries : D.entries ≤ D.teams*D.sites)
    (tails : D.entries*D.description ≤ D.teams*r*(D.literal/2))
    (extra : gap ≤ n^2) (wide : 16*(logWidth r n+2) ≤ W) :
    let a := D.teams*D.sites
    let fresh := base+7*D.candidates
    let origin := GeometryAdvice.Allocation.dest fresh u k o b
    let stop := GeometryAdvice.Allocation.stop fresh u k o b W
    let p := bases origin m C D.entries
    m*3+RoutingOutputs.count m C D.entries a+((C+(D.entries+C))+37) ≤ o →
    stop ≤ 2*r*n → stop < 2^W →
    base+7*D.candidates ≤ origin ∧ controlsBase origin m C D.entries a+36 < 2^W ∧
      width n (1/5)+gap+D.entries*D.description ≤ 3*(r*n)^2 ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound D p.privatePairs p.livePairs (3*(r*n)^2)) < 2^W := by
  intro a fresh origin stop p out small room
  have whole : controlsBase origin m C D.entries a+37 ≤ stop := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at out ⊢
    change _ ≤ origin+o+GeometryOutput.packetCount u k o b*W+GeometryOutput.packetCount u k o b
    omega
  have indices : p.privatePairs ≤ 2*r*n ∧ p.livePairs ≤ 2*r*n := by
    dsimp only [controlsBase,p,bases] at whole ⊢
    omega
  exact ⟨by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,fresh]; omega,
    by omega,Directory.ISA.directory_slot_word_room D hn hr ha hx teams procs fields lit linkEq sites cover block
      pos supply slotCap desc entries tails indices extra wide⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomStride

/-! # Length-only scratch and burst reservations for genuine signed cell calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamScales VPVNP.BurstRAM CellMacro CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0330 (small_width)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0133 (frame_length)

/-- Each unpacked private argument has its own address window. The bound is
independent of its actual source directories and guessed report bits. -/
def scratchWindow (n : ℕ) := (n+1)^2

/-- A packed private call uses no more than the physical square-root probe
bound, hence fits this integral length-only window. -/
def burstWindow (n : ℕ) := n+1

/-- The true framed burst occupies enough physical bits to recover its payload. -/
theorem packed_payload_room {w : ℕ} (hw : 0<w) (payload : List Bool) :
    payload.length ≤ w*(CompactFrame.pack w payload).length := by
  have h := TeamPrivateCall.inputBits_length (CompactFrame.pack w payload)
  rw [CompactFrame.inputBits_pack hw,List.length_append,List.length_replicate,frame_length] at h
  rw [Nat.mul_comm]; omega

/-- The actual private burst's certified probe bound covers all three
reservations: raw compact exterior bytes, unpacked scratch and packed words. -/
theorem windows_of_packet {w n p : ℕ} (D : Directory) (f : SparseExterior.Field)
    (hn : 1≤n) (hw : 0<w) (width : w≤n)
    (packed : (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ TeamScales.width n (1/2)) :
    f.bytes.length ≤ scratchWindow n ∧ (Packet.input D p f.bytes).length ≤ scratchWindow n ∧
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ burstWindow n := by
  have count := packed.trans (small_width hn (1/2) (by norm_num))
  have digits := (packed_payload_room hw (Packet.input D p f.bytes)).trans (Nat.mul_le_mul width count)
  have sq : n*n ≤ scratchWindow n := by unfold scratchWindow; nlinarith
  have src : f.bytes.length ≤ (Packet.input D p f.bytes).length := by simp [Packet.input]
  exact ⟨src.trans (digits.trans sq),digits.trans sq,count.trans (Nat.le_succ _)⟩

/-- Apply the selected schedule's authentic private interpreter receipt to
a sorted sparse cell. No separate bound on its encoded payload is required. -/
theorem windows_from_private {A T B j H R k n r : ℕ} (receipt : SparseExterior.PrivateCallsAt A T B j H R k n r)
    (hn : 1≤n) (M E w p U : ℕ) (hM : M≤width n (1/5)) (hE : E≤width n (1/4)) (hw : 0<w) (hW : w≤n)
    (D : Directory) (f : SparseExterior.Field) (size : f.width+f.tail.length≤E)
    (order : SparseExterior.Ordered f.width 0 f.spans) (positive : ∀ z ∈ f.spans, 0<z.bits.length)
    (static : D.StaticBounds A M) (compact : D.CompactFields p (4*(M+E+1)^3))
    (records : D.records.length≤4*(M+E+1)^3) (reports : D.reportedCounts.length≤4*(M+E+1)^3)
    (mass : Packet.storedMass D≤A*(M+1)^2) (raw : Packet.RawFields D p U) (digits : U.size+1≤B*(logWidth r n+1)^j)
    (shapes : ∀ row ∈ D.records, (Packet.record row).length≤H)
    (tables : ∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T)
    (counts : ∀ bs ∈ D.reportedCounts, bs.length≤R*(logWidth r n+1)^k) :
    f.bytes.length ≤ scratchWindow n ∧ (Packet.input D p f.bytes).length ≤ scratchWindow n ∧
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ burstWindow n :=
  windows_of_packet D f hn hw hW (receipt M E w p U hM hE hw hW D f size order positive static compact
    records reports mass raw digits shapes tables counts).1

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalOwnedReportSlots

/-! # Inverting the actual stable owner directory of unary reports

An owned cell's bundle rows are the stable filter of original source ordinals
by the final cell. Within a source the native ordinal is the original sidecar
position followed by the copy index. Inverting both tables gives exactly the
routed original slots owned by the chosen team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BundleDirectory
open scoped Classical

variable {l : ReportLayout} {N C copies : ℕ} {Team Slots : Type*} (cs : List (ReportCell l))
    (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c = t})
    (bundle : Fin N → ReportBundle)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (sourceRows owner (cells i).val.val).map bundle)

/-- Physical cell row and local original bundle row. -/
abbrev OwnedBundle {l : ReportLayout} (cs : List (ReportCell l)) :=
  (i : Fin cs.length) × Fin cs[i].bundles.length

/-- The exact stable source-filter lookup, including repeated header or sidecar payloads. -/
noncomputable def ownedBundleEquiv : OwnedBundle cs ≃ {r : Fin N // team (owner r) = t} := by
  let localOrd (i : Fin cs.length) : Fin cs[i].bundles.length ≃ {r : Fin N // owner r = (cells i).val} :=
    (finCongr (by rw [grouped i,List.length_map])).trans
      (((List.nodup_finRange N).filter _).getEquiv (sourceRows owner (cells i).val.val) |>.trans
        (Equiv.subtypeEquivRight fun r => mem_sourceRows.trans Fin.ext_iff.symm))
  exact (Equiv.sigmaCongrRight localOrd).trans
    ((Equiv.sigmaCongrLeft (β := fun c : {c : Fin C // team c = t} => {r : Fin N // owner r = c.val}) cells).trans
      (Equiv.sigmaSubtypeFiberEquivSubtype owner (fun _ => Iff.rfl)))

/-- The typed report data at a stable bundle row are the original source data of
that precise ordinal, even when different origins have identical headers. -/
theorem ownedBundleEquiv_read (r : OwnedBundle cs) :
    cs[r.1].bundles[r.2] = bundle ((ownedBundleEquiv cs owner team t cells bundle grouped r).val) := by
  let i := r.1
  let j := r.2
  let src := sourceRows owner (cells i).val.val
  have len : cs[i].bundles.length = src.length := (congrArg List.length (grouped i)).trans (List.length_map ..)
  have fit : j.val < src.length := j.isLt.trans_le len.le
  change cs[i].bundles[j.val] = bundle (src[j.val]'fit)
  have eq := congrArg (fun xs : List ReportBundle => xs[j.val]?) (grouped i)
  change cs[i].bundles[j.val]? = (src.map bundle)[j.val]? at eq
  have hl : cs[i].bundles[j.val]? = some cs[i].bundles[j.val] := List.getElem?_eq_getElem j.isLt
  have hr : src[j.val]? = some src[j.val] := List.getElem?_eq_getElem fit
  rw [hl,List.getElem?_map,hr] at eq
  exact Option.some.inj eq


variable (slotRow : Slots → Fin N)

private def slotsBySource :
    (Σ r : {r : Fin N // team (owner r) = t}, Fin copies × {v : Slots // slotRow v = r.val}) ≃
      (Fin copies × {v : Slots // team (owner (slotRow v)) = t}) where
  toFun u := ⟨u.2.1,⟨u.2.2.val,(congrArg (team ∘ owner) u.2.2.property).trans u.1.property⟩⟩
  invFun u := ⟨⟨slotRow u.2.val,u.2.property⟩,u.1,⟨u.2.val,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨r,hr⟩,c,⟨v,hv⟩⟩
    change slotRow v = r at hv
    subst r
    rfl
  right_inv := fun _ => rfl

/-- Invert the actual stable per-team cell rows, the original one-copy sidecar
and the row-major copy offset. The two small hypotheses concern only the original
bundle header and one-copy source list. -/
noncomputable def ownedUseEquiv
    (clone : ∀ r, (bundle r).header.copies = copies)
    (mark : ∀ r, Fin (bundle r).positions.length ≃ {v : Slots // slotRow v = r}) :
    UseOccurrence cs ≃ (Fin copies × {v : Slots // team (owner (slotRow v)) = t}) := by
  let row := ownedBundleEquiv cs owner team t cells bundle grouped
  let pos (r : OwnedBundle cs) : Fin cs[r.1].bundles[r.2].useCount ≃
      Fin copies × {v : Slots // slotRow v = (row r).val} := by
    let b := cs[r.1].bundles[r.2]
    have matchRow : b = bundle (row r).val := ownedBundleEquiv_read cs owner team t cells bundle grouped r
    have c : b.header.copies = copies := (congrArg (fun z : ReportBundle => z.header.copies) matchRow).trans (clone _)
    let p := (finCongr (congrArg (fun z : ReportBundle => z.positions.length) matchRow)).trans (mark _)
    exact finProdFinEquiv.symm.trans ((p.prodCongr (finCongr c)).trans (Equiv.prodComm _ _))
  exact ((Equiv.sigmaAssoc _).symm.trans (Equiv.sigmaCongrRight pos)).trans
    ((Equiv.sigmaCongrLeft (β := fun r : {r : Fin N // team (owner r) = t} =>
      Fin copies × {v : Slots // slotRow v = r.val}) row).trans (slotsBySource owner team t slotRow))

include cells grouped in
/-- The native writer's actual sparse-copy charge is bounded by all original power
slots over all copies, and equals precisely this team's owned subset. -/
theorem ownedUseCount [Fintype Slots] (clone : ∀ r, (bundle r).header.copies = copies)
    (mark : ∀ r, Fin (bundle r).positions.length ≃ {v : Slots // slotRow v = r}) :
    (∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount) =
      copies * Fintype.card {v : Slots // team (owner (slotRow v)) = t} := by
  rw [← occurrence_card cs,Fintype.card_congr (ownedUseEquiv cs owner team t cells bundle grouped slotRow clone mark),
    Fintype.card_prod,Fintype.card_fin]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryRoutingFrame

/-! # Routing and delivery operands after the native signed pack-history prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open Packing RoutingOutputs DiagonalResidueRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0290 (PinClear.read)

variable {w d : ℕ} (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket w d)
local notation "B" => arena.operands team slot p
variable {f : BroadcastFrame} {A : AdviceLayout}
variable {bits : List Bool} {bank : Bank w} {saved after : Memory w}

/-- The actual ordinary and extended frame words survive every returning guessed pin
and profile evaluation. The needed address separation follows from the allocated arena. -/
theorem resident_frames {F : Pins.ProcessorFields (arena.operands team slot p).layout} {pub : Arg → Word w} (guess : ℕ → Bool) (base : (pub 0).val = arena.frame)
    (boot : JointHeader.BootHeaderState F f A p pub bits bank saved)
    (resident : ∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) :
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
      (∀ i : Fin 81, after ((pub 0).val+31+i.val) = p.extension i) := by
  have clear := (arena_pin_clear arena team slot p).2.1
  have past : arena.frame+112 ≤ arena.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  have keep (i : ℕ) (hi : i < 112) : after ((pub 0).val+i) = saved ((pub 0).val+i) := by
    rw [base]
    exact (resident _ ((Nat.add_lt_add_left hi _).trans_le past)).trans (PinClear.read clear guess saved i hi)
  refine ⟨fun i => (keep i.val (by have := i.isLt; omega)).trans (boot.core i),fun i => ?_⟩
  simpa only [Nat.add_assoc] using (keep (31+i.val) (by have := i.isLt; omega)).trans
    (by simpa only [Nat.add_assoc] using boot.extension i)

/-- Install the actual delivery directory parameters in the five unclaimed extension
fields read by the directory setup. The code uses one plus the last of these fields. -/
def directoryFields (old : Fin 81 → Word w) (D : Directory.Layout) (i : Fin 81) : Word w :=
  match i.val+31 with
  | 66 => word w D.entries
  | 67 => word w D.sites
  | 68 => word w D.block
  | 69 => word w D.description
  | 70 => word w (D.fields-1)
  | _ => old i

/-- Exact routing operands and all unrelated extension values after the signed prefix. -/
structure RoutingFrame (head origin edges cells entries live : ℕ) (old : Fin 81 → Word w) (mem : Memory w) : Prop where
  header : Header head origin edges cells entries (readings mem)
  control : readings mem (head+92) = controlsBase origin edges cells entries live
  other (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
    mem (head+31+i.val) = old i

/-- Recover the routing and secondary control pointers from the 112 returned words
of either native bootstrap. The seven-word delivery reserve may precede the geometry. -/
theorem routing_frame_of_words (ops : PacketOperands) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin edges cells entries live fresh reserve gates outputs width off ell : ℕ) (after : Memory w)
    (room : controlsBase origin edges cells entries live < 2^w) :
    let args := core other origin edges cells
    let pub := ops.bank args
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    (∀ i : Fin 81, after ((pub 0).val+31+i.val) =
      Allocation.fields (controlsExtension old origin edges cells entries live) fresh reserve gates outputs width off ell i) →
    RoutingFrame (pub 0).val origin edges cells entries live old after := by
  intro args pub ordinary extended
  have c1 := (ordinary 6).trans (ops.bank_passthrough args 7 (by decide) (by decide))
  have c2 := (ordinary 7).trans (ops.bank_passthrough args 8 (by decide) (by decide))
  have c3 := (ordinary 11).trans (ops.bank_passthrough args 12 (by decide) (by decide))
  have ext (i : Fin 81) (skip : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
      after ((pub 0).val+(31+i.val)) = controlsExtension old origin edges cells entries live i := by
    rw [← Nat.add_assoc,extended,Allocation.fields_other _ _ _ _ _ _ _ _ i skip]
  have numeric := room
  dsimp [controlsBase,bases] at numeric
  constructor
  · constructor
    · exact (congrArg Fin.val c1).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c2).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c3).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val (ext 33 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 34 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 56 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
  · exact (congrArg Fin.val (ext 61 (by decide))).trans (word_val _ _ room)
  · intro i skip
    have geo : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    have ctl : i.val+31 ≠ 92 := fun eq => skip (by simp [eq])
    have routing : i.val+31 ∉ [64,65,87] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    rw [Nat.add_assoc,ext i geo,controlsExtension_other _ _ _ _ _ _ _ ctl,extension_other _ _ _ _ _ _ routing]

/-- The routing pointers in the real public bank and selected reader extension feed
the original, live and end-offset tables through the complete signed native prefix.
No physical frame slot needs to be supplied separately at its end. -/
theorem routing_header {F : Pins.ProcessorFields (arena.operands team slot p).layout} (other : Arg → Word w) (old : Fin 81 → Word w) (origin edges cells entries live : ℕ)
    (reserve gates outputs width off ell : ℕ) (guess : ℕ → Bool) (fits : (B).Fits w)
    (room : controlsBase origin edges cells entries live < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension old origin edges cells entries live)
      fresh reserve gates outputs width off ell) :
    let args := core other origin edges cells
    let pub := (B).bank args
    JointHeader.BootHeaderState F f A p pub bits bank saved →
    (∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) →
    RoutingFrame arena.frame origin edges cells entries live old after := by
  intro args pub boot resident
  have base : (pub 0).val = arena.frame := (B).frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames arena team slot p guess base boot resident
  rw [packed] at extended
  exact base ▸ routing_frame_of_words (B) other old origin edges cells entries live fresh reserve gates outputs width off ell
    after room ordinary extended

/-- The five scalar fields read by the public delivery directory at startup. -/
structure DirectoryHeader (D : Directory.Layout) (head : ℕ) (mem : Memory w) : Prop where
  entries : readings mem (head+66) = D.entries
  sites : readings mem (head+67) = D.sites
  block : readings mem (head+68) = D.block
  description : readings mem (head+69) = D.description
  fields : readings mem (head+70) = D.fields-1

/-- With the directory's length-only operands in the chosen extension, the real routing
header also supplies all five actual delivery dimensions. -/
theorem routing_directory {head origin edges cells live : ℕ} (old : Fin 81 → Word w) (D : Directory.Layout)
    (h : RoutingFrame head origin edges cells D.entries live (directoryFields old D) after)
    (room : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w) :
    Header head origin edges cells D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D head after := by
  have atWord (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
      (after (head+(31+i.val))).val = (directoryFields old D i).val := by
    simpa only [Nat.add_assoc] using congrArg Fin.val (h.other i free)
  refine ⟨h.header,h.control,?_,?_,?_,?_,?_⟩
  · exact (atWord 35 (by decide)).trans (word_val _ _ room.1)
  · exact (atWord 36 (by decide)).trans (word_val _ _ room.2.1)
  · exact (atWord 37 (by decide)).trans (word_val _ _ room.2.2.1)
  · exact (atWord 38 (by decide)).trans (word_val _ _ room.2.2.2.1)
  · exact (atWord 39 (by decide)).trans (word_val _ _ room.2.2.2.2)

/-- Populate the true ordinary routing operands in each team's signed site data before
the chosen reader replaces its packet-owned fields. -/
def routingSites {R r reg a : ℕ} (S : SiteData R r reg 32 w a) (origin edges cells : ℕ) :
    SiteData R r reg 32 w a :=
  {S with publicWords := fun u => core (S.publicWords u) origin edges cells}

/-- The postcondition exposed by every genuine returning chosen profile path. -/
def BootResidence {k : ℕ} {F : Pins.ProcessorFields (arena.operands team slot p).layout}
    (f : BroadcastFrame) (A : AdviceLayout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bits : List Bool) (initial : Memory w) (bank : Bank w) (guess : Fin k → Bool) (after : Memory w) : Prop :=
  ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
    JointHeader.BootHeaderState F f A p pub bits z saved ∧
    ∀ j < arena.next, after j = Pins.preparedMemory (arena.operands team slot p).layout
      (Pins.extendGuess guess) saved (arena.operands team slot p).layout.count j

/-- Attach the physical routing and directory frame to every returning path while
retaining its pin-specific low-memory assertion, sign, cost, and geometry outputs. -/
theorem ProfilePaths.with_routing_directory {k o time dest : ℕ} {mac : TeamOpcode.Macros w 8}
    {F : Pins.ProcessorFields (arena.operands team slot p).layout} {initial : Memory w} {body : Code}
    {words : Fin o → ℕ} {ok : Prop} (other : Arg → Word w) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells live reserve gates outputs width off ell : ℕ)
    (fits : (B).Fits w) (room : controlsBase origin edges cells D.entries live < 2^w)
    (directoryRoom : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension (directoryFields old D) origin edges cells D.entries live)
      fresh reserve gates outputs width off ell) :
    let pub := (B).bank (core other origin edges cells)
    let source := BootResidence (F := F) (k := k) arena team slot p f A pub mac bits initial bank
    ProfilePaths body k pub mac bank initial ok time dest words source →
    ProfilePaths body k pub mac bank initial ok time dest words (fun guess m => source guess m ∧
      Header arena.frame origin edges cells D.entries (readings m) ∧
      readings m (arena.frame+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D arena.frame m) := by
  intro pub source paths
  apply paths.map_memory
  intro guess mem path
  have original := path
  obtain ⟨trace,z,saved,_,post,resident⟩ := path
  have h := routing_header arena team slot p other (directoryFields old D) origin edges cells D.entries live
    reserve gates outputs width off ell (Pins.extendGuess guess) fits room packed post resident
  exact ⟨original,routing_directory old D h directoryRoom⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryRoutingControls

/-! # The profile evaluator publishes the real routing image and secondary controls

The emitter uses the sewn state pins and the two shared constant wires. The cable, slot
and owned-cell arrays precede the 28 control words. Neither their literal values nor
addresses derived from the final gate count alter the length of the native program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport
open BinPackingGames.Foundations.Complexity.CookLevin
openGroupedPrivate OAI.Computability.VPVNP.VerifierMachineSplice (spliceCore)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0351 (compile_gates subst_gates prepend_gates)

variable {X Y V S Z : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype S] [Fintype Z]
variable {s m n c d k w W j a o active reserve : ℕ}
variable (F : CellAddressCircuit.Fields s m n c d k w (S ⊕ Bool)) (hk : k ≤ w)
variable (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o w))

/-- Complete terminal word array over the real selected history pins. -/
noncomputable def controlEmitter (source : VerifierNetwork.Frame Z S) (controls : Fin 28 → Fin (2^w)) :=
  (routingEmitter F hk old ports (withPrivateViews F old (withControls controls rest))).subst (withSewnFields source)

/-- The actual profile decoder's output words supply all the sparse rows and the same
addressed secondary control vector, including the local report buffer capacity at slot 8. -/
theorem profile_controls (source : VerifierNetwork.Frame Z S) (controls : Fin 28 → Fin (2^w)) (input : Z → Bool)
    (origin : ℕ) (mem : Memory W) (width : w ≤ W)
    (out : ∀ i, readings mem (origin+i.val) = value (fun b => (controlEmitter F hk old ports rest source controls).eval input (i,b))) :
    let y := (withSewnFields source).eval input
    Image F old ports y origin (readings mem) ∧
    (∀ i : Fin ((c+(j+c))+(28+o)), mem (origin+m*3+RoutingOutputs.count m c j a+i.val) =
      DiagonalResidueRAM.word W (value fun b => (withPrivateViews F old (withControls controls rest)).eval y (.inl (i,b)))) ∧
    ∀ i : Fin 28, readings mem (controlsBase origin m c j a+i.val) = (controls i).val := by
  intro y
  have raw (i : Fin (m*3+(RoutingOutputs.count m c j a+((c+(j+c))+(28+o))))) : mem (origin+i.val) =
      DiagonalResidueRAM.word W (value fun b => (full F hk old ports (withPrivateViews F old (withControls controls rest))).eval y (.inl (i,b))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width))]
    simpa only [controlEmitter,routingEmitter,Frame.subst_eval,Frame.select_eval,y,readings] using out i
  obtain ⟨image,fields⟩ := of_packed_words F hk width old ports _ y origin mem raw
  exact ⟨image,fields,controls_at F source input old controls rest origin mem width fields⟩

/-- Choosing the actual secondary control addresses after computing the program size on
a dummy vector is exact, even after the zero-padding test and original history guard. -/
theorem geometryTable_size_controls (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit))
    (order : Y ≃ Fin active) (fit : active ≤ reserve) (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) S)
    (x : X → Bool) (left right : Fin 28 → Fin (2^w)) :
    (geometryTable history order fit (controlEmitter F hk old ports rest source left) x).size =
      (geometryTable history order fit (controlEmitter F hk old ports rest source right) x).size := by
  have same : (controlEmitter F hk old ports rest source left).core.fragment.gates =
      (controlEmitter F hk old ports rest source right).core.fragment.gates := by
    apply subst_gates
    change (full F hk old ports (withPrivateViews F old (withControls left rest))).core.fragment.gates =
      (full F hk old ports (withPrivateViews F old (withControls right rest))).core.fragment.gates
    apply prepend_gates
    apply prepend_gates
    apply prepend_gates
    rfl
  apply compile_gates
  apply subst_gates
  simp only [Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,Frame.subst,
    spliceCore,CircuitBatch.Fragment.append,Frame.initial,CircuitBatch.Frame.initial,CircuitBatch.Fragment.empty,
    List.map_nil,List.append_nil,same]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
