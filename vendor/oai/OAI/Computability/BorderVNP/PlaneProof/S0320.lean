module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0278
public import OAI.Computability.BorderVNP.PlaneProof.S0258
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0167
public import OAI.Computability.BorderVNP.PlaneProof.S0275
public import OAI.Computability.BorderVNP.PlaneProof.S0289
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0122
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0106
public import OAI.Computability.BorderVNP.PlaneProof.S0236
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0260
public import OAI.Computability.BorderVNP.PlaneProof.S0255

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPrivateCompilePhysical

/-! # Resource bound for the real sparse private packet compiler

The coefficients and binary-width exponent depend on the fixed table alphabet
and public record formats. The expanded-load exponent is at most 63 for every
compiled cell. This theorem bounds the finite program that actually receives
the original typed packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPrivate

set_option maxHeartbeats 1200000

open CellSparse
open CellSparse.Packet.Emit

private theorem enlarge {x C W W' L a b d e : ℕ} (h : x ≤ C*W^a*L^b)
    (hW : W ≤ W') (hp : 1 ≤ W') (hL : 1 ≤ L) (ha : a ≤ d) (hb : b ≤ e) :
    x ≤ C*(W'^d*L^e) := by
  rw [← Nat.mul_assoc]
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hW a).trans
    (Nat.pow_le_pow_right hp ha))) (Nat.pow_le_pow_right hL hb))

/-- Uniform true-clock bound for original typed data, including all four
data-dependent passes, binary packet decoding, and clean transfers. Large
global identifiers are charged by their bit length. -/
theorem translateClock_physical (A T B j G g H R k : ℕ) :
    ∃ K e : ℕ, 0 < K ∧ 0 < e ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      1 ≤ L → D.StaticBounds A M → Packet.storedMass D ≤ A*(M+1)^2 →
      Packet.RawFields D p U → U.size+1 ≤ B*L^j →
      D.CompactFields p V → V.size+1 ≤ G*L^g →
      (∀ r ∈ D.records, (Packet.record r).length ≤ H) →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      translateClock D p ≤ K*(M+E+1)^63*L^e := by
  obtain ⟨C,hC⟩ := translateClock_of_degree 63 (by decide)
  obtain ⟨Cp,hp⟩ := Packet.compiler_input_sizes A B j
  obtain ⟨Cw,jw,_,_,hw⟩ := getRecordGuards_meter_of_width A B j H
  obtain ⟨Cf,jf,_,_,hf⟩ := factorSweep_meter_width A T B j
  obtain ⟨Cr,jr,_,_,hr⟩ := rangeSweep_meter_width A T B j
  obtain ⟨Ct,jt,_,_,ht⟩ := subtotalGuards_meter_static_width A T B j G g R k
  let J := jw+jf+jr+jt+j+1
  let coeff := Cw+Cf+Cr+Ct+Cp
  refine ⟨(C+1)*(coeff+1)^2,J+J+2,by positivity,by omega,?_⟩
  intro D p M E U V L hL hstatic hstore hraw hu hcompact hv hrecords hfactors hreports
  let W := M+E+1
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hm : M+1 ≤ W := by dsimp [W]; omega
  let T₀ := W^63*L^J
  have w : getRecordGuards.meter D ≤ Cw*T₀ :=
    enlarge (hw D p M E U L hstatic hstore hraw hL hu hrecords) (le_refl _) hW hL (by decide) (by dsimp [J]; omega)
  have f : factorSweep.meter D ≤ Cf*T₀ :=
    enlarge (hf D p M U L hL hstatic hstore hraw hu hfactors) hm hW hL (by decide) (by dsimp [J]; omega)
  have r : rangeSweep.meter D ≤ Cr*T₀ :=
    enlarge (hr D p M U L hL hstatic hstore hraw hu hfactors) hm hW hL (by decide) (by dsimp [J]; omega)
  have t : (subtotalGuardsStmt (ExactQuantumFactoring.BitStackProgram.Procedure.identity Packet.Typed.directory)).meter D ≤ Ct*T₀ :=
    enlarge (ht D p M E U V L hstatic hstore hraw hcompact hL hu hv hfactors hreports) (le_refl _)
      hW hL (le_refl _) (by dsimp [J]; omega)
  have hpass : passMeters D ≤ coeff*W^63*L^J := calc
    _ ≤ Cw*T₀+Cf*T₀+Cr*T₀+Ct*T₀ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add w f) r) t
    _ = (Cw+Cf+Cr+Ct)*T₀ := by simp only [Nat.add_mul]
    _ ≤ coeff*T₀ := Nat.mul_le_mul_right _ (by dsimp [coeff]; omega)
    _ = _ := (Nat.mul_assoc ..).symm
  have hb : (Packet.bits D p).length ≤ coeff*W^2*L^J :=
    (hp D p M E U L hL hstatic hstore hraw hu).1.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (show Cp ≤ coeff by dsimp [coeff]; omega))
      (Nat.pow_le_pow_right hL (by dsimp [J]; omega)))
  exact (hC D p coeff W L J hW hL hpass hb).trans (by gcongr; omega)

end CellPrivate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderInstallGeometry

/-! # Installing the cube header after the actual public geometry program

Geometry preserves the primary scalar fields and ends before the secondary
header reservation. The native initializer writes the actual thirteen words
and supplies the exact frame read by the dynamic declaration decoder.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM PackedHistoryCircuit TeamContraction.ProcessorSlots

/-- Decoder layout read from the static cube header and the copied common broadcast. -/
def Inputs.decoder (l : Inputs) (broadcast : ℕ) : HeaderDecode.Layout :=
  ⟨l.header,broadcast+1+l.profile,l.d,l.a,Nat.clog 2 l.a,Nat.clog 2 (l.cap+1),l.cap,
    l.header+13+l.entries,l.header+13+2*l.entries⟩

/-- All addressed frame words for dynamic decoding after static installation.
The grouping coordinate still occupies the initial zero field. -/
theorem Inputs.decoder_at (l : Inputs) (n bits broadcast : ℕ) (p : Arg → ℕ) (mem : ℕ → ℕ)
    (load : l.Loaded p mem) (start : frameField p mem 25 = broadcast)
    (separate : p 0 + 112 ≤ l.header) :
    HeaderDecode.AtFrame (l.decoder broadcast) p (l.image n bits mem) := by
  have frame (k : ℕ) (hk : k < 112) :
      frameField p (l.image n bits mem) k = frameField p mem k := by
    simp [frameField,Inputs.image,show ¬(l.header ≤ p 0+k ∧ p 0+k < l.header+13) by omega]
  have cell (k : ℕ) (hk : k < 13) :
      l.image n bits mem (l.header+k) = l.value n bits k := by
    simp [Inputs.image,hk]
  exact ⟨(frame 63 (by decide)).trans load.header,(frame 59 (by decide)).trans load.d,
    by change frameField p (l.image n bits mem) 25 + 1 + l.image n bits mem (l.header+9) = broadcast+1+l.profile
       rw [frame 25 (by decide),start,cell 9 (by decide)]; rfl,
    cell 1 (by decide),cell 2 (by decide),cell 3 (by decide),cell 4 (by decide),
    cell 10 (by decide),cell 11 (by decide),cell 12 (by decide)⟩

/-- The static initializer follows any real accepted geometry execution. Its
inputs come from the original pinned extension, which the execution preserves.
The resulting memory is the exact header image and satisfies the native
decoder's addressed input contract. -/
theorem install_after_geometry {w D o : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {rp : ReferencePacket w D}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bits : List Bool}
    {original result : Memory w} {r after : Bank w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)}
    (inputs : ProfileOperands P f A rp pub bits original)
    (geometry : GeometryReturn pub mac r original fresh dest clock out trace after result)
    (old : Fin 81 → Word w) (profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : rp.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    (frameRoom : (pub 0).val+112 ≤ fresh) (profileFit : profile < 2^w) (blockFit : h*b < 2^w)
    (selectorBits : ℕ) :
    let l := geometryInputs fresh profile gates outputs width w d n blocks b h s
    l.Fits w n selectorBits (pub 0).val →
      BoundedRun pub mac (install n selectorBits) after result (l.cost n selectorBits) (fun z =>
        z.mem = l.image n selectorBits (readings result) ∧
        HeaderDecode.AtFrame (l.decoder f.dst) (readings pub) z.mem) := by
  intro l fit
  have installed (j : Fin 81) : result ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j :=
    (geometry.preserved _ (by have := j.isLt; omega)).trans ((inputs.extension j).trans (congrFun pins j))
  obtain ⟨loaded,_⟩ := resident_inputs pub result old fresh profile gates outputs width off ell d n blocks b h s
    installed fit profileFit blockFit
  have start : frameField (readings pub) (readings result) 25 = f.dst :=
    (congrArg Fin.val (geometry.preserved ((pub 0).val+25) (by omega))).trans inputs.frame.broadcast.2.2.2.2.2.2
  have apart : (pub 0).val+112 ≤ l.header := by
    dsimp [l,geometryInputs,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,
      GeometryAdvice.Allocation.dense,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]
    omega
  apply (install_run pub mac after result l loaded fit).mono le_rfl
  intro z hz
  exact ⟨hz,hz ▸ l.decoder_at n selectorBits f.dst (readings pub) (readings result) loaded start apart⟩

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskPackets

/-! # Typed packet rows from sorted descriptor markers and external bit banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellPacketGeometry
open scoped Classical

variable {Site : Type} (l : Layout) (mem : ℕ → ℕ) (p : ℕ → CellPacket.Placed Site)

/-- The current placed cell with the actual runtime addresses used by the task builder.
The public compact rows and original private box sources retain the geometry sort's order. -/
def Layout.atCell (c : ℕ) : CellPacket.Placed Site :=
  { p c with
    descriptorBase := l.sorted+mem (l.sorted+l.padded+c)+1
    externalBase := mem (l.banks+2*c+1)
    scratchBase := l.scratch+l.scratchStride*c
    burstBase := l.bursts+l.burstStride*c }

/-- The seven-word initializer task of one compact local row. -/
noncomputable def Layout.task (j : ℕ) : TypedBatch.Task :=
  let c := globalCell l mem j
  ⟨(l.atCell mem p c).task,l.call c⟩

/-- The returned sorted interval contains exactly the three words per placed chunk.
The supplied bit extent is the canonical wire extent plus the actual use/count tail. -/
structure Layout.Contents : Prop where
  /-- Stable marker order also holds for a cell with an empty section. -/
  order : ∀ c < l.cells, mem (l.sorted+l.padded+c) < mem (l.sorted+l.padded+(l.stops+c))
  /-- The exact true descriptor section length. -/
  chunks : ∀ c < l.cells, mem (l.sorted+l.padded+(l.stops+c))-mem (l.sorted+l.padded+c)-1 =
    3*(p c).task.chunks.length
  /-- The actual contiguous supplied bank, with its optional real tail and no reserved gap bits. -/
  external : ∀ c < l.cells, mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length

/-- The real inverse-sort section range supplies the chunk count used by the task builder. -/
theorem Layout.Contents.from_sections {b : ℕ} (pad : l.padded=2^b)
    (lo hi : Fin l.cells → Fin (2^b)) (ls : ∀ c, (lo c).val=c.val) (hs : ∀ c, (hi c).val=l.stops+c.val)
    (rank : ∀ c, mem (l.sorted+(2^b+(lo c).val)) < mem (l.sorted+(2^b+(hi c).val)))
    (span : ∀ c, (sectionRange mem l.sorted (lo c) (hi c)).2=3*(p c.val).task.chunks.length)
    (external : ∀ c < l.cells, mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length) :
    l.Contents mem p := by
  refine ⟨fun c hc => ?_,fun c hc => ?_,external⟩
  · simpa [ls,hs,pad,Nat.add_assoc] using rank ⟨c,hc⟩
  · simpa [sectionRange,ls,hs,pad,Nat.add_assoc] using span ⟨c,hc⟩

/-- Seven natural operand words of a typed task row in its native ABI order. -/
def parameters (t : TypedBatch.Task) : List ℕ :=
  [t.cell.descriptorBase,t.cell.descriptorBase+3*t.cell.chunks.length,t.cell.externalBase,t.cell.external.length,
    t.cell.scratchBase,t.cell.burstBase,t.callRow]

private theorem row_parameters (ok : l.Contents mem p) {c : ℕ} (hc : c < l.cells) :
    l.row mem c = parameters ⟨(l.atCell mem p c).task,l.call c⟩ := by
  have span := ok.chunks c hc
  have ord := ok.order c hc
  have ext := ok.external c hc
  have stop : l.sorted+mem (l.sorted+l.padded+(l.stops+c)) =
      l.sorted+mem (l.sorted+l.padded+c)+1+3*(p c).task.chunks.length := by omega
  simp only [Layout.row,parameters,Layout.atCell,CellPacket.Placed.task,stop,ext]
  rfl

/-- Every scalar frame input preceding the published task count survives the producer. -/
theorem Layout.published_field {w : ℕ} (room : l.Room mem w) {k : ℕ} (hn : k ≠ 90)
    (hc : k < 112) : l.published mem (l.frame+k)=mem (l.frame+k) := by
  rw [Layout.published,Function.update_of_ne (by omega : l.frame+k ≠ l.frame+90)]
  apply l.image_outside mem _ le_rfl
  have := room.outputs
  rintro (ha|⟨c,_,ha⟩|ha)
  · omega
  · unfold Layout.call at ha; omega
  · omega

/-- The owner in each global call row is the actual loaded placement owner. -/
theorem Layout.published_owner {w : ℕ} (room : l.Room mem w) {c : ℕ} (hc : c < l.cells) :
    l.published mem (l.call c)=l.owner mem c := by
  have := room.outputs.1
  rw [Layout.published,Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.frame+90)]
  exact l.image_owner mem room hc le_rfl

/-- Any actual typed initializer with these seven scalar fields receives the emitted row. -/
theorem stored_parameters {w : ℕ} (room : l.Room mem w) (after : Memory w)
    (hafter : readings after=l.published mem) {j : ℕ} (hj : j < l.before mem l.cells)
    (t : TypedBatch.Task) (hs : l.row mem (globalCell l mem j)=parameters t) :
    t.Stored after l.tasks j := by
  let c := globalCell l mem j
  obtain ⟨hc,ho,hj'⟩ := global_spec l mem hj
  have fields (b : Fin 7) :
      readings after (l.tasks+7*j+b.val) = (parameters t)[b.val]'(by exact b.isLt) := by
    have hword := l.image_word mem room hc le_rfl ho b
    have ha : l.tasks+7*j+b.val ≠ l.frame+90 := by have := room.outputs.2; omega
    rw [hafter,Layout.published,Function.update_of_ne ha,← hj']
    rw [hword]
    exact List.getElem_of_eq hs (by exact b.isLt)
  have a := fields 0
  have b := fields 1
  have c := fields 2
  have d := fields 3
  have e := fields 4
  have f := fields 5
  have g := fields 6
  simp (config := {decide:=true}) only [Fin.val_zero,Nat.add_zero,parameters,readings,List.getElem_cons_zero] at a
  exact ⟨a,b,c,d,e,f,g⟩

/-- Every word of a genuine placed typed row was stored by the native producer. -/
theorem stored {w : ℕ} (room : l.Room mem w) (ok : l.Contents mem p) (after : Memory w)
    (hafter : readings after=l.published mem) {j : ℕ} (hj : j < l.before mem l.cells) :
    (l.task mem p j).Stored after l.tasks j :=
  stored_parameters l mem room after hafter hj _ (row_parameters l mem p ok (global_spec l mem hj).1)

/-- The three global dispatch fields are preserved after building the compact local tasks. -/
theorem dispatch_frame {w : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hp : (pub 0).val=l.frame) (fields : l.Fields mem) (room : l.Room mem w)
    (hafter : readings after=l.published mem) :
    CellDispatch.Frame.ofMemory pub after = ⟨l.team,l.calls,l.cells⟩ := by
  have keep (k : ℕ) (hk : k < 90) : readings after (l.frame+k)=mem (l.frame+k) := by
    rw [hafter,l.published_field mem room (by omega) (by omega)]
  unfold CellDispatch.Frame.ofMemory
  rw [hp]
  congr 1
  · simpa only [readings,Nat.add_zero] using (keep 0 (by decide)).trans fields.outer.1
  · exact (keep 14 (by decide)).trans fields.outer.2.2.1
  · exact (keep 15 (by decide)).trans fields.outer.2.2.2.1

/-- The owner-indexed dispatch condition is discharged for all globally owned cells by
the true row-to-cell bijection. Only the numeric burst cap remains as a parameter. -/
theorem placedRows {w n : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hp : (pub 0).val=l.frame) (fields : l.Fields mem) (room : l.Room mem w)
    (hafter : readings after=l.published mem)
    (cap : ∀ j < l.before mem l.cells, ((l.task mem p j).cell.burst w).length ≤ TeamScales.width n (1/2)) :
    TypedBatch.PlacedRows pub after (l.task mem p) (l.before mem l.cells) n
      (fun c => TypedBatch.cellInput (l.atCell mem p c)) := by
  apply TypedBatch.PlacedRows.of_placed (l.atCell mem p) _ cap
  rw [dispatch_frame l mem pub after hp fields room hafter]
  intro c hc own
  have ha : (CellDispatch.Frame.mk l.team l.calls l.cells).address c=l.call c := by
    simp [CellDispatch.Frame.address,Layout.call,Nat.add_comm,Nat.mul_comm]
  change readings after ((CellDispatch.Frame.mk l.team l.calls l.cells).address c)=l.team at own
  rw [ha,hafter,l.published_owner mem room hc] at own
  refine ⟨l.before mem c,l.before_strict mem hc own,?_⟩
  simp only [Layout.task,global_at l mem hc own,ha,and_self]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleDirectoryImage

/-! # The marker-free six-word bundle table and the two-word cell ranges -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open BottomReports
open BottomReports.Writer (write write_read write_outside)
open RoutingISA.CellPacket

/-- Six consecutive words per site header in the source order of this cell. -/
def cellWords (g : ℕ → List BundleHeader) (c : ℕ) := (g c).flatMap BundleHeader.words

/-- The true sequence of physical writes up to but excluding cell i. -/
def Layout.image (l : Layout) (g : ℕ → List BundleHeader) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | i+1 =>
    let j := «prefix» g i
    let d := write (l.image g m i) (l.output+6*j) (cellWords g i)
    write d (l.ranges+2*i) [j,«prefix» g (i+1)]

/-- No address outside the two completed output prefixes was changed. -/
theorem Layout.image_outside (l : Layout) (g : ℕ → List BundleHeader) (m : ℕ → ℕ)
    (n j : ℕ) (hr : j < l.ranges ∨ l.ranges+2*n ≤ j)
    (hd : j < l.output ∨ l.output+6*«prefix» g n ≤ j) : l.image g m n j = m j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl : (cellWords g n).length = 6*(g n).length := fields_length _
    simp only [prefix_succ,Nat.mul_add] at hd
    rw [image,write_outside _ _ _ _ (by simp; omega),write_outside _ _ _ _ (by rw [hl]; omega)]
    exact ih (by omega) (by omega)

/-- Address separation for a single word of an entire protected allocation. -/
theorem apart_word {a len b size j : ℕ} (ha : apart a len b size)
    (hb : b ≤ j) (hj : j < b+size) : j < a ∨ a+len ≤ j := by
  rcases ha with h | h <;> omega

/-- Both ranges and every six-word record are contiguous and stable in the actual image. -/
theorem Layout.image_cell (l : Layout) (g : ℕ → List BundleHeader) (m : ℕ → ℕ)
    (total : «prefix» g l.cells = l.bundles)
    (sep : apart l.ranges (2*l.cells) l.output (6*l.bundles)) (n : ℕ) (hn : n ≤ l.cells)
    (c : ℕ) (hc : c < n) :
    WordsAt (l.image g m n) (l.ranges+2*c) [«prefix» g c,«prefix» g (c+1)] ∧
    WordsAt (l.image g m n) (l.output+6*«prefix» g c) (cellWords g c) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have endBound := prefix_mono g hn
    rw [total] at endBound
    have width (i : ℕ) : (cellWords g i).length = 6*(g i).length := fields_length _
    have keepRange (j : ℕ) (hj : j<l.ranges+2*n) (hj' : l.ranges ≤ j) :
        l.image g m (n+1) j = l.image g m n j := by
      rw [image,write_outside _ _ _ _ (.inl hj),write_outside]
      rw [width]
      rcases sep with h | h <;> simp only [prefix_succ] at endBound <;> omega
    have keepData (j : ℕ) (hj : l.output ≤ j) (hj' : j < l.output+6*«prefix» g n) :
        l.image g m (n+1) j = l.image g m n j := by
      rw [image,write_outside _ _ _ _ ?_,write_outside _ _ _ _ (.inl hj')]
      simp only [List.length_cons,List.length_nil]
      rcases sep with h | h <;> simp only [prefix_succ] at endBound <;> omega
    by_cases eqn : c=n
    · subst c
      constructor
      · intro j
        exact write_read _ _ _ j
      · intro j
        rw [image,write_outside]
        · exact write_read _ _ _ j
        · have hj : j.val < 6*(g n).length := j.isLt.trans_eq (width n)
          simp only [List.length_cons,List.length_nil,prefix_succ] at *
          rcases sep with h | h <;> omega
    · have hc' : c < n := by omega
      obtain ⟨hr,hd⟩ := ih (by omega) hc'
      constructor
      · intro j
        have hj : j.val < 2 := j.isLt
        rw [keepRange _ (by omega) (by omega)]
        exact hr j
      · intro j
        have hj : j.val < 6*(g c).length := j.isLt.trans_eq (width c)
        have hb := prefix_mono g (show c+1 ≤ n by omega)
        rw [prefix_succ] at hb
        rw [keepData _ (by omega) (by omega)]
        exact hd j

/-- True sorted interval endpoints, rank bounds, and stable words for each cell. -/
structure Layout.Sections (l : Layout) (g : ℕ → List BundleHeader) (width : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Both marker ranks refer to positions inside the sorted array. -/
  rankBound : ∀ c < l.cells, m (l.rank+c) < width ∧ m (l.stopRank+c) < width
  /-- The open interval contains exactly six scalar words per site in this cell. -/
  extent : ∀ c < l.cells, l.start m c+(cellWords g c).length = l.stop m c
  /-- All scalar words in that interval come from the original assigned sites. -/
  words : ∀ c < l.cells, WordsAt m (l.start m c) (cellWords g c)

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativePhaseLimits

/-! # Charged resource bounds of the signed evaluator's real phases -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Within

variable {w : ℕ} {es fs : List (TeamRAM.Event w)} {t u b c : ℕ}

/-- Concatenating actual histories adds their tick allowances and preserves the maximum burst
and private-choice bounds. -/
theorem append (h : Within t b c es) (k : Within u b c fs) : Within (t+u) b c (es++fs) :=
  ⟨(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add h.cost k.cost),
    fun e he => (List.mem_append.mp he).elim (h.length e) (k.length e),
    fun e he => (List.mem_append.mp he).elim (h.choices e) (k.choices e)⟩

/-- Enlarge any of the three chronological resource cutoffs. -/
theorem mono {t' b' c' : ℕ} (h : Within t b c es) (ht : t ≤ t') (hb : b ≤ b') (hc : c ≤ c') :
    Within t' b' c' es := ⟨h.cost.trans ht,fun e he => (h.length e he).trans hb,fun e he => (h.choices e he).trans hc⟩

end TeamContraction.Within

namespace RoutingISA

open VPVNP.BurstRAM TeamContraction
variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem ordinaryBounds {S : Type} {i : TeamRAM.Instr w S} {a bits vs t sign}
    (ordinary : DiagonalResidueRAM.ordinary i = true) (ha : i.action = some a)
    (hb : i.advance bits vs = some (t,sign)) : a.extra = 0 ∧ bits.length ≤ 1 := by
  cases i with
  | accept | reject | call => contradiction
  | localStep | choose | load | store =>
    cases ha
    refine ⟨rfl,?_⟩
    cases bits with
    | nil => decide
    | cons b xs =>
      cases xs with
      | nil => simp
      | cons x xs => cases vs <;> simp [TeamRAM.Instr.advance] at hb

/-- Native-only assembly can guess a single bit at each event. It never reads a private burst. -/
theorem Runs.nativeOnly_limits {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt)
    (h : c.nativeOnly = true) : Within (traceCost es) 0 1 es := by
  have all : ∀ e ∈ es, e.action.extra = 0 ∧ e.choices.length ≤ 1 := by
    have pre := DiagonalResidueRAM.at_last run
    have ord (s) : DiagonalResidueRAM.ordinary (c.program.fetch pub mac s) = true := by
      simp only [TeamOpcode.Program.fetch,c.program_tag_native h]
      split
      · cases ((c.program.base.code s.pc).resize w).runLogged pub s.logged <;> try rfl
        rename_i out
        cases out <;> rfl
      · rfl
    clear run
    generalize eq : (⟨0,s⟩ : TeamOpcode.State w (c.slots+1) 64) = first at pre
    generalize eq' : (⟨Fin.last c.slots,t⟩ : TeamOpcode.State w (c.slots+1) 64) = final at pre
    clear eq eq'
    induction pre with
    | nil => simp
    | cons ha step _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ordinaryBounds (ord _) ha step
      · exact ih _ he
  exact ⟨le_rfl,fun e he => (all e he).1.le,fun e he => (all e he).2⟩

end RoutingISA

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0310 (scan_bounds)
open scoped BigOperators Classical
variable {w : ℕ}

/-- The actual cost of traversing the cell directory, with the real burst length in each owned row. -/
def privateDirectoryTicks (pub : Arg → Word w) (m : Memory w) : ℕ :=
  let f := Frame.ofMemory pub m
  let owned := f.ownedRows m 0 f.count
  17+7*f.count+4*owned.length+(owned.map fun j => (m (f.address j+2)).val).sum

/-- The real accepted private choices, including zero-returning ones, satisfy all three
paper bounds using the actual packed input words and inclusive native clock. -/
theorem GeneratedCells.within {gen : Fragment IO} {n : ℕ} {pub : Arg → Word w} {s : Bank w} {m : Memory w}
    (C : GeneratedCells gen n pub m) (routines : TeamOpcode.Macros w 8)
    (hf : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (z : Returns callOwnedCells pub (install gen n routines) s m) :
    Within (privateDirectoryTicks pub m) (TeamScales.width n (1/2)) (n^25) z.val.1 := by
  let f := Frame.ofMemory pub m
  have mem := (cellHistoriesEquiv pub (install gen n routines) s m (mem_choices gen n routines) hf room z).property
  obtain ⟨xs,hx,ev⟩ := Finset.mem_image.mp mem
  obtain ⟨len,ad⟩ := (Frame.mem_rowProducts (mem_choices gen n routines) ..).mp hx
  change setupTrace pub m ++ f.scanTrace m 0 xs = z.val.1 at ev
  rw [← ev]
  have cost := f.directory_charge pub m (install gen n routines) xs ad
  rw [len] at cost
  have head : ∀ e ∈ setupTrace pub m, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    simp [setupTrace,tick,loadEvent,TeamTranscript.Action.extra]
  have tail := scan_bounds gen routines f m C.packed.cap 0 xs (by simpa only [Nat.zero_add] using len.le) ad
  have all := fun e (he : e ∈ setupTrace pub m ++ f.scanTrace m 0 xs) =>
    (List.mem_append.mp he).elim (head e) (tail e)
  exact ⟨cost.le,fun e he => (all e he).1,fun e he => (all e he).2⟩

/-- A cost and finite per-instruction spelling bound suffice for finite enumeration even if
other parts of the evaluator later reject. -/
theorem finiteReturns_of_within (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (t b k : ℕ) (h : ∀ z : Returns c pub mac s m, Within t b k z.val.1) :
    Finite (Returns c pub mac s m) :=
  Finite.of_injective (fun z => (⟨z,h z⟩ : BoundedReturns c pub mac s m t b k)) (fun _ _ eq => Subtype.mk.inj eq)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedEpoch

/-! # Compiled count words of the normalized site execution

The native output ordinal enumerates a dense physical history. Projecting
the verifier states onto that machine identifies the same local choices,
in the same tree order, and the same densely stored terminal network.
The surrounding frames subdivide the actual inputs and place this root
on the sites of the specified execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive Physical VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace Program

variable {k b : ℕ} {I P : Type} [Fintype I] {bits : P → ℕ} {A : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Normalized.Program (B := B) e view)
    (good : ∀ j, A j → Prop) (closed : Capacity.Closed F.system good)

/-- Use the genuine dense-input program on physically admissible states.
The sorted stage and its profile on every such child tuple are unchanged. -/
noncomputable def restrict : Normalized.Program (B := B) e
    (fun n (a : {a // good n a}) => view n a.val) where
  stage i c := F.stage i (Subtype.val ∘ c)
  advance i c q := ⟨F.advance i (Subtype.val ∘ c) q,closed i.val i.isLt _ (fun a => (c a).property) q⟩
  sound i c q := F.sound i (Subtype.val ∘ c) q

/-- The normalized bounded codec acts on the exact adaptive restriction. -/
theorem restrict_system : (F.restrict good closed).system = Capacity.restrict F.system good closed := rfl

end Program

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {M : SiteMachine S d P bits} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : SiteExecution S M input route)
    {A : ℕ → Type*} {R : System S.fanIn S.rounds A} (p : Projection R M.F.system)
    (leaf : Fin (S.fanIn^S.rounds) → A 0) (hleaf : ∀ i, p.physical 0 (leaf i) = run.flat i)

/-- Native output number of the dense epoch as the exact recursive history
of its verifier state. The correspondence at each node is supplied by the projection. -/
noncomputable def ordinal : Fin run.expansion.terms ≃ (flatChoice R leaf).Index :=
  run.enum.trans (p.flat leaf run.flat hleaf).index.symm

/-- The final network is exactly the stored physical network for this numbered
term, including its layout, tensor tables, site placement and charged segments. -/
theorem ordinal_root (q : Fin run.expansion.terms) :
    (p.physical S.rounds ((flatChoice R leaf).term (run.ordinal p leaf hleaf q))).val =
      M.F.terminal run.flat (run.enum q) := by
  let corr := p.flat leaf run.flat hleaf
  have h := corr.root (corr.index.symm (run.enum q))
  rw [corr.index.apply_symm_apply] at h
  exact congrArg Subtype.val h

/-- Actual fixed count fields of all branches in this physical output ordinal. -/
noncomputable def word {G : ℕ → Type} (C : Codec R G) (q : Fin run.expansion.terms) :
    Slot S.fanIn G S.rounds → Bool :=
  flatWord C leaf (run.ordinal p leaf hleaf q)

/-- Distinct native ordinals have distinct full profile words. -/
theorem word_injective {G : ℕ → Type} (C : Codec R G) :
    Function.Injective (run.word p leaf hleaf C) :=
  (flatWord_injective C leaf).comp (run.ordinal p leaf hleaf).injective

/-- The wrapped epoch accepts exactly these native count words. Its public
state represents the actual returned pack and integral site routes of that
same ordinal, after the supplied physical input and terminal transformations. -/
theorem correct {G W : ℕ → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (W i)] {X V : Type}
    [Fintype X] [Fintype V] (C : Codec R G) (rep : Represents A W) (step : Steps S.fanIn S.rounds W G)
    (ok : LocalCorrect C rep step) (pre : Frame X (Fin (S.fanIn^S.rounds) × W 0))
    (post : Frame (X ⊕ W S.rounds) V) (x : X → Bool)
    (result : (V → Bool) → (pack : Pack D (Fin (S.fanIn^S.rounds) × P) (fun z => bits z.2) K) →
      SiteRoutes pack (Cube D) (d+1) S.budget → Prop)
    (start : ∀ i, rep 0 (fun j => pre.eval x (i,j)) (leaf i))
    (finish : ∀ (i : M.F.Hist run.flat) z a, rep S.rounds z a →
      (p.physical S.rounds a).val = M.F.terminal run.flat i →
      result (post.eval (Sum.elim x z)) (flattenPack S.rounds (M.F.terminal run.flat i).pack)
        (run.out i).routes.flatten)
    (g : Slot S.fanIn G S.rounds → Bool) :
    let f := wrappedEpoch pre step post
    (f.eval (Sum.elim x g) (.inr ()) = true ↔ ∃ q, g = run.word p leaf hleaf C q) ∧
    ∀ q, g = run.word p leaf hleaf C q →
      result (fun j => f.eval (Sum.elim x g) (.inl j)) (run.expansion.pack q) (run.expansion.routes q) := by
  intro f
  let idx := run.ordinal p leaf hleaf
  have tree := flatEpoch_correct C rep step ok leaf (fun i j => pre.eval x (i,j)) start g
  constructor
  · rw [show f.eval (Sum.elim x g) (.inr ()) = _ from wrappedEpoch_flag pre step post x g,tree.1]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨idx.symm a,?_⟩
      change g = flatWord C leaf (idx (idx.symm a))
      rwa [idx.apply_symm_apply]
    · rintro ⟨q,hq⟩
      exact ⟨idx q,hq⟩
  · intro q hq
    rw [show (fun j => f.eval (Sum.elim x g) (.inl j)) = _ from wrappedEpoch_state pre step post x g]
    exact finish (run.enum q) _ _ (tree.2 (idx q) hq) (run.ordinal_root p leaf hleaf q)

variable (good : ∀ j, S.State d P bits j → Prop) (closed : Capacity.Closed M.F.system good)
    (bounded : ∀ i, good 0 (run.flat i)) {w : ℕ → ℕ}

/-- Canonical count word for the actual dense execution when only admissible
physical children satisfy the public count capacity. -/
noncomputable def boundedWord (room : (M.F.restrict good closed).Fits w) (q : Fin run.expansion.terms) :=
  run.word (Projection.capacity M.F.system good closed) (fun i => ⟨run.flat i,bounded i⟩) (fun _ => rfl)
    ((M.F.restrict good closed).codec room) q

/-- The bounded public count words still distinguish all original dense ordinals. -/
theorem boundedWord_injective (room : (M.F.restrict good closed).Fits w) :
    Function.Injective (run.boundedWord good closed bounded room) :=
  run.word_injective (Projection.capacity M.F.system good closed) _ _ ((M.F.restrict good closed).codec room)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDenseReceiptBackend

/-! # Checked dense successor on the selected joint geometric and numeric input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicRoundInput PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D n m lev d copies V E w seeds : ℕ} [NeZero D]
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Copy number in an evenly padded public table. -/
def copyOf {k v : ℕ} (i : Fin (k*v)) : Fin k := (finProdFinEquiv.symm i).1

/-- The table of a physical site or cable reports the correct owning copy. -/
theorem copyOf_parallelName {k v : ℕ} {T : Fin k → Type*} (id : ∀ i, T i ↪ Fin v) (z : Σ i, T i) :
    copyOf (parallelName id z) = z.1 := congrArg Prod.fst (unflat_flat z.1 _)

/-- Count inputs are indexed by actual cover tile, relative bin and paid
term. The program reads a full binary multiplicity at each of these names. -/
abbrev Seed (lev : ℕ) := (Cube D → Deck (lev+1)) × B.Bin

/-- Shared classifier, selected motion, and the saved sparse fields. -/
noncomputable abbrev Shared (Data : Type) (d n copies V E w : ℕ) :=
  Source Data (↥B.types) (Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
    (Fintype.card (Cube D)) (d+2*n) copies (copies*V) (copies*E) w

/-- The site's finite catalog and exact target address on the next step. -/
noncomputable abbrev Payload (d n : ℕ) :=
  ProductSlots (Fintype.card (Cube D)) (d+2*n) ⊕ ↥((sitePattern (n := n) B).nextSites e S)

/-- All sparse successor wires and the profile check. -/
noncomputable abbrev Result (d n copies V E seeds w : ℕ) :=
  (Fin (edgeCapacity e (copies*E) seeds) ⊕
    Raw (Payload B e d n) (siteCapacity e (copies*V) seeds) (edgeCapacity e (copies*E) seeds) w w) ⊕ Unit

/-- Address width of a numeric seed name in the selected physical row table. -/
noncomputable abbrev numericWidth (d n : ℕ) :=
  Nat.clog 2 (Fintype.card B.Bin) + keyWidth (Fintype.card (Cube D)) (d+2*n)

/-- The complete classified cable table consumed by the checked dense cut. -/
noncomputable abbrev NumericTable (Data : Type) (d n copies V E w : ℕ) :=
  Table (Shared B Data d n copies V E w) (copies*E) (numericWidth B d n)

/-- Active bits, stable moved bin keys, and true widths of the attained physical cables. -/
noncomputable def numericPins {Data : Type} (d n copies V E w : ℕ) {lev : ℕ} (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data) :
    PublicPopulation.Pins (Fin (copies*E)) (NumericTable B Data d n copies V E w) (numericWidth B d n) w :=
  let deep := fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field
  let pins := jointPins (V := copies*V) (k := w) (w := w) B (factorEnum D) (copyOf (k := copies) (v := E))
    deep (M := Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
  populationPins (Sum.inr ∘ pins.live) oldField

/-- The old occupancy, orientation, endpoints and padding columns beside the numeric keys. -/
noncomputable def numericColumns (Data : Type) (d n copies V E w : ℕ) :
    Columns (NumericTable B Data d n copies V E w) (copies*E) D w := columns occupied oldField

/-- Numeric code of the absolute tile and relative bin at the actual geometric level. -/
noncomputable def numericCode {lev d n : ℕ} (level : lev+1=d+2*n) :
    Seed B lev ↪ Fin (2^numericWidth B d n) :=
  (seedLevel level).toEmbedding.trans (addressCode (factorEnum D) (binCode B.Bin))

private noncomputable def retainedTable {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out) :
    Frame (X ⊕ Word) (Table ⊕ Out) :=
  (check.withInput.select (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)).subst (withWords pre)

private theorem retainedTable_size {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out) :
    (retainedTable pre check).size = pre.size+check.size := by
  simp only [retainedTable,Frame.subst_size,withWords_size,Frame.select_size,Frame.withInput_size]

private theorem retainedTable_eval {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out)
    (x : X → Bool) (z : Word → Bool) :
    (retainedTable pre check).eval (Sum.elim x z) =
      Sum.elim (pre.eval x ∘ Sum.inl) (check.eval (Sum.elim (pre.eval x) z)) := by
  funext i; cases i <;> simp [retainedTable,withWords_eval]

variable {Data : Type} [Fintype Data]

set_option maxHeartbeats 1800000 in
/-- For any geometric installation returned for the selected labels and
samples, one common circuit checks the words and saves its actual dense
successor. The old site's payload is only read at genuinely occupied IDs. -/
def BackendReads (P : Type) (bits : P → ℕ) (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
    (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    (f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (Result B e d n copies V E seeds w)) : Prop :=
  ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (occ : Fin (copies*E) → Bool) (oldRaw : Raw Data (copies*V) (copies*E) w w → Bool)
    (cls : Classified Data (↥B.types) (copies*V) (copies*E) w w → Bool)
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n),
    let old := parallelName site
    let slot := parallelName row
    let hole := parallelDummy dummy
    let physSeed := (seedLevel level).trans seed
    let nextHole := nextDummy e (raw child) slot hole physSeed
    let enum := factorEnum D
    let pick := fun i => sampledChoice (candidateEnum D n) (ω i)
    let shift := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (Sum.elim occ oldRaw) (Sum.elim (motionWires enum pick shift) cls)
    (∀ j, occ j = true ↔ j ∈ Set.range slot) →
    SegmentReady S (raw child).layout old slot hole (fun v => (child v.1).site v.2) field
      (fun c => (child c.1).charged c.2) oldRaw →
    PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field) (fun i => (child i).pack)
      (fun i => (child i).active) (childSites child) L slot cls →
    ∀ (maxWidth : ℕ), (∑ c, (raw child).layout.width c) ≤ maxWidth →
      Nat.clog 2 (widthMultiplier e*maxWidth+1) ≤ w →
    ∀ (g : B.DensePlacement child L ω slot m),
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      let s := B.densePlacedStep child L ω slot g
      ∀ z : Words (Seed B lev) e.count w → Bool, let y := f.eval (Sum.elim x z)
        (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
          (s.directory e old physSeed.toEmbedding nextHole hist).dense.Reads ((sitePattern (n := n) B).nextSites e S)
            (segmentField enum ((sitePattern (n := n) B).nextSites e S) level) (y ∘ Sum.inl)

set_option maxHeartbeats 1800000 in
/-- The numeric table and the dense successor are certified together on the selected
labels, motions, placed stage, and exact same guess word. -/
def BackendTableReads (P : Type) (bits : P → ℕ) (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
    (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    (f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (NumericTable B Data d n copies V E w ⊕ Result B e d n copies V E seeds w)) : Prop :=
  ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (occ : Fin (copies*E) → Bool) (oldRaw : Raw Data (copies*V) (copies*E) w w → Bool)
    (cls : Classified Data (↥B.types) (copies*V) (copies*E) w w → Bool)
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n),
    let old := parallelName site
    let slot := parallelName row
    let hole := parallelDummy dummy
    let physSeed := (seedLevel level).trans seed
    let nextHole := nextDummy e (raw child) slot hole physSeed
    let enum := factorEnum D
    let pick := fun i => sampledChoice (candidateEnum D n) (ω i)
    let shift := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (Sum.elim occ oldRaw) (Sum.elim (motionWires enum pick shift) cls)
    (∀ j, occ j = true ↔ j ∈ Set.range slot) →
    SegmentReady S (raw child).layout old slot hole (fun v => (child v.1).site v.2) field
      (fun c => (child c.1).charged c.2) oldRaw →
    PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field) (fun i => (child i).pack)
      (fun i => (child i).active) (childSites child) L slot cls →
    ∀ (maxWidth : ℕ), (∑ c, (raw child).layout.width c) ≤ maxWidth →
      Nat.clog 2 (widthMultiplier e*maxWidth+1) ≤ w →
    ∀ (g : B.DensePlacement child L ω slot m),
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      let s := B.densePlacedStep child L ω slot g
      ∀ z : Words (Seed B lev) e.count w → Bool, let output := f.eval (Sum.elim x z)
        let y := output ∘ Sum.inr
        Ready e (numericPins B d n copies V E w level field) (numericColumns B Data d n copies V E w)
          (numericCode B level) physSeed (raw child) (B.publicBin child L ω) (fun _ => true) old slot nextHole
          (output ∘ Sum.inl) ∧
        ((y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
          (s.directory e old physSeed.toEmbedding nextHole hist).dense.Reads ((sitePattern (n := n) B).nextSites e S)
            (segmentField enum ((sitePattern (n := n) B).nextSites e S) level) (y ∘ Sum.inl))

omit [Fintype Data] in
set_option maxHeartbeats 2500000 in
/-- Compile the sparse numeric input, moved site rows and checked dense
successor at a single fixed fan-in. The fixed gate constants precede all
tile levels, row counts, widths, and local port alphabets. -/
theorem backend_table_frames (hm : 0 < m) (n : ℕ) :
    ∃ C p F s : ℕ, ∀ {P : Type} {bits : P → ℕ} (d lev copies V E seeds w : ℕ), 1 ≤ d → (level : lev+1=d+2*n) →
      ∀ (Data : Type) [Fintype Data] (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
        (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
        seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        ∃ pf : Frame (Shared B Data d n copies V E w) (NumericTable B Data d n copies V E w),
        ∃ f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (NumericTable B Data d n copies V E w ⊕ Result B e d n copies V E seeds w),
          pf.size ≤ f.size ∧ (∀ x z, f.eval (Sum.elim x z) ∘ Sum.inl = pf.eval x) ∧ (∀ l, d+1 ≤ l → Nat.clog 2 (seeds+copies*E) + (Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)) + w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ (1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card B.Bin)*(2*Fintype.card B.Bin+1)+1) +
              seeds*((sitePattern (n := n) B).bins+90*Fintype.card (Cube D)*(d+2*n+1)) +
              (copies*V+copies*E+seeds+1)*F*l^s) ∧ BackendTableReads B e P bits level field seed f := by
  let enum := factorEnum D
  let index := candidateEnum D n
  let pat := sitePattern (n := n) B
  obtain ⟨C,p,prepare⟩ := ready_from_classified_frames e B enum index
  obtain ⟨U,a,U',a',G,b,compile⟩ := prepared_frames e enum pat S hm
  obtain ⟨F,s,budget⟩ := round_cost_polylog e U a U' a' G b
  refine ⟨C,p,F,s,?_⟩
  intro P bits d lev copies V E seeds w hd level Data instData field seed hn hs he
  let deep := fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field
  let physSeed := (seedLevel level).trans seed
  let code := (seedLevel level).toEmbedding.trans (addressCode enum (binCode B.Bin))
  let radius := fun t : B.types => t.val.radius
  let perm := CanonicalPlacement.perm (T := Cube D → Deck (lev+1)) radius B.chart
  let k := Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)
  let pins := jointPins (V := copies*V) (k := w) (w := w) B enum (copyOf (k := copies) (v := E)) deep (M := Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
  let src := Shared B Data d n copies V E w
  let table := Table src (copies*E) k
  let num : Pins (Fin (copies*E)) table k w := populationPins (Sum.inr ∘ pins.live) oldField
  let col : Columns table (copies*E) D w := columns occupied oldField
  obtain ⟨pre,preSize,preOut⟩ := prepare d hd Data (copies*V) (copies*E) w copies seeds copyOf deep seed
  let geo := BatchPorts (Fintype.card (Cube D)) pat S d copies (copies*V) seeds
  let identity := Frame.initial (id : table ⊕ geo → table ⊕ geo)
  obtain ⟨check,size,correct⟩ := compile (B := B.Bin) (P := P) (bits := bits) d lev (lev+2*n) copies
    (copies*V) (copies*E) seeds k w hd level identity num col code physSeed perm copyOf hn hs he
  let f := retainedTable pre check
  let pf := pre.select Sum.inl
  refine ⟨pf,f,?_,?_,?_,?_⟩
  · exact (Frame.select_size pre Sum.inl).le.trans ((Nat.le_add_right _ _).trans_eq (retainedTable_size pre check).symm)
  · intro x z
    funext j
    exact (congrFun (retainedTable_eval pre check x z) (.inl j)).trans (Frame.select_eval pre Sum.inl x j).symm
  · intro l hdl words guesses
    have card : Fintype.card (Seed B lev) = seeds := (Fintype.card_congr physSeed).trans (Fintype.card_fin seeds)
    let route : table → (table ⊕ BatchPorts (Fintype.card (Cube D)) pat S d copies (copies*V) seeds) ⊕
        Words (Seed B lev) e.count w := Sum.inl ∘ Sum.inl
    have part := budget (copies*E) (copies*V) k w d l (mapPins route num) code (by omega) hdl (by rwa [card]) guesses
    rw [card] at part
    have ca : Fintype.card ((Cube D → Deck (lev+1)) × B.Bin) = seeds := card
    rw [ca] at size
    simp only [identity,Frame.initial_size,zero_add] at size
    have hsize := Nat.add_le_add preSize (size.trans (by simpa only [Nat.add_assoc] using part))
    exact (retainedTable_size pre check).le.trans (by simpa only [Nat.add_assoc] using hsize)
  intro child site row dummy occ oldRaw cls L ω old slot hole physical nextHole en pick shift x present ready read bound total room g hold hchart hproj stage z output y
  let L' := Labels.transport B L (congrArg (·+2*n) level)
  obtain ⟨numeric,geo⟩ := preOut (fun i => (child i).pack) (fun i v => levelCast (congrArg (·+2*n) level) (childSites child i v))
    (fun i => (child i).active) L' old slot hole occ oldRaw cls (copyOf_parallelName row) present ready.names
    (child_reads_atLevel B enum field child L slot cls hd level read) pick shift bound total room
  have tags := tags_atLevel B index level (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L ω
  change Ready e num col (addressCode enum (binCode B.Bin)) seed (raw child) _ _ old slot _ (pre.eval x ∘ Sum.inl) at numeric
  have hh : jointTags B (fun j => (index j).1) (fun j => (index j).2) (fun i => (child i).pack) (fun i => (child i).active)
      (fun i v => levelCast (congrArg (·+2*n) level) (childSites child i v)) L' pick shift =
      fun c => (B.publicBin child L ω c).map (seedLevel level) := tags
  rw (config := {transparency := .all}) [hh] at numeric
  have phys := ready_atLevel e level num col (addressCode enum (binCode B.Bin)) seed (raw child)
    (B.publicBin child L ω) old slot hole (pre.eval x ∘ Sum.inl) numeric
  let mem := fun i v => ready.valid ⟨i,v⟩
  let pub := B.densePublicPlacement child stage ω mem hold hchart hproj
  obtain ⟨valid,payload⟩ := ready.fields_atLevel (show lev+2*n+1=d+2*n+2*n by omega)
  have siteRead := dense_preFields_reads B child stage ω mem hold hchart hproj enum index hd level copyOf old
    (copyOf_parallelName site) seed deep oldRaw valid payload
  have gread : PlacementReads stage.input stage.label stage.perm enum pat S copyOf stage.placed pub old
      physical.toEmbedding (pre.eval x ∘ Sum.inr) := geo ▸ siteRead
  have pass : identity.eval (pre.eval x) = pre.eval x := funext (Frame.initial_eval id _)
  have checked := correct child slot (B.publicBin child L ω) (fun _ => true) g old nextHole (pre.eval x) z
  rw [pass] at checked
  have ⟨flag,next⟩ := checked phys
  have actual := retainedTable_eval pre check x z
  have left : output ∘ Sum.inl = pre.eval x ∘ Sum.inl := congrArg (· ∘ Sum.inl) actual
  have right : y = check.eval (Sum.elim (pre.eval x) z) := congrArg (· ∘ Sum.inr) actual
  rw [left,right]
  exact ⟨phys,flag,next pub gread⟩

omit [Fintype Data] in
set_option maxHeartbeats 2500000 in
/-- Compile the sparse numeric input, moved site rows and checked dense
successor at a single fixed fan-in. The fixed gate constants precede all
tile levels, row counts, widths, and local port alphabets. -/
theorem backend_frames (hm : 0 < m) (n : ℕ) :
    ∃ C p F s : ℕ, ∀ {P : Type} {bits : P → ℕ} (d lev copies V E seeds w : ℕ), 1 ≤ d → (level : lev+1=d+2*n) →
      ∀ (Data : Type) [Fintype Data] (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
        (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
        seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        ∃ f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (Result B e d n copies V E seeds w),
          (∀ l, d+1 ≤ l → Nat.clog 2 (seeds+copies*E) + (Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)) + w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ (1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card B.Bin)*(2*Fintype.card B.Bin+1)+1) +
              seeds*((sitePattern (n := n) B).bins+90*Fintype.card (Cube D)*(d+2*n+1)) +
              (copies*V+copies*E+seeds+1)*F*l^s) ∧ BackendReads B e P bits level field seed f := by
  obtain ⟨C,p,F,s,build⟩ := backend_table_frames B e hm n
  refine ⟨C,p,F,s,?_⟩
  intro P bits d lev copies V E seeds w hd level Data instData field seed hn hs he
  obtain ⟨_,f,_,_,cost,reads⟩ := build (P := P) (bits := bits) d lev copies V E seeds w hd level Data field seed hn hs he
  refine ⟨f.select Sum.inr,by simpa only [Frame.select_size] using cost,?_⟩
  intro child site row dummy occ oldRaw cls L ω old slot hole physical nextHole en pick shift x present ready read
    bound total room g hold hchart hproj stage z y
  have projected : y = f.eval (Sum.elim x z) ∘ Sum.inr := funext fun j => Frame.select_eval ..
  rw [projected]
  exact (reads child site row dummy occ oldRaw cls L ω present ready read bound total room g hold hchart hproj z).2

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end
