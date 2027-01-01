module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0304
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0281
public import OAI.Computability.BorderVNP.PlaneProof.S0240
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0305

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsProgram

/-! # The complete native sparse external fragment directory producer

The three scans run in source-endpoint, destination-endpoint, and data-delivery
order. Word 29 of the indirect control table publishes the resulting row count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.BottomReports.Writer (write write_read)

/-- Chronological quadruple stores followed by the published occupied row count. -/
def Layout.image (l : Layout) (m : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (write m l.quads ((l.stream m).flatMap Quad.words)) (l.control+29) (l.stream m).length

@[simp] theorem Layout.image_count (l : Layout) (m : ℕ → ℕ) :
    l.image m (l.control+29)=(l.stream m).length := Function.update_self ..

/-- Every scalar of every live quadruple survives the publication of the count. -/
theorem Layout.image_quads (l : Layout) (m : ℕ → ℕ) {w : ℕ} (fit : l.Fits w m) :
    CellPacket.WordsAt (l.image m) l.quads ((l.stream m).flatMap Quad.words) := by
  intro i
  have len : (l.stream m).length ≤ 2*l.host.count+l.count := by
    simpa [Layout.stream] using stream_length l.host m (fun c => m (l.supplied+c)) ((List.range l.count).map (l.row m))
  have bound := i.isLt.trans_le (quadWords_length (l.stream m)).le
  have ne : l.quads+i.val ≠ l.control+29 := by rcases fit.controlOutside with h|h <;> omega
  rw [Layout.image,Function.update_of_ne ne]
  exact write_read _ _ _ i

private theorem finish_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before)
    (ready : l.Emitted before (l.stream before) (.ofWords s m)) :
    BoundedRun pub mac finish s m finish.slots (fun z => z.mem=l.image before) := by
  let z := NatState.ofWords s m
  have ctl : z.reg 12=l.control := ready.1 _ (by decide)
  have used : z.reg 14=(l.stream before).length := ready.2.1
  have mem : z.mem=write before l.quads ((l.stream before).flatMap Quad.words) := ready.2.2
  have hc := fit.control
  have safe : finish.fixedSafe w (readings pub) z := by
    simp [finish,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOpFits,ctl]
    omega
  apply (finish.runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change (finish.fixedEval (readings pub) z).mem=_
  simp [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,ctl,used,mem,Layout.image]

/-- All three native passes produce the specified stable stream, using at most
256 ticks per potential input row including fixed setup and publication. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout)
    (layout : l=Layout.fromFrame (readings pub 0) (readings m)) (fit : l.Fits w (readings m)) :
    BoundedRun pub mac program s m (256*(2*l.host.count+l.count+1)) (fun z => z.mem=l.image (readings m)) := by
  let before := readings m
  let a := Pass.cable false
  let b := Pass.cable true
  let d := Pass.data
  let qs := a.rows l before l.host.count
  let rs := b.rows l before l.host.count
  have aSize : qs.length≤l.host.count := a.rows_length l before l.host.count
  have bSize : rs.length≤l.host.count := b.rows_length l before l.host.count
  have complete : (qs++rs)++d.rows l before l.count=l.stream before := by
    simp [qs,rs,a,b,d,Pass.rows,Pass.row,Layout.stream,stream,List.filterMap_map]
    rfl
  have pass (p : Pass) (prior : List Quad) (r : Bank w) (mr : Memory w)
      (input : l.Emitted before prior (.ofWords r mr)) (room : prior.length+p.count l≤2*l.host.count+l.count) :=
    pass_run pub mac r mr l before p prior fit input room
      (fun t mt i used h₁ h₂ h₃ h₄ h₅ h₆ => step_run pub mac t mt l before p i used fit h₁ h₂ h₃ h₄ h₅ h₆)
  have start := setup_run pub mac s m l layout fit
  have first (r : Bank w) (mr : Memory w) (input : l.Emitted before [] (.ofWords r mr)) :
      BoundedRun pub mac (FragmentBucket.forEach 15 7 (cableStep false)) r mr (2+l.host.count*((cableStep false).slots+1))
        (l.Emitted before qs) := by
    simpa [a,qs,Pass.count,Pass.boundReg,Pass.step] using pass a [] r mr input (by change 0+l.host.count≤_; omega)
  have whole := start.seq fun r mr hr =>
    (first r mr hr).seq fun t mt ht =>
      (pass b qs t mt ht (by change qs.length+l.host.count≤_; omega)).seq fun u mu hu =>
        (pass d (qs++rs) u mu hu (by change (qs++rs).length+l.count≤_; simp only [List.length_append]; omega)).seq
          fun v mv hv => finish_run pub mac v mv l before fit (complete ▸ hv)
  apply whole.mono _ (fun _ h => h)
  change setup.slots + ((2+l.host.count*((cableStep false).slots+1)) +
    ((2+l.host.count*((cableStep true).slots+1)) + ((2+l.count*(dataStep.slots+1))+finish.slots))) ≤ _
  have hs : setup.slots≤200 := by decide
  have ha : (cableStep false).slots+1≤256 := by decide
  have hb : (cableStep true).slots+1≤256 := by decide
  have hd : dataStep.slots+1≤256 := by decide
  have hf : finish.slots≤20 := by decide
  have h₁ := Nat.mul_le_mul_left l.host.count ha
  have h₂ := Nat.mul_le_mul_left l.host.count hb
  have h₃ := Nat.mul_le_mul_left l.count hd
  omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryBufferedOutput

/-! # Reading the sparse cell buffers out of the joint Boolean geometry output

A larger native emitter may publish the cell-packet output as one of its banks.
The two sorting permutations and every section address then follow directly from
the words actually written by that emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding RoutingISA.CellPacket
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0293 (values_length)

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C p d k w M N : ℕ}

/-- Decode the two sorted banks in RAM solely from the word-by-word output of
the true joint geometry frame. The header and descriptor positions are taken
from their inverse-permutation banks. -/
theorem buffers_of_output (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (dest H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (upstream : Frame σ (Pins D.words.length M k w E)) (input : σ → Bool)
    (keysFit : C < 2^k) (sourceFit : dest+2^p < 2^w) (hd : 2^d ≤ 2^w) (header : H<2^w) (one : 1<2^w)
    (pw : ∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inl j))) = D.words[i.val].1.val)
    (words : ∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inr j))) = D.words[i.val].2)
    (pr : ∀ i : Fin M, value (fun j => upstream.eval input (.inr (.inl (i,j)))) = (own i).val)
    (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint (source C p d upstream) (expression C d fit dest H refs)).eval input (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^p)), Buffers D fit space dest H refs own
      (fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))) mem π := by
  let sourceFrame := source C p d upstream
  let expr := expression C d fit dest H refs
  let up := sourceFrame.eval input
  let raw := fun i => up (.inl i)
  let owner := fun i : Fin D.words.length => D.words[i.val].1
  let down := fun i : Fin (coords M).length => own ((coords M)[i.val]).1
  let arg := fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))
  obtain ⟨pk,pv,dk,rest⟩ := source_values (p := p) (d := d) upstream input owner own keysFit pw pr
  have hp : 2^p ≤ 2^w := by omega
  obtain ⟨π,rank,wp,rp,second⟩ := joint_values sourceFrame expr input hp hd
  obtain ⟨τ,order,wd,rt⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  let K := fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))
  have pkey : Stable.key raw = fun i => Markers.key owner (Markers.row C D.words.length i.val) := funext pk
  have pword : Stable.weight raw = fun i => Markers.word (fun j : Fin D.words.length => D.words[j.val].2)
      (Markers.row C D.words.length i.val) := funext fun i => (pv i).trans
        (congrArg (fun g => Markers.word g (Markers.row C D.words.length i.val)) (funext words))
  have dkey : K = fun i => Markers.key down (Markers.row C (coords M).length i.val) := funext dk
  have op : operands up π = Sum.elim arg (fun j => (π.symm j).val) := by
    funext e
    cases e with
    | inl v => exact congrArg value (funext fun j => rest (.inl (v,j)))
    | inr j => rfl
  have pos (i : Fin (2^p)) : mem (dest+(2^p+i.val)) = (π.symm i).val :=
    (output (outputIndex (.inl (.inr i)))).trans (rp i)
  change Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) at rank
  refine ⟨π,⟨by simpa only [pkey] using rank,pos,?_,?_⟩⟩
  · intro c
    have same : Stable.key raw (Markers.start fit c) = Stable.key raw (Markers.stop fit c) := by rw [pkey]; simp [Markers.key]
    obtain ⟨size,stored⟩ := range_read (Stable.key raw) (Stable.weight raw) mem dest π rank
      (fun i => (output (outputIndex (.inl (.inl i)))).trans (wp i)) pos _ _ same
    rw [pkey,pword,publicArray] at stored
    rw [pkey] at size
    have len := congrArg List.length (publicArray D fit c)
    simp only [List.length_map] at len
    exact ⟨size.trans len,stored⟩
  · intro c
    have vals (i : Fin (2^d)) : mem (descriptorBank dest p+i.val) = (expr (τ i)).eval (operands up π) := by
      simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,Sum.map_inl,
        finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Fin.val_natAdd,Fin.val_castAdd] using
        (output (outputIndex (.inr (.inl i)))).trans (wd i)
    have positions (i : Fin (2^d)) : mem (descriptorBank dest p+(2^d+i.val)) = (τ.symm i).val := by
      simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
        (output (outputIndex (.inr (.inr i)))).trans (rt i)
    have same : K (Markers.start space c) = K (Markers.stop space c) := by rw [dkey]; simp [Markers.key]
    obtain ⟨size,stored⟩ := range_read K (fun i => (expr i).eval (operands up π)) mem (descriptorBank dest p)
      τ order vals positions _ _ same
    rw [dkey,op] at stored
    have selected := descriptorSection fit space dest H own refs c (Sum.elim arg (fun j => (π.symm j).val))
    rw [selected] at stored
    rw [dkey] at size
    have len := congrArg List.length selected
    simp only [List.length_map,values_length] at len
    exact ⟨by simpa only [List.length_map] using size.trans len,stored⟩

/-- Instantiate a fixed geometry frame on the branch whose source ordinals and
true descriptor operands it represents. The RAM evidence is only the frame's
public output words in their canonical bank order. -/
theorem fixed_buffers_of_output (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (up : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (D : SiteWords.Directory S Orig C) (pin : Orig → E)
    (nEq : N = D.words.length) (mEq : M = (D.referenceRows pin).length)
    (same : ∀ i, cast (congrArg (fun n => Reference n E) nEq) (refs i) = ((D.referenceRows pin).get (i.cast mEq)).2)
    (words : ∀ i : Fin N, (D.words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (value (fun j => up.eval x (.inl (i,.inl j))),value (fun j => up.eval x (.inl (i,.inr j)))))
    (owners : ∀ i, value (fun j => up.eval x (.inr (.inl (i,j)))) = ((D.referenceRows pin).get (i.cast mEq)).1.val)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint (source C p d up) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^p)), Buffers D (nEq ▸ fit) (mEq ▸ space) dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) (fun e => value fun j => up.eval x (.inr (.inr (.inl (e,j))))) mem π := by
  subst N
  subst M
  have href : refs = fun i => ((D.referenceRows pin).get i).2 := funext same
  subst refs
  have both i := words i
  simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.map_some,Option.some.injEq,Prod.mk.injEq] at both
  exact buffers_of_output D fit space dest H _ _ up x keysFit sourceFit hd header one
    (fun i => (both i).1.symm) (fun i => (both i).2.symm) owners mem output

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundlePlacementPrefix

/-! # Computing the private placement prefix from original site owners

The segmented scan uses the same original order and constant metadata width as the
native placement pass. Unused power-of-two padding has zero width at every key.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0082 (prefix_univ)

variable {N k w : ℕ}

private abbrev Exponent (N : ℕ) := Nat.clog 2 N
private def lane (i : Fin N) : Fin (2^Exponent N) := Fin.castLE (Nat.le_pow_clog (by decide) N) i
private noncomputable def sourceBit (desc : ℕ) (r : Stable.Input (Exponent N) k w) : Expr (Fin N × Fin k) :=
  if h : r.1.val < N then r.2.elim (fun j => .input (⟨r.1.val,h⟩,j))
    (fun j => (fixed (Fin.ofNat (2^w) desc)) j) else .const false

private noncomputable def beforeScan (N k w desc : ℕ) :
    Frame (Fin N × Fin k) (Stable.Input (Exponent N) k w) :=
  (Frame.initial id).step (sourceBit desc)

/-- One shared exclusive same-owner sum per real metadata row. -/
noncomputable def descriptionPrefix (N k w desc : ℕ) : Frame (Fin N × Fin k) (Fin N × Fin w) :=
  ((Stable.frame (Exponent N) k w).subst (beforeScan N k w desc)).select fun ij => (lane ij.1,ij.2)

private theorem bit_eval (desc : ℕ) (x : Fin N × Fin k → Bool) (r : Stable.Input (Exponent N) k w) :
    (beforeScan N k w desc).eval x r = (sourceBit desc r).eval x := by
  simp only [beforeScan,Frame.step_eval,show (Frame.initial (id : Fin N × Fin k → _)).eval x = x
    from funext (Frame.initial_eval id x)]

private theorem live_key (desc : ℕ) (x : Fin N × Fin k → Bool) (i : Fin N) :
    Stable.key ((beforeScan N k w desc).eval x) (lane i) = value (fun j => x (i,j)) := by
  simp [Stable.key,bit_eval,sourceBit,lane,i.isLt,StatementCircuit.Expr.eval]

private theorem weight (desc : ℕ) (hd : desc < 2^w) (x : Fin N × Fin k → Bool) (r : Fin (2^Exponent N)) :
    Stable.weight ((beforeScan N k w desc).eval x) r = if r.val < N then desc else 0 := by
  by_cases hr : r.val < N
  · simpa only [Stable.weight,bit_eval,sourceBit,dite_eq_left hr,ite_eq_left hr,Sum.elim_inr,wordValue]
      using (fixed_value x (Fin.ofNat (2^w) desc)).trans (Nat.mod_eq_of_lt hd)
  · have zero (n : ℕ) : value (fun _ : Fin n => false) = 0 := by induction n <;> simp_all [value]
    simp [Stable.weight,bit_eval,sourceBit,hr,StatementCircuit.Expr.eval,zero]

/-- The restored scalar at row i is exactly the native prefixCounts on the same owners. -/
theorem descriptionPrefix_value (desc : ℕ) (hd : desc < 2^w) (room : 2^Exponent N*desc < 2^w)
    (x : Fin N × Fin k → Bool) (owner : ℕ → ℕ) (correct : ∀ i : Fin N, value (fun j => x (i,j)) = owner i.val)
    (i : Fin N) :
    value (fun j => (descriptionPrefix N k w desc).eval x (i,j)) =
      PrivatePlacement.prefixCounts owner desc i.val (owner i.val) := by
  let y := (beforeScan N k w desc).eval x
  have key (j : Fin N) : Stable.key y (lane j) = owner j.val := (live_key desc x j).trans (correct j)
  have weights (j) : Stable.weight y j = if j.val < N then desc else 0 := weight desc hd x j
  have fits (a : ℕ) : bucket (Stable.key y) (Stable.weight y) a < 2^w := by
    apply lt_of_le_of_lt _ room
    calc
      _ ≤ ∑ _j : Fin (2^Exponent N), desc := by
        unfold bucket
        exact Finset.sum_le_sum fun j _ => by rw [weights]; split_ifs <;> omega
      _ = _ := by simp
  simp only [descriptionPrefix,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y fits (lane i),key i,PrivatePlacement.prefixCounts,
    prefix_univ (show i.val < 2^Exponent N from (lane i).isLt) (fun j => if owner j = owner i.val then desc else 0)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < i.val
  · have hi := h.trans i.isLt
    have kj : Stable.key y j = owner j.val := key ⟨j.val,hi⟩
    simp [lane,Fin.lt_def,h,kj,weights,hi]
  · simp [lane,Fin.lt_def,h]

/-- Gates charged for padding, both Batcher sorts, and one segmented exclusive scan. -/
theorem descriptionPrefix_size (N k w desc : ℕ) : let b := Exponent N
    (descriptionPrefix N k w desc).size ≤ 2^b*(k+w) + 1 + 2^b *
      (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  intro b
  have bound (r : Stable.Input b k w) : (sourceBit (N:=N) desc r).size ≤ 1 := by
    rcases r with ⟨r,j|j⟩ <;> unfold sourceBit <;> split <;> rfl
  have h := Frame.step_size_le (Frame.initial (id : Fin N × Fin k → _)) (sourceBit desc) 1 bound
  simp only [Frame.initial_size,zero_add,Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one] at h
  rw [descriptionPrefix,Frame.select_size,Frame.subst_size]
  change (beforeScan N k w desc).size ≤ 2^b*(k+w) at h
  exact (Nat.add_le_add h (Stable.frame_size b k w)).trans_eq (Nat.add_assoc _ _ _).symm

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnPortWordDisjoint

/-! # Distinct physical cable and grouped-port input intervals at one real sewn site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (v : N.Site)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port v

local notation "wr" => wireInterval N lane B gw owner oldEdge oldPort edge port v
local notation "pr" => portStart N oldEdge oldPort v

omit [Fintype P] in
/-- The source enumeration distinguishes both ends at distinct hosts, one incidence for a
loop, and all attached grouped words. Translating their internal fragments to this same
old ordinal numbering gives pairwise disjoint descriptors over the entire site. -/
theorem port_words_separate (chunks : Attached N v → List Interval)
    (within : ∀ a q, q ∈ chunks a → q.oldStart+q.width ≤ width a.val)
    (separate : ∀ a, (chunks a).Pairwise Interval.Separate) :
    ((Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun a => (chunks a).map (atOffset (pr a)))).Pairwise
      Interval.Separate := by
  have wireHit (e : Incident N v) (k : ℕ) (hit : (wr e).Hits k) :
      ∃ i : Fin (N.width e.val), (ord (.inl ⟨e,i⟩)).val = k := by
    let start := wireStart N oldEdge oldPort v e
    change start ≤ k ∧ k < start+N.width e.val at hit
    refine ⟨⟨k-start,by omega⟩,?_⟩
    rw [wireOrdinal]
    change start+(k-start)=k
    omega
  have attachedHit (a : Attached N v) (q : Interval) (hq : q ∈ chunks a) (k : ℕ)
      (hit : (atOffset (pr a) q).Hits k) :
      ∃ i : Fin (width a.val), (ord (.inr ⟨a,i⟩)).val = k := by
    let start := pr a
    change start+q.oldStart ≤ k ∧ k < start+q.oldStart+q.width at hit
    have cap := within a q hq
    refine ⟨⟨k-start,by omega⟩,?_⟩
    rw [portOrdinal]
    change start+(k-start)=k
    omega
  apply List.pairwise_append.mpr
  constructor
  · apply List.pairwise_map.mpr
    apply (Finset.univ.nodup_toList : (Finset.univ : Finset (Incident N v)).toList.Pairwise (·≠·)).imp
    intro a b ne k ha hb
    obtain ⟨i,ai⟩ := wireHit a k ha
    obtain ⟨j,bj⟩ := wireHit b k hb
    have eq := (ord).injective (Fin.ext (ai.trans bj.symm))
    exact ne (congrArg Sigma.fst (Sum.inl.inj eq))
  constructor
  · apply offsetBlocks_separate (fun a : Attached N v => width a.val) pr chunks within _ separate
    intro a b i j eq
    have ordEq := (portOrdinal N oldEdge oldPort v a i).trans (eq.trans (portOrdinal N oldEdge oldPort v b j).symm)
    exact congrArg Sigma.fst (Sum.inr.inj ((ord).injective (Fin.ext ordEq)))
  · intro a ha b hb k h₁ h₂
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨q,hm,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,eq₁⟩ := wireHit e k h₁
    obtain ⟨j,eq₂⟩ := attachedHit p q hm k h₂
    cases (ord).injective (Fin.ext (eq₁.trans eq₂.symm))

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalTileDisjoint

/-! # Nonoverlap of the frozen positive old-word fragments within a retained tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical
variable {R r w link g V : ℕ}

private def slotKind : Option (Slot R r w link g) → Kind R r w link g
  | none => .zero
  | some (.inl _) => .free
  | some (.inr (s,⟨c,_⟩)) => .cable s c

private theorem kind_read {u : Fin (R+1)} {tile : ℕ} {q : Kind R r w link g} {i : ℕ} {k : Fin g}
    (h : Reads u tile q i k) : slotKind (lookup u tile k) = q := by
  cases q with
  | zero => exact congrArg slotKind h
  | free => obtain ⟨f,e⟩ := h; exact congrArg slotKind e
  | cable s c => obtain ⟨j,_,e⟩ := h; exact congrArg slotKind e

variable (u : Fin (R+1)) (tile : Fin V) (copies old : ℕ) (hg : 0 < g) (small : g ≤ link)
    (room : r*(2*w+R*link) ≤ V*g)
local notation "rs" => runs (r := r) (w := w) u tile.val hg small

private theorem disjoint_run {a b : Run R r w link g u tile.val} (ha : a ∈ rs) (hb : b ∈ rs)
    (ne : a ≠ b) (pa : 0 < a.width) (pb : 0 < b.width) :
    a.first+a.width ≤ b.first ∨ b.first+b.width ≤ a.first := by
  by_contra! overlap
  let j := max a.first b.first
  have ja : a.first ≤ j := le_max_left ..
  have jb : b.first ≤ j := le_max_right ..
  have ja' : j < a.first+a.width := max_lt (by omega) overlap.1
  have jb' : j < b.first+b.width := max_lt overlap.2 (by omega)
  let k : Fin g := ⟨j,ja'.trans_le a.fit⟩
  have eA := kind_read (a.read (j-a.first) (by omega) k (by change j = _; omega))
  have eB := kind_read (b.read (j-b.first) (by omega) k (by change j = _; omega))
  exact ne (List.inj_on_of_nodup_map (runs_nodup_kind u tile.val hg small) ha hb (eA.symm.trans eB))

/-- Only positive-length operands are sent to the public fragment sorter. -/
noncomputable def occupiedRows : List CopyRow :=
  ((rs).filter (fun q => 0 < q.width)).map (copyRow u tile copies old hg small room)

/-- Deleting empty clamp or free runs preserves the six-row capacity. -/
theorem occupiedRows_length : (occupiedRows u tile copies old hg small room).length ≤ 6 := by
  simp only [occupiedRows,List.length_map]
  exact (List.length_filter_le ..).trans (runs_length u tile.val hg small)

/-- All enabled range operands are positive. -/
theorem occupiedRows_positive {a : CopyRow} (h : a ∈ occupiedRows u tile copies old hg small room) :
    0 < a.width := by
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp h
  change 0 < q.width
  simpa only [decide_eq_true_eq] using (List.mem_filter.mp mem).2

/-- The authentic old-port ranges are disjoint in their frozen producer order, before sorting. -/
theorem occupiedRows_disjoint : (occupiedRows u tile copies old hg small room).Pairwise fun a b =>
    a.oldOffset+a.width ≤ b.oldOffset ∨ b.oldOffset+b.width ≤ a.oldOffset := by
  rw [occupiedRows,List.pairwise_map]
  have uniq := (runs_nodup_kind (r := r) (w := w) u tile.val hg small).of_map Run.kind
  have keep := uniq.filter (fun q => decide (0 < q.width))
  apply keep.imp_of_mem
  intro a b ha hb hn
  obtain ⟨am,ap⟩ := List.mem_filter.mp ha
  obtain ⟨bm,bp⟩ := List.mem_filter.mp hb
  have e := disjoint_run u tile hg small am bm hn (of_decide_eq_true ap) (of_decide_eq_true bp)
  change u.val%copies*g+a.first+a.width ≤ u.val%copies*g+b.first ∨
    u.val%copies*g+b.first+b.width ≤ u.val%copies*g+a.first
  omega

/-- Every original lane is retained after suppression of zero-width operands. -/
theorem occupiedRows_cover (k : Fin g) :
    ∃ q ∈ rs, ∃ row ∈ occupiedRows u tile copies old hg small room,
      row = copyRow u tile copies old hg small room q ∧ ∃ i < row.width,
        u.val%copies*g+k.val = row.oldOffset+i ∧ Reads u tile.val q.kind i k := by
  obtain ⟨q,hm,i,hi,hk⟩ := runs_cover (r := r) (w := w) u tile.val hg small k
  have positive : 0 < q.width := Nat.zero_lt_of_lt hi
  refine ⟨q,hm,_,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hm,decide_eq_true positive⟩,rfl⟩,rfl,i,hi,?_,q.read i hi k hk⟩
  change u.val%copies*g+k.val = u.val%copies*g+q.first+i
  omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentSortCover

/-! # From unique physical coverage to the ordered sewing partition

An address in the predecessor interval belongs to one raw row occurrence. This
criterion handles repeated records, interleaved owners, and empty reservations. The
sparse sort turns it into a gap-free partition in the order consumed by the scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0315 (positive_projection projected_order)

variable {n w old k : ℕ}

private def hit (j : ℕ) (p : Interval) : Bool := decide (p.oldStart ≤ j ∧ j < p.oldStart+p.width)

private theorem count_one {xs : List Interval} {j : ℕ}
    (one : ∃! i : Fin xs.length, (xs.get i).oldStart ≤ j ∧ j < (xs.get i).oldStart+(xs.get i).width) :
    xs.countP (hit j) = 1 := by
  obtain ⟨i,hi,only⟩ := one
  have e : hit j ∘ xs.get = fun a => decide (a = i) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,hit,decide_eq_true_eq]
    exact ⟨fun ha => only a ha, fun eq => eq ▸ hi⟩
  calc
    xs.countP (hit j) = ((List.finRange xs.length).map xs.get).countP (hit j) := by rw [List.map_get_finRange]
    _ = ((List.finRange xs.length).filter (fun a => decide (a=i))).length := by
      rw [List.countP_map,e,List.countP_eq_length_filter]
    _ = 1 := by simp [List.filter_eq]

private theorem partition_of_counts (xs : List Interval) (cap : k ≤ old)
    (bounds : ∀ p ∈ xs, k ≤ p.oldStart ∧ p.oldStart+p.width ≤ old)
    (pos : ∀ p ∈ xs, 0 < p.width) (order : xs.Pairwise (fun a b => a.oldStart ≤ b.oldStart))
    (one : ∀ j, k ≤ j → j < old → xs.countP (hit j) = 1) : Partition old k xs := by
  induction xs generalizing k with
  | nil =>
    change k = old
    by_contra! hn
    have h := one k le_rfl (lt_of_le_of_ne cap hn)
    simp at h
  | cons a xs ih =>
    have ⟨alo,ahi⟩ := bounds a List.mem_cons_self
    have aw := pos a List.mem_cons_self
    have hp (p) (mem : p ∈ xs) := pos p (List.mem_cons_of_mem _ mem)
    have hbound (p) (mem : p ∈ xs) := bounds p (List.mem_cons_of_mem _ mem)
    have minKey := (List.pairwise_cons.mp order).1
    have atStart : a.oldStart = k := by
      have hc := one k le_rfl (by omega)
      have nonempty : 0 < (a::xs).countP (hit k) := by omega
      obtain ⟨p,mem,contains⟩ := List.countP_pos_iff.mp nonempty
      have bound := (of_decide_eq_true contains : p.oldStart ≤ k ∧ k < p.oldStart+p.width).1
      rcases List.mem_cons.mp mem with rfl|mem
      · omega
      · exact le_antisymm ((minKey p mem).trans bound) alo
    refine ⟨atStart,ahi,ih ahi ?_ hp (List.pairwise_cons.mp order).2 ?_⟩
    · intro p mem
      refine ⟨?_,(hbound p mem).2⟩
      by_contra! overlaps
      have hmin := minKey p mem
      have pw := hp p mem
      have hc := one p.oldStart (hbound p mem).1 (by have := (hbound p mem).2; omega)
      have aHit : hit p.oldStart a = true := decide_eq_true ⟨hmin,overlaps⟩
      have pHit : hit p.oldStart p = true := decide_eq_true ⟨le_rfl,by omega⟩
      have ht := List.countP_pos_iff.mpr ⟨p,mem,pHit⟩
      rw [List.countP_cons_of_pos aHit] at hc
      omega
    · intro j lo hi
      have hc := one j (by omega) hi
      exact (List.countP_cons_of_neg (p := hit j) (a := a) (l := xs) (by simp [hit,not_lt_of_ge lo])).symm.trans hc

/-- An unordered sparse source covers every old lane exactly once by occurrence.
Zero-width rows have no occurrences and may be enabled before the sort. -/
def UniqueCover (old : ℕ) (xs : List Interval) : Prop :=
  ∀ j : Fin old, ∃! i : Fin xs.length,
    (xs.get i).oldStart ≤ j.val ∧ j.val < (xs.get i).oldStart+(xs.get i).width

/-- The owner's physical rows form a complete consecutive partition after sorting as soon
as the raw rows are in bounds and each old lane has one covering row occurrence. -/
theorem Sorted.sitePartition_of_cover {x y : Pin n w → Bool} (h : Sorted x y) (v old : ℕ)
    (fit : ∀ p ∈ siteRuns v (list x), p.oldStart+p.width ≤ old)
    (one : UniqueCover old (siteRuns v (list x))) : Partition old 0 (siteRuns v (list y)) := by
  let raw := siteRuns v (list x)
  let keep := fun p : Interval => decide (0<p.width)
  have perm : (siteRuns v (list y)).Perm (raw.filter keep) := by
    have m := h.perm.filterMap (fun p => if p.site=v then some p.run else none)
    change (siteRuns v (list y)).Perm (siteRuns v _) at m
    simpa only [positive_projection] using m
  apply partition_of_counts _ (Nat.zero_le _)
    (fun p mem => ⟨Nat.zero_le _,fit p (List.mem_filter.mp (perm.subset mem)).1⟩)
    (fun p mem => of_decide_eq_true (List.mem_filter.mp (perm.subset mem)).2) (projected_order h.ordered v)
  intro j _ hj
  have counts := perm.countP_eq (hit j)
  rw [List.countP_filter] at counts
  have keepHit : (fun p => hit j p && keep p) = hit j := by
    funext p
    by_cases h : p.oldStart ≤ j ∧ j < p.oldStart+p.width
    · have hw : 0 < p.width := by omega
      simp [hit,keep,h,hw]
    · simp [hit,h]
  rw [keepHit] at counts
  exact counts.trans (count_one (one ⟨j,hj⟩))

/-- At an authentically covered owner, coalescing the live sorted fragments computes
the canonical intervals of the full predecessor-to-source map. -/
theorem Sorted.coalesced_siteRuns_of_cover {x y : Pin n w → Bool} (h : Sorted x y) (v : ℕ)
    {next : ℕ} (read : Fin old → Option (Fin next)) (fit : ∀ p ∈ siteRuns v (list x), p.oldStart+p.width ≤ old)
    (one : UniqueCover old (siteRuns v (list x))) (good : ∀ p ∈ siteRuns v (list x), Good read p) :
    siteRuns v (coalesce (list y)) = intervals read := by
  have m := h.perm.filterMap (fun p => if p.site=v then some p.run else none)
  change (siteRuns v (list y)).Perm (siteRuns v _) at m
  rw [positive_projection] at m
  rw [project_coalesce _ _ h.siteOrder]
  exact localRuns_eq read _ (h.sitePartition_of_cover v old fit one)
    (fun p hp => of_decide_eq_true (List.mem_filter.mp (m.subset hp)).2)
    (fun p hp => good p (List.mem_filter.mp (m.subset hp)).1)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTileFragments

/-! # Six typed public fragment slots per original team and tile

The static descriptors use the original grouped port, the true free port,
or the named end of the unique sewn exterior cable. The physical site
number and both local word starts are read from dynamic addressed columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open Diagonal.ExternalSew Diagonal.ExternalSew.TileRuns Diagonal.ExternalSew.GridHosts
open CellAddressCircuit Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {R r field link g V groups copies old : ℕ}

/-- Row-major sparse rectangle, with the six probes varying fastest. -/
def ordinal (R V : ℕ) : (Fin (R+1) × Fin V × Fin 6) ≃ Fin (6*(R+1)*V) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans (finCongr (by ring))

/-- Parameter-only fragment operands, with both directory coordinates bounded. -/
structure Item (p m n : ℕ) where
  /-- The previous grouped port whose input contains this interval. -/
  port : Fin p
  /-- First lane of this interval within the previous grouped port. -/
  offset : ℕ
  /-- Number of consecutive lanes in the interval. -/
  span : ℕ
  /-- New port or cable end supplying the interval, when it has a source. -/
  endpoint : Option (End m n)
  /-- First lane within the new supplying port or cable end. -/
  displacement : ℕ

/-- A genuine tile interval in the row-major physical schema. A low cable
endpoint selects the source and a high endpoint selects the destination. -/
def item (count : groups*copies=R+1) (u : Fin (R+1)) (tile : Fin V) (old : ℕ)
    (hg : 0<g) (small : g≤link) (room : r*(2*field+R*link)≤V*g)
    (a : Run R r field link g u tile.val) : Item (groups*V) (old+4*(R+1)*V) ((R+1)*V) :=
  let group := teamBlocks groups copies count u
  let dst := match a.kind with
    | .zero => none
    | .free => some (.inr (finProdFinEquiv (u,tile)))
    | .cable side c => some (Layer.edgeEnd (FourSlot.pieceOrdinal old V hg small (by omega) room c) (!side))
  ⟨finProdFinEquiv (group.1,tile),group.2.val*g+a.first,a.width,dst,(match a.kind with | .free => a.first | _ => 0)⟩

/-- Recover the numerical metadata of the published `copyRows` schema. -/
def Item.target {p m n : ℕ} (a : Item p m n) : Target :=
  match a.endpoint with
  | none => .zero
  | some (.inl (.inl e)) => .wire false e.val
  | some (.inl (.inr e)) => .wire true e.val
  | some (.inr port) => .port port.val

theorem item_metadata (count : groups*copies=R+1) (u : Fin (R+1)) (tile : Fin V) (old : ℕ)
    (hg : 0<g) (small : g≤link) (room : r*(2*field+R*link)≤V*g)
    (a : Run R r field link g u tile.val) :
    let b := item count u tile old hg small room a
    copyRow u tile copies old hg small room a =
      ⟨b.port.val,u.val%copies,b.offset,b.span,b.target,b.displacement⟩ := by
  intro b
  have parts := teamBlocks_coordinates groups copies count u
  have first := congrArg Prod.fst parts
  have second := congrArg Prod.snd parts
  change ((teamBlocks groups copies count) u).1.val = _ at first
  change ((teamBlocks groups copies count) u).2.val = _ at second
  cases h : a.kind with
  | zero | «free» =>
    simp [b,item,copyRow,h,Item.target,finProdFinEquiv_apply_val,first,second,Nat.mul_comm,Nat.add_comm]
  | cable side c =>
    cases side <;> simp [b,item,copyRow,h,Item.target,Layer.edgeEnd,finProdFinEquiv_apply_val,first,second,Nat.mul_comm,Nat.add_comm]

/-- The exact interval installed at one reserved public address. -/
noncomputable def slot (count : groups*copies=R+1) (old : ℕ) (hg : 0<g) (small : g≤link)
    (room : r*(2*field+R*link)≤V*g) (i : Fin (6*(R+1)*V)) :
    Option (Item (groups*V) (old+4*(R+1)*V) ((R+1)*V)) :=
  let a := (ordinal R V).symm i
  ((runs (r:=r) (w:=field) a.1 a.2.1.val hg small)[a.2.2.val]?).map (item count a.1 a.2.1 old hg small room)

/-- Each of the six fixed probes reads exactly the corresponding `copyRows` entry. -/
theorem slot_metadata (count : groups*copies=R+1) (old : ℕ) (hg : 0<g) (small : g≤link)
    (room : r*(2*field+R*link)≤V*g) (u : Fin (R+1)) (v : Fin V) (j : Fin 6) :
    (slot count old hg small room (ordinal R V (u,v,j))).map (fun b =>
      CopyRow.mk b.port.val (u.val%copies) b.offset b.span b.target b.displacement) =
      (copyRows u v copies old hg small room)[j.val]? := by
  unfold slot
  rw [Equiv.symm_apply_apply]
  simp only [copyRows,List.getElem?_map,Option.map_map]
  have h : (fun b => CopyRow.mk b.port.val (u.val%copies) b.offset b.span b.target b.displacement) ∘
      item count u v old hg small room = copyRow u v copies old hg small room := by
    funext a
    exact (item_metadata count u v old hg small room a).symm
  rw [h]

/-- Physical input wires for the old port owner and start, and the new
endpoint start. All three banks use most-significant-first words. -/
structure Inputs (σ : Type*) (p m n w : ℕ) where
  /-- Public bits of the original host site number for each old port. -/
  owner : Fin p → Fin w → σ
  /-- Public bits of the within-site base address of each old port. -/
  oldStart : Fin p → Fin w → σ
  /-- Public bits of the new within-site base address of each cable end or port. -/
  newStart : End m n → Fin w → σ

variable {σ : Type*} {p m n w slots : ℕ} [Fintype σ] (f : Inputs σ p m n w)

/-- The actual source site and interval obtained from the addressed bit columns. -/
def Inputs.parsed (x : σ → Bool) (a : Item p m n) : Parsed :=
  ⟨value (x ∘ f.owner a.port),⟨value (x ∘ f.oldStart a.port)+a.offset,a.span,
    a.endpoint.map fun e => value (x ∘ f.newStart e)+a.displacement⟩⟩

/-- The interval widths and both addressed starts are representable in the public word. -/
def Inputs.Fits (x : σ → Bool) (a : Item p m n) : Prop :=
  value (x ∘ f.oldStart a.port)+a.offset < 2^w ∧ a.span < 2^w ∧
    ∀ e, a.endpoint=some e → value (x ∘ f.newStart e)+a.displacement < 2^w

private def lit (v : ℕ) (j : Fin w) : Expr σ := .const (v.testBit (w-1-j.val))

private def plus (v : Fin w → σ) (a : ℕ) := addWord (fun j => .input (v j)) (lit a)

private def scalar (a : Item p m n) (k : Fin 4) : Fin w → Expr σ :=
  ![(fun j => .input (f.owner a.port j)),plus (f.oldStart a.port) a.offset,lit a.span,
    (match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement)] k

private def expr (rows : Fin slots → Option (Item p m n)) : Pin slots w → Expr σ
  | (i,c) => match rows i with
    | none => .const false
    | some a => match c with
      | .inl false => .const (decide (0<a.span))
      | .inl true => .const a.endpoint.isSome
      | .inr (k,j) => scalar f a k j

/-- Actual shared Boolean circuit. Each scalar is a selection or one
ordinary word addition with a static lane offset. -/
noncomputable def frame (rows : Fin slots → Option (Item p m n)) : Frame σ (Pin slots w) :=
  (Frame.initial id).step (expr f rows)

private theorem eval_expr (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) (i : Pin slots w) :
    (frame f rows).eval x i = (expr f rows i).eval x := by
  have h : (Frame.initial (id : σ → σ)).eval x = x := funext (Frame.initial_eval id x)
  simp only [frame,Frame.step_eval,h]

omit [Fintype σ] in
private theorem plus_size (v : Fin w → σ) (a : ℕ) (j : Fin w) : (plus v a j).size ≤ 16*w+22 :=
  sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) _

/-- All probes cost linearly in the number of rows and quadratically in
the word width, including every inactive slot. -/
theorem frame_size (rows : Fin slots → Option (Item p m n)) :
    (frame f rows).size ≤ slots*(2+4*w)*(16*w+22) := by
  have each (i : Pin slots w) : (expr f rows i).size ≤ 16*w+22 := by
    obtain ⟨r,b|⟨k,j⟩⟩ := i
    · cases h : rows r <;> cases b <;> simp [expr,h,StatementCircuit.Expr.size]
    · cases h : rows r with
      | none => simp [expr,h,StatementCircuit.Expr.size]
      | some a =>
        simp only [expr,h]
        fin_cases k <;> first | exact plus_size .. | (change 1≤16*w+22; omega) | skip
        change ((match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement) j).size ≤ _
        cases a.endpoint <;> first | exact plus_size .. | (change 1≤16*w+22; omega)
  simpa only [frame,Frame.initial_size,zero_add,Pin,Column,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_sum] using Frame.step_size_le (Frame.initial (id : σ → σ)) (expr f rows) _ each

/-- The active flag is precisely a present interval of positive width. -/
theorem active_iff (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) (i : Fin slots) :
    active ((frame f rows).eval x) i = true ↔ ∃ a, rows i=some a ∧ 0<a.span := by
  cases h : rows i <;> simp [active,eval_expr,expr,h,StatementCircuit.Expr.eval]

omit [Fintype σ] in
private theorem lit_value (x : σ → Bool) (a : ℕ) (fit : a<2^w) : wordValue x (lit (w:=w) a) = a :=
  (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt fit)

omit [Fintype σ] in
private theorem plus_value (x : σ → Bool) (v : Fin w → σ) (a : ℕ) (fit : value (x ∘ v)+a<2^w) :
    wordValue x (plus v a) = value (x ∘ v)+a := by
  have constant := lit_value x a ((Nat.le_add_left _ _).trans_lt fit)
  have sum := addWord_value x (fun j => .input (v j)) (lit a) (by rw [constant]; exact fit)
  change wordValue x (addWord _ _) = wordValue x (fun j => .input (v j)) + a
  simpa only [constant] using sum

/-- For every true address the four emitted words give the actual source
site and the two within-site intervals. -/
theorem parse_eq (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) {i : Fin slots} {a : Item p m n}
    (row : rows i = some a) (fit : f.Fits x a) : parse ((frame f rows).eval x) i = f.parsed x a := by
  have field (j : Fin 4) : word (fun c => (frame f rows).eval x (i,c)) j = wordValue x (scalar f a j) := by
    simp [word,eval_expr,expr,row,wordValue]
  have fst := plus_value x (f.oldStart a.port) a.offset fit.1
  have width := lit_value (w:=w) x a.span fit.2.1
  have owner : word (fun c => (frame f rows).eval x (i,c)) 0 = value (x ∘ f.owner a.port) := (field 0).trans rfl
  have off : word (fun c => (frame f rows).eval x (i,c)) 1 = value (x ∘ f.oldStart a.port)+a.offset :=
    (field 1).trans fst
  have span : word (fun c => (frame f rows).eval x (i,c)) 2 = a.span := (field 2).trans width
  have flag : (frame f rows).eval x (i,.inl true) = a.endpoint.isSome := by simp [eval_expr,expr,row,StatementCircuit.Expr.eval]
  simp only [parse,parseRow,owner,off,span,flag,Inputs.parsed]
  cases ht : a.endpoint with
  | none => rfl
  | some e =>
    have src := plus_value x (f.newStart e) a.displacement (fit.2.2 e ht)
    have last := field 3
    change _ = wordValue x (match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement) at last
    rw [ht] at last
    simp only [last,src,Option.isSome_some,ite_true,Option.map_some]

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeSource

/-! # The source sections used before exterior compression

The supplemental writer reads the original counts and patches four chunk
descriptors. Its successor reads the chunk sources together with the true
occupied exterior spans. The possibly vacant logical exterior lanes need
no physical content for the descriptor and chunk readback proved here.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellPacket CellSparse CellSparse.Packet CellPacket.Supplement CellPacket.Supplement.Batch

/-- View of the original placement restricted to the geometric and private
chunk sections, before the exterior writer publishes its separate encoding. -/
def chunkPlacement {Site : Type} (p : Placed Site) : Placed Site := {p with external := []}

/-- The actual seven-word task, four control words, geometry section and
returned sidecar counts give every scalar read by the supplemental writer. -/
theorem merge_stored {Site : Type} {w table controls i : ℕ} (o : Owned Site) (m : Memory w)
    (task : o.typed.Stored m table i)
    (control : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (tailBase : readings m (o.layout.tail+1)=o.geometry)
    (tailLength : readings m (o.layout.tail+2)=1+(o.placed.rows.flatMap record).length+o.layout.reportWords)
    (privateCount : readings m o.layout.counters=o.extra.length)
    (privateWords : readings m (o.layout.counters+1)=(o.extra.flatMap record).length)
    (endPrefix : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail)
    (geometry : WordsAt (readings m) o.geometry (fieldList record o.placed.rows++fieldList vector o.placed.reports)) :
    Stored o.cell table controls i m := by
  have h := geometry ⟨0,by simp [fieldList]⟩
  refine ⟨tailEnd_of_taskRow m o.placed o.layout o.geometry o.callRow o.extra endPrefix task,
    control ⟨0,by simp⟩,control ⟨1,by simp⟩,control ⟨2,by simp⟩,control ⟨3,by simp⟩,
    tailBase,tailLength,?_,privateCount,privateWords⟩
  simpa [fieldList,Owned.cell,measured] using h

/-- Original scalar and section words at one actual owned supplemental row. -/
structure MergeFields {w : ℕ} {Site : Type} (o : Owned Site) (table controls i : ℕ) (m : Memory w) : Prop where
  /-- The original seven-word task header as published by the owner scan. -/
  task : o.typed.Stored m table i
  /-- Four indirect controls of this same original row. -/
  control : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords]
  /-- Base of the original record and report geometry. -/
  tailBase : readings m (o.layout.tail+1)=o.geometry
  /-- Length of the original unmerged geometric tail section. -/
  tailLength : readings m (o.layout.tail+2)=1+(o.placed.rows.flatMap record).length+o.layout.reportWords
  /-- Sidecar scanner's actual record count. -/
  privateCount : readings m o.layout.counters=o.extra.length
  /-- Sidecar scanner's actual scalar-word count. -/
  privateWords : readings m (o.layout.counters+1)=(o.extra.flatMap record).length
  /-- The control's report word count comes from its geometric report fields. -/
  reports : o.layout.reportWords=(fieldList vector o.placed.reports).length
  /-- The first supplemental descriptor follows the original opaque chunks. -/
  prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail
  /-- All four original chunk-source sections, including the real private boxes. -/
  original : Original (chunkPlacement o.placed) o.layout o.geometry o.extra m
  /-- Scalar arithmetic of the fixed merge row fits. -/
  room : Room o.cell w
  /-- This cell's merged count lives outside its four rewritten descriptors. -/
  separate : o.layout.merged<o.layout.tail ∨ o.layout.tail+12≤o.layout.merged

/-- Chronological separation of the actual original and patched sections and
the seven-word task table. Only descriptor and chunk addresses occur. -/
structure MergeRanges {Site : Type} (owned : ℕ → Owned Site) (count table controls : ℕ) : Prop where
  /-- The ten scalar operands of each later merge row survive earlier patches. -/
  scanReads : ∀ i < count, ∀ j < i, ∀ a ∈ (owned i).cell.sources table controls i, (owned j).cell.Outside a
  /-- The original chunks stay readable through their own merge iteration. -/
  originals : ∀ i < count, ∀ k ≤ i, ∀ a, originalSource (chunkPlacement (owned i).placed)
    (owned i).layout (owned i).geometry (owned i).extra a → (owned k).cell.Outside a
  /-- Once the four descriptors are patched, later rows leave the initializer's
  descriptors and actual chunks intact. -/
  patched : ∀ i < count, ∀ k, i<k → k<count → ∀ a,
    (⟨Supplement.task (owned i).layout (chunkPlacement (owned i).placed) (owned i).geometry (owned i).extra,
      (owned i).callRow⟩ : TypedBatch.Task).SourceAt table i a → (owned k).cell.Outside a
  /-- Every seven-word task header survives the whole merge. -/
  taskRows : ∀ i < count, ∀ k < count, ∀ j < 7, (owned k).cell.Outside (table+7*i+j)

/-- Decode every original scalar from the physical merge source. -/
theorem MergeFields.scalar {w table controls i : ℕ} {Site : Type} {o : Owned Site} {m : Memory w}
    (h : MergeFields o table controls i m) : Stored o.cell table controls i m :=
  merge_stored o m h.task h.control h.tailBase h.tailLength h.privateCount h.privateWords h.prefixEnd h.original.geom

/-- Actual geometric and original opaque sources at the next sparse writer's
typed row after all the supplemental patches. -/
theorem MergeRanges.sources {w table controls count : ℕ} {Site : Type} {owned : ℕ → Owned Site}
    (ranges : MergeRanges owned count table controls) (m : Memory w)
    (fields : ∀ i < count, MergeFields (owned i) table controls i m) (i : ℕ) (hi : i<count) :
    let t := (owned i).typed
    let mt := written m (fun j => (owned j).cell) count
    t.Stored mt table i ∧ WordsAt (readings mt) t.cell.descriptorBase (CellPacket.descriptors t.cell.chunks) ∧
      ∀ c ∈ t.cell.chunks, c.Stored (readings mt) := by
  let h := fields i hi
  exact patchedMetadata m owned i hi h.task h.scalar h.room h.reports h.prefixEnd h.original h.separate
    (ranges.originals i hi) (ranges.patched i hi) (ranges.taskRows i hi)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomSiteForced

/-! # A passing original site has exactly its extracted fine wire assignment

The actual private truth tables supply the fine-to-public equalities and fine
padding tests. Public ties identify the copy-major staged inputs with the
true grouped cable and port slices. The supplemental rows identify the report
lanes with the compact external guesses. This derives the full work-slab
condition from the checked record interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "rows₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Canonical single-copy public input read from the actual repeated cable or grouped
port in the current site's physical incidence suffix. -/
noncomputable def copyInput (copies stride : ℕ) (bank : ℕ → Bool) (i : Fin copies) (k : Fin (incoming G v)) : Bool :=
  bank (copies*stride+(sourceOrder (BottomRepeat.wide G copies) channelID groupID v
    (BottomRepeat.repeatInput G v copies i ((sourceOrder G channelID groupID v).symm k))).val)

local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- A real accepted original-box call satisfies every lane equation required by the
bijection from original fine wire guesses. The full private work-vector prefix and
current public suffix share the same site-local bank in this statement. -/
theorem accepted_checks (copies capFine capReport cursor : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (i : Fin copies) :
    let s := s₀ capFine capReport hf hc
    let input := slice₀ copies s.stride bank i
    ((birth copies capFine capReport).observe bank).isSome = true →
    (∀ r ∈ reportRows 0 s.orig capReport copies cursor fs, r.Valid boxes bank) →
    s.Checks (fun k => bank (i.val*s.stride+k)) (fun k => input (fineIndex k)) input
      (fun k => bank (cursor+k.val*copies+i.val)) := by
  intro s input pass supplemental
  let raw := rows₀ capFine capReport
  have h := (BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride raw bank).mp pass
  have rowOK := h.2 i.val i.isLt
  have hs : s.stride = bottomStride s.orig capReport := rfl
  have sc : s.capFine = capFine := rfl
  have su : s.used = count fs := rfl
  have inputRead (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input j := by
    have hj := BottomRepeat.tie_reads G channelID groupID v copies capFine s.stride [raw] bank h.1 i
      ((sourceOrder G channelID groupID v).symm j)
    rw [(sourceOrder G channelID groupID v).apply_symm_apply] at hj
    exact hj
  have tiesOK : (fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).all
      (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro f hm
    apply rowOK
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have zerosOK : (fineZeros (GridBoxes.stride N cell v) capFine).all
      (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro f hm
    apply rowOK
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  have hu := (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID v
    capFine (i.val*s.stride) i.val bank).mp tiesOK
  have hz := (fineZeros_pass (GridBoxes.stride N cell v) capFine (i.val*s.stride) i.val bank).mp zerosOK
  have reports := (reportRows_valid bank boxes 0 s.orig capReport copies cursor fs s.reportFits).mp supplemental i.val i.isLt
  refine ⟨fun j => (hu j).trans (by simpa only [Nat.add_assoc] using inputRead (fineIndex j)),
    hz,fun j => by simpa only [sc,Nat.add_assoc] using inputRead j,?_,?_⟩
  · intro j
    have hj : j.val < count fs := j.isLt
    have hh := reports j.val (lt_of_lt_of_le hj s.reportFits)
    simpa only [hs,stageValue,ite_eq_left hj,Nat.zero_add,Nat.add_assoc] using hh
  · intro k hk
    have hc' : count fs ≤ capReport := s.reportFits
    have hk' : count fs+k < capReport := by change k < capReport-count fs at hk; omega
    have hh := reports (count fs+k) hk'
    simpa only [hs,su,stageValue,Nat.not_lt.mpr (Nat.le_add_right (count fs) k),ite_false,
      Nat.zero_add,Nat.add_assoc] using hh

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end
