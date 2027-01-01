module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0193
public import OAI.Computability.BorderVNP.PlaneProof.S0121
public import OAI.Computability.BorderVNP.PlaneProof.S0210
public import OAI.Computability.BorderVNP.PlaneProof.S0150

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyMaterializeLoop

/-! # Execution of the complete native sparse record producer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyMaterialize

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- All physical source words referred to by this operand lie before a fresh output bank. -/
def Operand.before (o : Operand) (limit : ℕ) : Prop :=
  o.offsetAddr < limit ∧ o.placeAddr < limit ∧ o.digitsAddr+o.digits.length ≤ limit ∧
    ∀ r ∈ o.digits, r.1 < limit

/-- A consecutive input descriptor region and its separate indirect sources. -/
def supplied (m : Memory w) (limit : ℕ) : ℕ → List Operand → Prop
  | _, [] => True
  | p, o::os => p+5 ≤ limit ∧ o.before limit ∧ o.resident m p ∧ o.fits w ∧ supplied m limit (p+5) os

private theorem refs_congr (m m' : Memory w) (limit p : ℕ) (xs : List (ℕ × Bool))
    (he : ∀ a < limit, m' a = m a) (hr : digitRefsAt m p xs) (hp : p+xs.length ≤ limit)
    (hv : ∀ r ∈ xs, r.1 < limit) : digitRefsAt m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨a,b⟩ := r
    simp only [List.length_cons] at hp
    refine ⟨(congrArg Fin.val (he _ (by omega))).trans hr.1,
      (congrArg Fin.val (he _ (hv _ List.mem_cons_self))).trans hr.2.1,
      ih _ hr.2.2 (by omega) (fun x hx => hv x (.tail _ hx))⟩

private theorem supplied_congr (m m' : Memory w) (limit p : ℕ) (xs : List Operand)
    (he : ∀ a < limit, m' a = m a) (h : supplied m limit p xs) : supplied m' limit p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨hp,ho,hr,hf,ht⟩ := h
    refine ⟨hp,ho,?_,hf,ih _ ht⟩
    obtain ⟨a,b,c,d,e,f,g,r⟩ := hr
    obtain ⟨hOff,hPlace,hDigits,hRefs⟩ := ho
    refine ⟨?_,?_,?_,?_,?_,?_,?_,refs_congr m m' limit _ _ he r hDigits hRefs⟩
    all_goals rwa [he _ (by omega)]

/-- Successive writes in the exact two-word layout read by the scatter routine. -/
def storeAll (m : Memory w) : ℕ → List Operand → Memory w
  | _, [] => m
  | dst, o::os => storeAll (storePair m dst o.pair) (dst+2) os

/-- Source addresses and earlier output records survive every remaining write. -/
theorem storeAll_before (m : Memory w) (dst i : ℕ) (os : List Operand) (hi : i < dst) :
    storeAll m dst os i = m i := by
  induction os generalizing m dst with
  | nil => rfl
  | cons o os ih =>
    rw [storeAll,ih _ _ (by omega)]
    simp [storePair,Function.update_of_ne (by omega : i ≠ dst+1),Function.update_of_ne hi.ne]

/-- The emitted dynamic words can be passed directly to the previously verified
native scatter routine. -/
theorem storeAll_recordsAt (m : Memory w) (dst : ℕ) (os : List Operand)
    (hf : ∀ o ∈ os, o.fits w) :
    DiagonalTallyScatter.RecordsAt (storeAll m dst os) dst (os.map Operand.pair) := by
  induction os generalizing m dst with
  | nil => trivial
  | cons o os ih =>
    have h := hf o List.mem_cons_self
    refine ⟨?_,?_,ih _ _ (fun x hx => hf x (.tail _ hx))⟩
    · rw [storeAll,storeAll_before _ _ _ _ (by omega)]
      simp [storePair,word_val _ _ h.1]
    · rw [storeAll,storeAll_before _ _ _ _ (by omega)]
      simp [storePair,word_val _ _ h.2.2]

/-- An actual run of the materializer loop, using one shared instruction table for all
rows. Its work is linear in the number of rows and the number of reached bit addresses. -/
theorem loop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (os : List Operand) (p stop dst limit : ℕ) (hs : ready s p stop dst)
    (hr : supplied m limit p os) (hsep : limit ≤ dst) (hend : p+5*os.length = stop)
    (hroom : dst+2*os.length < 2^w) :
    ∃ es t, Runs pub mac loop s m es t (storeAll m dst os) ∧
      traceCost es ≤ 21*os.length+8*(os.map fun o => o.digits.length).sum+1 ∧
      ready t stop stop (dst+2*os.length) := by
  induction os generalizing s m p dst with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hend
    refine ⟨_,s,.whileDone (by change ¬(s 40).val < (s 41).val; rw [hs.1,hs.2.1,hend]; omega),?_,?_⟩
    · simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
    · simpa [hend] using hs
  | cons o os ih =>
    obtain ⟨_,_,resident,fits,tail⟩ := hr
    have hstop : stop < 2^w := hs.2.1 ▸ (s 41).isLt
    simp only [List.length_cons,Nat.mul_succ] at hend hroom
    obtain ⟨a,t,ra,ha,ht⟩ := body_runs pub mac s m o p stop dst hs resident fits (by omega) (by omega)
    have keep (i : ℕ) (hi : i < limit) : storePair m dst o.pair i = m i := by
      simp [storePair,Function.update_of_ne (by omega : i ≠ dst+1),Function.update_of_ne (by omega : i ≠ dst)]
    have updated := supplied_congr m _ limit (p+5) os keep tail
    obtain ⟨b,z,rb,hb,hz⟩ := ih t (storePair m dst o.pair) (p+5) (dst+2) ht updated
      (by omega) (by omega) (by omega)
    refine ⟨_,z,.whileStep (by change (s 40).val < (s 41).val; rw [hs.1,hs.2.1]; omega) ra rb,?_,?_⟩
    · change 1+traceCost (a++b) ≤ _
      rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add]
      omega
    · simpa only [List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz

private theorem supplied_fits (m : Memory w) (limit p : ℕ) (os : List Operand)
    (hs : supplied m limit p os) (o : Operand) (ho : o ∈ os) : o.fits w := by
  induction os generalizing p with
  | nil => simp at ho
  | cons x xs ih =>
    rcases List.mem_cons.mp ho with rfl | h
    · exact hs.2.2.2.1
    · exact ih _ hs.2.2.2.2 h

/-- The directory points to this team's *delivered* metadata and the destination bank. -/
def frameAt (pub : Arg → Word w) (m : Memory w) (p dst n : ℕ) : Prop :=
  (m ((pub 0).val+44)).val = p ∧ (m ((pub 0).val+34)).val = dst ∧ (m ((pub 0).val+35)).val = n

/-- Execute the actual directory loader, the whole descriptor loop and all output writes. -/
theorem materialize_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (os : List Operand) (p dst limit : ℕ) (hf : frameAt pub m p dst os.length)
    (hs : supplied m limit p os) (hsep : limit ≤ dst) (hdir : (pub 0).val+44 < 2^w)
    (hin : p+5*os.length < 2^w) (hout : dst+2*os.length < 2^w) :
    ∃ es t, Runs pub mac materialize s m es t (storeAll m dst os) ∧
      traceCost es ≤ setup.slots+21*os.length+8*(os.map fun o => o.digits.length).sum+1 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      DiagonalTallyScatter.RecordsAt (storeAll m dst os) dst (os.map Operand.pair) := by
  obtain ⟨hp,hd,hn⟩ := hf
  have hw : w ≠ 0 := by intro hh; subst w; simp at hdir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [setup,readFrame,Code.block,Code.evalNat,Code.safeReadOnly,readings,Function.update,addressOp,
      addressOpFits,hp,hn,Nat.mul_comm os.length 5,hw]; omega
  obtain ⟨a,t,ra,ha,ht⟩ := Code.runReadOnly setup pub mac m s safe
  have loaded : ready t p (p+5*os.length) dst := by
    change readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 63 = _
    rw [ht]
    simp [setup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,hp,hd,hn,Nat.mul_comm]
  obtain ⟨b,z,rb,hb,_⟩ := loop_runs pub mac t m os p _ dst limit loaded hs hsep rfl hout
  have run := ra.seq rb
  refine ⟨_,z,run,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary materialize = true by decide) run,
    storeAll_recordsAt m dst os (supplied_fits m limit p os hs)⟩
  rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
  omega

end DiagonalTallyMaterialize

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketTable

/-! # The fixed directory of all cube table positions

The input to the lookup has a fixed-width selector, a fixed-width vertex and the
padded digits of the selected local row. Padding uses literal zero. Consequently
one finite integer table suffices for all packets and every input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open DiagonalTallyGather VPVNP.BurstRAM VPVNP.TapeWord

variable {n b h K s : ℕ}

private theorem exists_width_bound {α : Type*} [Fintype α] (f : α → ℕ) : ∃ M, ∀ x, f x ≤ M :=
  ⟨Finset.univ.sup f,fun x => Finset.le_sup (f := f) (Finset.mem_univ x)⟩

private noncomputable def rowBound (n b h K s : ℕ) :
    {M : ℕ // ∀ (u : Selector n K h) (v : Vertex (n+1)), rowWidth u v b s ≤ M} :=
  let ex := exists_width_bound (fun z : Selector n K h × Vertex (n+1) => rowWidth z.1 z.2 b s)
  ⟨ex.choose,fun u v => ex.choose_spec (u,v)⟩

/-- Fixed width for any selected local row in this cube identity. -/
noncomputable def maximumWidth (n b h K s : ℕ) : ℕ := (rowBound n b h K s).val

theorem rowWidth_le (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    rowWidth u v b s ≤ maximumWidth n b h K s := (rowBound n b h K s).property u v

/-- Literal code bits in decreasing significance order, for a fixed finite set. -/
noncomputable def prefixDigits {α : Type*} [Fintype α] (order : α ≃ Fin (Fintype.card α))
    (a : α) : List Bool :=
  (wordBits (⟨(order a).val,(order a).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ :
    Word (Nat.clog 2 (Fintype.card α)))).reverse

/-- The bit count of every selector prefix is exactly the manuscript's §8 selector cost. -/
theorem selector_prefix_width (n K h : ℕ) :
    Nat.clog 2 (Fintype.card (Selector n K h)) =
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  simp [Selector,VPVNP.MotifWidths.selectorBits]

/-- All raw bits named by the native selected-ID lookup at this vertex. -/
noncomputable def lookupDigits
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) : List Bool :=
  prefixDigits sel e.1 ++ prefixDigits vertex e.2.1 ++
    List.replicate (maximumWidth n b h K s - rowWidth e.1 e.2.1 b s) false ++
      physicalDigits e.1 e.2.1 e.2.2

private theorem readDigits_shift (a : ℕ) (bs : List Bool) :
    readDigits a bs = a*2^bs.length+readDigits 0 bs := by
  induction bs generalizing a with
  | nil => simp [readDigits]
  | cons b bs ih =>
    change readDigits (a+a+b.toNat) bs = a*2^(bs.length+1)+readDigits (0+0+b.toNat) bs
    rw [ih,ih (0+0+b.toNat),pow_succ]; ring

private theorem readDigits_append (a : ℕ) (xs ys : List Bool) :
    readDigits a (xs++ys) = readDigits a xs*2^ys.length+readDigits 0 ys := by
  rw [readDigits,List.foldl_append]
  exact readDigits_shift _ _

private theorem readDigits_zeros (len : ℕ) : readDigits 0 (List.replicate len false) = 0 := by
  induction len with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,readDigits] using ih

private theorem readDigits_prefix {α : Type*} [Fintype α] (order : α ≃ Fin (Fintype.card α)) (a : α) :
    readDigits 0 (prefixDigits order a) = (order a).val := by
  rw [prefixDigits,readDigits_reverse,value_wordBits]

/-- Position in the finite directory indexed by selector, vertex and local row. -/
noncomputable def lookupIndex
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) : ℕ :=
  ((sel e.1).val*2^Nat.clog 2 (Fintype.card (Vertex (n+1))) + (vertex e.2.1).val) *
    2^maximumWidth n b h K s + (rowIndex e.1 e.2.1 b s e.2.2).val

/-- Native high-to-low accumulation of the actual argument bits gives the precise table address. -/
theorem lookupDigits_index
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) :
    readDigits 0 (lookupDigits sel vertex e) = lookupIndex sel vertex e := by
  have h := rowWidth_le e.1 e.2.1 b s
  have hl : (physicalDigits e.1 e.2.1 e.2.2).length = rowWidth e.1 e.2.1 b s := by
    simp [physicalDigits]
  rw [lookupDigits,readDigits_append,readDigits_append,readDigits_append,
    readDigits_prefix,readDigits_prefix,readDigits_zeros,physicalDigits_index,
    Nat.add_zero,List.length_replicate,hl,lookupIndex]
  rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel h]
  simp [prefixDigits]

private theorem split_digits {x y i j cap : ℕ} (hi : i < cap) (hj : j < cap)
    (he : x*cap+i = y*cap+j) : x = y ∧ i = j := by
  have hc : 0 < cap := Nat.zero_lt_of_lt hi
  have rem := congrArg (· % cap) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at rem
  exact ⟨Nat.eq_of_mul_eq_mul_right hc (Nat.add_right_cancel (rem ▸ he)),rem⟩

/-- Two distinct table positions never alias, even if the table assigns them equal
scalars or the supplied edge has width zero. -/
theorem lookupIndex_injective
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) :
    Function.Injective (lookupIndex (b := b) (s := s) sel vertex) := by
  rintro ⟨u,v,x⟩ ⟨t,z,y⟩ he
  have width (u : Selector n K h) (v : Vertex (n+1)) (x : Row (b := b) (s := s) u v) :
      (rowIndex u v b s x).val < 2^maximumWidth n b h K s :=
    (rowIndex u v b s x).isLt.trans_le (Nat.pow_le_pow_right (by decide) (rowWidth_le u v b s))
  obtain ⟨hp,hr⟩ := split_digits (width u v x) (width t z y) he
  have vertexBound (v : Vertex (n+1)) :=
    (vertex v).isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  obtain ⟨hu,hv⟩ := split_digits (vertexBound v) (vertexBound z) hp
  have eu : u = t := sel.injective (Fin.ext hu)
  have ev : v = z := vertex.injective (Fin.ext hv)
  subst t; subst z
  have er := (rowIndex u v b s).injective (Fin.ext hr)
  subst y; rfl

/-- A fixed table of small natural IDs for the physical cube identity. It depends on the
identity and the two finite orders, and can be shared by all dynamic packet instances. -/
noncomputable def idTable
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1))))
    (id : TableEntry n b h K s → ℕ) (k : ℕ) : ℕ := by
  classical
  exact if he : ∃ e, lookupIndex sel vertex e = k then id he.choose else 0

/-- Reading that table with the exact incident arguments retrieves their designated ID. -/
theorem idTable_lookup
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1))))
    (id : TableEntry n b h K s → ℕ) (e : TableEntry n b h K s) :
    idTable sel vertex id (readDigits 0 (lookupDigits sel vertex e)) = id e := by
  classical
  let ex : ∃ q : TableEntry n b h K s, lookupIndex sel vertex q = lookupIndex sel vertex e := ⟨e,rfl⟩
  rw [lookupDigits_index,idTable,dite_eq_left ex]
  exact congrArg id (lookupIndex_injective sel vertex ex.choose_spec)

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionImageReturns

/-! # Physical transmission histories for the actual scheduler image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- On the physical table constructed by the scheduler, returns of the complete
transmission program are in bijection with the locally guessed slot words whose
remote sends match the true source and link words. The scheduler image supplies
the directory reads and every endpoint address calculation. -/
theorem image_sender_equiv {w : ℕ} {l : TableLayout} {row : ℕ → TableRow}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m))
    (al : l.Allocated w) (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (directory : ∀ i < l.count,
      (tableRange l m i).directorySeparated (directoryFrame pub m 0) l)
    (sep : ∀ i < l.count,
      (tableRange l m i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < l.count,
      (tableRange l m i).selected (directoryFrame pub m 0) = some (some .sendData) →
        (tableRange l m i).source.val+(tableRange l m i).width.val ≤ 2^w) :
    let team := directoryFrame pub m 0
    let rows := tableRange l m
    ∃ E : SenderWords rows pub m ≃ TableReturn pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows team pub m (decodeChoices rows team (List.ofFn b.val)) l.count ∧
      traceCost (E b).val.1 ≤ 256*(1+l.count+∑ i ∈ Finset.range l.count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  let rows := tableRange l m
  have count := image_count image al pub hf loaded
  have inside {i : ℕ} (hi : i < (directoryFrame pub m 13).val) : i < l.count := count ▸ hi
  have a := Schedule.of_table image al pub hf loaded f frame fit teams capacity
  have h := scheduled_sender_equiv rows pub macros m s a
    (fun _ hi => ScheduledRange.of_table image al rowsFit initial f teams (inside hi))
    (fun _ hi => tableRange_valid_kind image al rowsFit initial (inside hi))
    (fun i hi => sep i (inside hi)) (fun i hi => sourceFit i (inside hi))
    (image_directory image al pub hf loaded directory)
  simpa only [count] using h

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterEnd

/-! # Skipping empty, internal and nonowned cable intervals before the bit traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The two directory comparisons and the owner test precede the physical bit loop. -/
def visit (side : Bool) : Code := .seq readRow (.ifEq 15 0 .nop (.ifEq 31 32 .nop
  (.seq (readOwner side) (.ifEq 35 29 (.seq (cache side) scatterBits) .nop))))

/-- Constant upper bound for reading one endpoint, with no contribution from its bit span. -/
def visitOverhead (side : Bool) := readRow.slots+(readOwner side).slots+(cache side).slots+6

private theorem branch {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {ticks : ℕ} {P : NatState → Prop} (x y : Reg)
    (h : BoundedRun pub macros (if s x = s y then a else b) s m ticks P) :
    BoundedRun pub macros (.ifEq x y a b) s m (1+ticks) P := by
  obtain ⟨es,t,mt,r,hc,hp⟩ := h
  exact ⟨_,t,mt,Runs.ifEq r, (show 1+traceCost es ≤ 1+ticks from Nat.add_le_add_left hc 1),hp⟩

private def Restored (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 13 = i ∧ z.mem = l.copyEnd before mem i side

private theorem inactive {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i) (hm : readings m = mem)
    (hn : ¬l.Owned before i side) {ticks : ℕ} (room : 1 ≤ ticks) :
    BoundedRun pub macros .nop s m ticks (Restored l before mem i side) := by
  apply ((Code.nop).runFixed pub macros s m trivial).mono room
  rintro _ rfl
  refine ⟨ready,idx,?_⟩
  change readings m = _
  funext a
  simp [Layout.copyEnd,hn,hm]

private theorem owned_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before mem : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (owner : Owner l before i side (.ofWords s m))
    (hm : readings m = mem) (frozen : l.Frozen before mem) (yes : l.Owned before i side) :
    BoundedRun pub macros (.seq (cache side) scatterBits) s m
      ((cache side).slots+(2+l.bits before i side*(scatterStep.slots+1))) (Restored l before mem i side) := by
  have fr : l.Frozen before (readings m) := hm.symm ▸ frozen
  have c := run_cache pub macros l before fit hi side s m owner fr yes
  apply c.seq
  intro u mu hu
  let f := l.cached before i side
  have sep (j : ℕ) (hj : j < f.width) := fit.source_outside hi yes j hj
  have inner := run_scatterBits pub macros f (fit.cached hi yes) sep u mu hu.2.2.1
  apply inner.mono (by simp [Layout.bits,yes,f,Layout.cached])
  rintro z ⟨kept,_,hz⟩
  refine ⟨fun j hj => (kept j (by omega) (by intro e; subst j; norm_num at hj)).trans (hu.1 j hj),
    (kept 13 (by decide) (by decide)).trans hu.2.1,?_⟩
  have he : readings mu = mem := (show readings mu = readings m from hu.2.2.2).trans hm
  exact hz.trans ((congrArg (fun m' => f.image m' f.width) he).trans (frozen.image_eq hi yes))

/-- One physical endpoint requires bounded metadata time and one constant-cost bit copy per
owned bit. Internal cables, padding rows and foreign cells incur only metadata time. -/
theorem run_visit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros (visit side) s m (visitOverhead side+l.bits before i side*(scatterStep.slots+1))
      (fun z => l.Ready z ∧ z.reg 13 = i ∧ z.mem = l.copyEnd before (readings m) i side) := by
  let P := Restored l before (readings m) i side
  let ticks := (cache side).slots+(2+l.bits before i side*(scatterStep.slots+1))
  let go := Code.seq (readOwner side) (.ifEq 35 29 (.seq (cache side) scatterBits) .nop)
  let live := Code.ifEq 31 32 .nop go
  let tail := Code.ifEq 15 0 .nop live
  have run := (run_readRow pub macros l before fit hi s m ready idx frozen).seq
    (b := tail) (t := 1+(1+((readOwner side).slots+(1+ticks)))) (Q := P) (fun u mu hh => by
      have h0 : (u 0).val = 0 := hh.1.ready 0 (by decide)
      have hmem : readings mu = readings m := hh.2
      have fr : l.Frozen before (readings mu) := hmem.symm ▸ frozen
      have width : (u 15).val = l.width before i := hh.1.fields.1
      have src : (u 31).val = l.cell before i false := hh.1.fields.2.1
      have dst : (u 32).val = l.cell before i true := hh.1.fields.2.2
      apply branch 15 0
      by_cases empty : l.width before i = 0
      · rw [ite_eq_left (Fin.ext (width.trans (empty.trans h0.symm)))]
        exact inactive pub macros l before (readings m) i side u mu hh.1.ready hh.1.index hmem
          (fun ho => ho.1 empty) (by omega)
      · rw [ite_eq_right (fun e => empty (width.symm.trans ((congrArg Fin.val e).trans h0)))]
        apply branch 31 32
        by_cases coloc : l.cell before i false = l.cell before i true
        · rw [ite_eq_left (Fin.ext (src.trans (coloc.trans dst.symm)))]
          exact inactive pub macros l before (readings m) i side u mu hh.1.ready hh.1.index hmem
            (fun ho => ho.2.1 coloc) (by omega)
        · rw [ite_eq_right (fun e => coloc (src.symm.trans ((congrArg Fin.val e).trans dst)))]
          apply (run_readOwner pub macros l before fit hi side u mu hh.1 fr empty coloc).seq
          intro v mv hv
          have hmem' : readings mv = readings m := (show readings mv = readings mu from hv.2).trans hmem
          have howner : (v 35).val = l.owner before i side := hv.1.owner
          have hteam : (v 29).val = l.team := hv.1.ready 29 (by decide)
          apply branch 35 29
          by_cases owner : l.owner before i side = l.team
          · rw [ite_eq_left (Fin.ext (howner.trans (owner.trans hteam.symm)))]
            exact owned_run pub macros l before (readings m) fit hi side v mv hv.1 hmem' frozen ⟨empty,coloc,owner⟩
          · rw [ite_eq_right (fun e => owner (howner.symm.trans ((congrArg Fin.val e).trans hteam)))]
            exact inactive pub macros l before (readings m) i side v mv hv.1.ready hv.1.index hmem'
              (fun h => owner h.2.2) (by dsimp [ticks]; omega))
  apply run.mono _ fun _ => id
  dsimp [ticks,visitOverhead]
  omega

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupWeightSchedule

/-! # Composing the sparse weight pass with native least-load assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed group schedule first computes frame 75, then assigns the groups from it. -/
def schedule : Code := program.seq TeamNative.assignGroupsNative

/-- The final physical arrays of the combined schedule. -/
structure ScheduleResult (l : Layout) (teams : TeamNative.Layout) (orig mem : ℕ → ℕ) : Prop where
  /-- Computed joint weights remain available after team assignment. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = l.weight orig s
  /-- Every team holds the exact result of the greedy traversal of these actual weights. -/
  totals : ∀ j : Fin (teams.r+1), mem (teams.totals+j.val) = TeamNative.loads teams.r (l.weight orig) l.groups j
  /-- Every group has the first minimizing team in public order. -/
  owners : ∀ s < l.groups, mem (teams.owners+s) = (TeamNative.owner teams.r (l.weight orig) s).val
  /-- All addresses outside the three output arrays retain their original word. -/
  other : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → (∀ j : Fin (teams.r+1), a ≠ teams.totals+j.val) →
    (∀ s < l.groups, a ≠ teams.owners+s) → mem a = orig a

/-- The finite schedule reads the actual symbol rows and deliveries, builds each
joint group weight and writes the first-minimum owners and resulting team totals. -/
theorem run_schedule {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (teams : TeamNative.Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (room : l.SetupRoom w) (fit : l.Fits w (readings m))
    (al : teams.Allocated w) (frameFit : l.frame+77 < 2^w)
    (frame : teams.Frame l.frame (readings m)) (hg : teams.groups = l.groups)
    (hw : teams.weights = l.weights)
    (sep : ∀ f ∈ ([1,74,75,76,77] : List ℕ), ∀ i < l.groups, l.frame+f ≠ l.weights+i)
    (hsum : ∑ i ∈ Finset.range l.groups, l.weight (readings m) i < 2^w) :
    BoundedRun pub macros schedule s m (ticks l+TeamNative.assignmentTicks teams)
      (fun z => ScheduleResult l teams (readings m) z.mem) := by
  apply (run_program pub macros l s m hf fields room fit).seq
  intro u mu hu
  change Result l (readings m) (readings mu) at hu
  have tf : teams.Frame (readings pub 0) (readings mu) := by
    rw [hf]
    exact ⟨(hu.outside _ (sep 1 (by decide))).trans frame.teamCount,
      (hu.outside _ (sep 74 (by decide))).trans frame.groupCount,
      (hu.outside _ (sep 75 (by decide))).trans frame.weightBase,
      (hu.outside _ (sep 76 (by decide))).trans frame.totalBase,
      (hu.outside _ (sep 77 (by decide))).trans frame.ownerBase⟩
  have run := TeamNative.run_assignGroupsNative pub macros u mu teams (l.weight (readings m))
    al (hf ▸ frameFit) tf (by rw [hg,hw]; exact hu.weights) (hg ▸ hsum)
  apply run.mono le_rfl
  intro z hz
  obtain ⟨_,ht⟩ := hz
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have hi' : i < teams.groups := hg ▸ hi
    exact (ht.other _ (hw ▸ al.weightsTotals i hi') (hw ▸ al.weightsOwners i hi')).trans (hu.weights i hi)
  · rw [← hg]
    exact ht.totals
  · rw [← hg]
    exact ht.owners
  · intro a ha ht' ho
    exact (ht.other a ht' (hg ▸ ho)).trans (hu.outside a ha)

/-- The histogram and least-load scans are entirely deterministic. -/
theorem schedule_deterministic : schedule.deterministic = true := by decide

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionHeaderNative

/-! # The physical block and native copy of the whole common header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {L : WireLayout (R+1) r link}

/-- The list of field bits viewed as one full physical block header. -/
def headerBits {H : ℕ} (bits : List Bool) (fit : bits.length = H) (j : Fin H) : Bool :=
  bits[j.val]'(fit ▸ j.isLt)

/-- The exterior bit assignment for a completely specified common header and demand
payloads. Both legs use the same payload, and every unused exterior wire is zero. -/
noncomputable def exterior (L : WireLayout (R+1) r link) (bits : List Bool) (fit : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Exterior R r link → Bool :=
  L.exteriorEquiv.symm ⟨fun _ => headerBits bits fit,
    fun u _ p => payload (min u p.1) (max u p.1) p.2.val,fun _ => false⟩

/-- Every unordered block actually contains the entire same list, including its branch bit. -/
theorem exterior_header (L : WireLayout (R+1) r link) (bits : List Bool) (fit : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (k : Block (R+1)) :
    (L.exteriorEquiv (exterior L bits fit payload)).broadcast k = headerBits bits fit := by
  simp [exterior]

/-- All physical routing, padding and header clauses hold, and they force this exterior
bit assignment uniquely. This includes an all-zero unit header and payload. -/
theorem exterior_unique (L : WireLayout (R+1) r link) (fixed : Block (R+1)) (bits : List Bool)
    (fit : bits.length = L.header) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    ∀ ext, Checks L.three L.width fixed (headerBits bits fit) high payload (L.exteriorEquiv ext) ↔
      ext = exterior L bits fit payload := by
  have valid : Checks L.three L.width fixed (headerBits bits fit) high payload
      (L.exteriorEquiv (exterior L bits fit payload)) := by
    unfold exterior
    rw [Equiv.apply_symm_apply]
    unfold Checks
    exact ⟨fun _ _ _ _ _ => rfl,rfl,fun _ _ _ _ => rfl,
      fun _ _ p => by simp [otherHop,min_comm,max_comm],fun _ => rfl⟩
  obtain ⟨x,_,unique⟩ := L.existsUnique_exterior fixed (headerBits bits fit) high payload
  exact fun ext => ⟨fun h => (unique ext h).trans (unique _ valid).symm,fun h => h ▸ valid⟩

/-- Read and compare the common bit list from the actual processor fields after
startup. No populated routing-table assumption is needed before these instructions. -/
theorem native_copy (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (bits : List Bool)
    (length : bits.length = L.header) (common : ∀ k, (L.exteriorEquiv ext).broadcast k = headerBits bits length)
    (ibase hbase starbase dst : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 0 < w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (image : (G.transferFrame u L.header dst).At (readings pub) (readings m))
    (fit : (G.transferFrame u L.header dst).Fits w (pub 0).val) :
    let f := G.transferFrame u L.header dst
    BoundedRun pub mac readBroadcast s m f.readTicks (fun z =>
      f.Stable z.reg ∧ z.mem = f.copied (readings m) L.header ∧
      ∀ j : Fin bits.length, z.mem (dst+j.val) = bits[j.val].toNat) := by
  intro f
  have h := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,h.2⟩
  have hp : u ≠ partner := fun he => h.1 (congrArg Fin.val he.symm)
  have read (v : Fin (R+1)) (hv : u ≠ v) (i : Fin L.header) :
      readings m (f.addr v i) = (headerBits bits length i).toNat := by
    have got := G.read_message_header L u v hv pin ext ibase hbase starbase m physical hw i
    rw [common] at got
    exact got
  have agree : f.Agrees (readings m) := by
    intro v hv hd j hj
    exact (read ⟨v,hv⟩ (fun he => hd (congrArg Fin.val he.symm)) ⟨j,hj⟩).trans (read partner hp ⟨j,hj⟩).symm
  have source : f.ReferenceBits (readings m) := fun i hi => (read partner hp ⟨i,hi⟩).trans_lt (Bool.toNat_lt _)
  apply ((readBroadcast_test f pub mac s m image fit source).complete agree).mono le_rfl
  rintro z ⟨stable,stored⟩
  refine ⟨stable,stored,?_⟩
  intro j
  have bound : j.val < L.header := length ▸ j.isLt
  change z.mem (f.dst+j.val) = _
  rw [stored,f.copied_at (readings m) (show j.val < f.header from bound)]
  exact read partner hp ⟨j.val,bound⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRowDispatch

/-! # Dispatch of the two physical row programs on one team

Each ordered pair (s,t) addresses the endpoint view at group s. The first guard
reads the actual group-owner table. The second chooses the repeated-symbol or
strict-pair program. Both owned sides of a co-located strict pair are visited,
with their own directed input views and their respective local vertices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Enter only this team's endpoint, with the diagonal case selected by its two symbols. -/
def select (strict diagonal : Code) : Code :=
  .ifEq 46 47 (.ifEq 48 49 diagonal strict) .nop

/-- Advance the reserved row ordinal without depending on any callback scratch value. -/
def advance : Code := .seq (.constant 59 1) (.binary .add 22 22 59)

/-- Physical row preparation, owner selection and the cursor advance. -/
def body (strict diagonal : Code) : Code :=
  TeamRowPrepare.prepare.seq ((select strict diagonal).seq advance)

/-- Complete ordered-symbol scan at one team. -/
def scan (strict diagonal : Code) : Code :=
  TeamRowPrepare.setup.seq (.whileLt 22 23 (body strict diagonal))

/-- Chronological private bits from this team's roles alone. -/
def choices (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (bits : ℕ → List Bool) :=
  (List.range (l.d*l.d)).flatMap fun q => if owner (q/l.d) = l.teamID then bits q else []

/-- Constant classification work at every ordered pair, with local work charged only
to the group that the physical owner table assigns to this team. -/
def ticks (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) :=
  TeamRowPrepare.setup.slots + (∑ q ∈ Finset.range (l.d*l.d),
    (TeamRowPrepare.prepare.slots+5 + if owner (q/l.d) = l.teamID then cost q else 0)) + 1

/-- An unsigned setup or preparation also preserves the vertex-directory cursor
whenever the assembled code never assigns register 7. -/
private theorem prepare_trace {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {n : ℕ} {P : NatState → Prop}
    (run : BoundedRun pub mac c s m n P) (unsigned : c.unsigned = true) (h7 : c.keeps 7 = true) :
    TraceRun pub mac c s m [] n (fun t mt => P (.ofWords t mt) ∧ t 7 = s 7) := by
  obtain ⟨es,t,mt,r,tr,cap,h⟩ := traceRun_unsigned run unsigned
  exact ⟨_,_,_,r,tr,cap,h,r.keepsReg h7⟩

private theorem run_advance {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (i N : ℕ) (hi : i < N) (hc : readings s 22 = i)
    (hN : readings s 23 = N) :
    TraceRun pub mac advance s m [] 2 (fun t mt =>
      readings t 22 = i+1 ∧ readings t 23 = N ∧ t 7 = s 7 ∧ mt = m) := by
  have fit : i+1 < 2^w := Nat.lt_of_le_of_lt hi (hN ▸ (show readings s 23 < _ from (s 23).isLt))
  have one : 1 < 2^w := by omega
  have saf : advance.fixedSafe w (readings pub) (.ofWords s m) := by
    simp [advance,Code.fixedSafe,Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOpFits,NatState.ofWords,hc]
    exact ⟨fun he => by subst w; simp at one,fit⟩
  obtain ⟨es,t,mt,r,tr,cap,eqn,h7⟩ := prepare_trace (advance.runFixed pub mac s m saf) (by decide) (by decide)
  have rg := congrArg NatState.reg eqn
  refine ⟨_,_,_,r,tr,cap,?_,?_,h7,?_⟩
  · have e := congrFun rg 22
    simpa (config := {decide := true}) [advance,Code.fixedEval,Code.evalNat,NatState.ofWords,addressOp,hc] using e
  · exact (congrArg Fin.val (r.keepsReg (k := 23) (by decide))).trans hN
  · funext a
    exact Fin.ext (congrFun (congrArg NatState.mem eqn) a)

/-- A returning role body has advanced the semantic row prefix and retained the
two outer loop registers. The vertex cursor and all memory words are part of
the semantic prefix state. -/
def Next {w : ℕ} (l : TeamRowPrepare.Layout) (I : ℕ → Word w → Memory w → Prop)
    (q : ℕ) (t : Bank w) (mt : Memory w) :=
  I (q+1) (t 7) mt ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d

private theorem select_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (I : ℕ → Word w → Memory w → Prop) (q : ℕ) (s : Bank w) (m : Memory w)
    (ready : TeamRowPrepare.ReadyRow l (readings m) q (.ofWords s m))
    (own : readings m (l.ownerBase+q/l.d) = owner (q/l.d))
    (skip : owner (q/l.d) ≠ l.teamID → I (q+1) (s 7) m)
    (diag : owner (q/l.d) = l.teamID → q/l.d = q%l.d →
      TraceRun pub mac diagonal s m (bits q) (cost q) (Next l I q))
    (both : owner (q/l.d) = l.teamID → q/l.d ≠ q%l.d →
      TraceRun pub mac strict s m (bits q) (cost q) (Next l I q)) :
    TraceRun pub mac (select strict diagonal) s m
      (if owner (q/l.d) = l.teamID then bits q else [])
      (2 + if owner (q/l.d) = l.teamID then cost q else 0) (Next l I q) := by
  have hteam : s 46 = s 47 ↔ owner (q/l.d) = l.teamID := by
    rw [← Fin.val_inj,show (s 46).val = _ from ready.owner,own,show (s 47).val = _ from ready.team]
  have hpair : s 48 = s 49 ↔ q/l.d = q%l.d := by
    rw [← Fin.val_inj,show (s 48).val = _ from ready.left,show (s 49).val = _ from ready.right]
  by_cases ho : owner (q/l.d) = l.teamID
  · rw [ite_eq_left ho,ite_eq_left ho]
    have chosen : TraceRun pub mac (if s 48 = s 49 then diagonal else strict)
        s m (bits q) (cost q) (Next l I q) := by
      by_cases he : q/l.d = q%l.d
      · rw [ite_eq_left (hpair.mpr he)]
        exact diag ho he
      · rw [ite_eq_right (hpair.not.mpr he)]
        exact both ho he
    have inner := TraceRun.branch chosen
    have outer : TraceRun pub mac (if s 46 = s 47 then Code.ifEq 48 49 diagonal strict else .nop)
        s m (bits q) (1+cost q) (Next l I q) := by simpa [hteam.mpr ho] using inner
    exact outer.branch.mono (by omega) (fun _ _ h => h)
  · rw [ite_eq_right ho,ite_eq_right ho]
    have r : Runs pub mac .nop s m [RoutingISA.tick w] s m := Runs.localStep m rfl rfl
    have outer : TraceRun pub mac (if s 46 = s 47 then Code.ifEq 48 49 diagonal strict else .nop)
        s m [] 1 (Next l I q) := by
      rw [ite_eq_right (hteam.not.mpr ho)]
      exact ⟨_,_,_,r,by simp [DiagonalResidueRAM.TraceOK,RoutingISA.tick],le_rfl,
        skip ho,ready.cursor,ready.bound⟩
    exact outer.branch

/-- The full ordered physical scan concatenates the private bits of exactly the
team's owned row roles. Its final memory and vertex cursor satisfy the last
prefix of the supplied row invariant. -/
theorem scan_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (I : ℕ → Word w → Memory w → Prop) (s : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame) (start : I 0 (s 7) m)
    (inventory : ∀ q u mu, I q u mu → l.Fields (readings mu) ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ u mu, I q u mu → I (q+1) u mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q (u 7) mu →
      TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu) →
      TraceRun pub mac (if q/l.d = q%l.d then diagonal else strict) u mu (bits q) (cost q) (Next l I q)) :
    TraceRun pub mac (scan strict diagonal) s m (choices l owner bits) (ticks l owner cost)
      (fun t mt => I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
  let N := l.d*l.d
  let B q := if owner (q/l.d) = l.teamID then bits q else []
  let C q := if owner (q/l.d) = l.teamID then cost q else 0
  let J (q : ℕ) (t : Bank w) (mt : Memory w) :=
    I q (t 7) mt ∧ readings t 22 = q ∧ readings t 23 = N
  have regs (q : ℕ) (t : Bank w) (mt : Memory w) (h : J q t mt) :
      readings t 22 = q ∧ readings t 23 = N := h.2
  have step (q : ℕ) (hq : q < N) (t : Bank w) (mt : Memory w) (h : J q t mt) :
      TraceRun pub mac (body strict diagonal) t mt (B q)
        (TeamRowPrepare.prepare.slots + (2+C q+2)) (J (q+1)) := by
    obtain ⟨fields,owners⟩ := inventory q (t 7) mt h.1
    have hd : 0 < l.d := by
      change q < l.d*l.d at hq
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at hq
      omega
    have gfit : q/l.d < l.d := (Nat.div_lt_iff_lt_mul hd).2 hq
    have prep := prepare_trace
      (TeamRowPrepare.run_prepare pub mac l t mt q fit hf fields hq h.2.1 h.2.2)
      (by decide) TeamRowPrepare.prepare_keeps
    have next (u : Bank w) (mu : Memory w) (rd : TeamRowPrepare.ReadyRow l (readings mt) q (.ofWords u mu))
        (r7 : u 7 = t 7) :
        TraceRun pub mac ((select strict diagonal).seq advance) u mu ((B q)++[])
          (2+C q+2) (J (q+1)) := by
      obtain rfl : mu = mt := funext fun a => Fin.ext (congrFun rd.mem a)
      have inv : I q (u 7) mu := r7 ▸ h.1
      have sel := select_run pub mac strict diagonal l owner cost bits I q u mu rd
        (owners _ gfit) (fun ho => skip q hq ho (u 7) mu inv)
        (fun ho he => by simpa [he] using visit q hq ho u mu inv rd)
        (fun ho he => by simpa [he] using visit q hq ho u mu inv rd)
      apply sel.seq
      intro v mv hv
      apply (run_advance pub mac v mv q N hq hv.2.1 hv.2.2).mono le_rfl
      rintro a ma ⟨ha,hb,h7,rfl⟩
      exact ⟨h7 ▸ hv.1,ha,hb⟩
    have run := prep.seq (fun u mu hpre => next u mu hpre.1 hpre.2)
    simpa only [body,List.nil_append,List.append_nil] using run
  have init := prepare_trace (TeamRowPrepare.run_setup pub mac l s m fit hf (inventory _ _ _ start).1)
    (by decide) TeamRowPrepare.setup_keeps
  have tail (u : Bank w) (mu : Memory w) (h22 : readings u 22 = 0) (h23 : readings u 23 = N)
      (hm : readings mu = readings m) (h7 : u 7 = s 7) :=
    trace_counted 22 23 (body strict diagonal) N (fun q => TeamRowPrepare.prepare.slots+(2+C q+2))
      B J regs step 0 (Nat.zero_le _) u mu (show J 0 u mu by
        have he : mu = m := funext fun a => Fin.ext (congrFun hm a)
        exact ⟨he ▸ h7 ▸ start,h22,h23⟩)
  have run := init.seq (fun u mu h => tail u mu h.1.1 h.1.2.1 h.1.2.2 h.2)
  have tickEq : ∀ q, TeamRowPrepare.prepare.slots+(2+C q+2)+1 =
      TeamRowPrepare.prepare.slots+5+C q := by intro q; omega
  simp only [tickEq] at run
  simpa only [choices,ticks,scan,N,J,List.nil_append,Nat.sub_zero,← List.range_eq_range',
    Nat.Ico_zero_eq_range,C,B,Nat.add_assoc] using run

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedOrdinary

/-! # Ordinary RAM callbacks in the clocked team interpreter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamSite.Work
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0127 (ordinary_budget slots_empty encode_negative)

variable {w H p r k a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

/-- Every signed continuation, binary guess and ordinary memory action executes
entirely on the regular loop portion and produces its prescribed record suffix.
This uses no bound on any private tape program. -/
theorem ordinary_callback (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (mark : Fin a → Γ) (M : TeamOpcode.Macros w a) (fuel : ℕ)
    (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {s : Stacks (Port r k ((m+1)*g))}
    (work : Ready hw H rs s) (clock : s ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (ordinary : ∀ j addr len pc, out ≠ .call j addr len pc)
    (action : (out.action M bank).action = some e.action)
    (advance : (out.action M bank).advance e.choices e.old = some (next,e.sign))
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g fuel e.action.extra ∧
      StackRuns (replay (regular P lib mark)) t
        (.clock sg (.exit (.callback out)),eventBits e ++ suffix) s
        (Loop.resume (Loop.times sg (signBit e.sign)) next.pc,suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) b ∧ b ∘ Port.clock = win.callbackBank pub next.reg tick := by
  simp only [eventBits,List.append_assoc]
  rcases e with ⟨ac,vs,bits,weight⟩
  have simpleTime : 1 ≤ eventBudget w m g fuel 0 := le_trans (by omega) (ordinary_budget w m g fuel)
  cases out with
  | sign negative pc =>
    change some (.ordinary none) = some ac at action
    cases action
    cases bits <;> cases vs <;> try contradiction
    change some (⟨pc,bank.reg⟩, if negative then .minus else .plus) = some (next,weight) at advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
    simp only [slots_empty,List.append_nil,encode_negative]
    exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
  | native cb =>
    cases cb with
    | accept | reject | returnState => contradiction
    | next pc =>
      change some (.ordinary none) = some ac at action
      cases action
      cases bits <;> cases vs <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
    | choose yes no =>
      change some (.ordinary none) = some ac at action
      cases action
      rcases bits with _ | ⟨b,_ | ⟨_,tail⟩⟩ <;> cases vs <;> try contradiction
      change some (⟨if b then yes else no,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,by cases b <;> exact .cons (.goto rfl) (.nil ..),work,clock⟩
    | read dst addr pc =>
      change some (.ordinary (some ((bank.reg addr).val,none))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc, Function.update bank.reg dst v⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := regular_memory P lib mark sg pc (.load dst addr) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.load dst addr) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.load dst addr) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
    | write addr src pc =>
      change some (.ordinary (some ((bank.reg addr).val,some (bank.reg src)))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := regular_memory P lib mark sg pc (.store addr src) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.store addr src) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.store addr src) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
  | call j addr len pc => exact (ordinary j addr len pc rfl).elim

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end
